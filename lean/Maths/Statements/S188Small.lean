import Maths.Statements.S188
import Maths.Statements.S183
import Maths.Statements.S189

/-!
# S188, the small cases (monograph Proposition 10.20, the remark after it)

**The remark.** For `k ≤ 7`, `r(𝒞_k) = ⌈log₂(k+1)⌉`, that is `1, 2, 2, 3, 3, 3, 3` for
`k = 1, …, 7`.

* `S188_small`: `s188rC k = s188sR k = Nat.clog 2 (k + 1)` for every `k ≤ 7` (`s188sR` lists
  `0, 1, 2, 2, 3, 3, 3, 3`; `k = 0` is included); `S188_small_values`: the book's list
  `s188rC 1 = 1`, `s188rC 2 = 2`, `s188rC 3 = 2`, `s188rC 4 = 3`, …, `s188rC 7 = 3`.
* `s188s_upper`: for each `k ≤ 7` an explicit simple extension of `𝒞_k` by `⌈log₂(k+1)⌉` points
  (`s188sG k r c`, the frame with code `c` (`s017codeFrame (k + r) c`, the first `k` points form
  `𝒞_k`) carried to `Option (Fin k ⊕ Fin r)` by `finSumFinEquiv`); the codes `s188sCode k` were
  found by a random search with distinct out-types on the points of `𝒞_k`.

**A faster decision procedure for simplicity** (`s188Check m c`, proved correct in
`s188_simple_of_check`). The checker `s183Check` of `S183.lean` refines a relation pair by pair,
`(m+1)^4` steps a round, too slow in the kernel for `m = 8` already. Here a division is a
natural number with one base-16 digit per point (its label; `s188Lab`, `s188Pack`), so that the
kernel works on literals; a round replaces the label of `u` by the first index with the same key
(old label, the set of the old labels of the successors of `u`, as a bit mask). For every set
`M ⊊ V` (a number `< 2^m - 1`) the rounds start from the division `{x} ∪ M`, rest, and must end
with distinct labels. Soundness: for a congruence `θ` that is not the one with one block, with
central block `{x} ∪ M`, every round keeps `θ` inside the division (`s188Inv`), so `θ` is the
division into single points.

**Proof of the values.** The lower bound is Proposition 188(b) (`S188c`: `k + 1 ≤ 2^{r(𝒞_k)}`);
the upper bound is the explicit extension, checked by `decide +kernel`.

**Deviations.** The book's evidence is a brute force for `k ≤ 5`, `r ≤ 2` and a random search for
`k = 4, …, 7`; here the lower bounds come from (b) (no brute force is needed), and the upper bounds
from explicit frames checked in the kernel (all eight checks together take about four minutes).

**Not formalised.** The example after the proposition (frames without twins in the usual sense
that need `log₂ t` points; "none of the 8,192 one-point extensions is simple" for `t = 4`), and
the remark that the lower bound of (b) is open for larger `k`.

Verified, no `sorry`, no `native_decide`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Modal.Random Modal.S225

/-! ## The checker -/

/-- The label of `u` in a packed division `L` (base `16` digits). -/
def s188Lab (L u : ℕ) : ℕ := L / 16 ^ u % 16

/-- Packing the values `f s, …, f (s + n - 1)` (each modulo `16`) as base `16` digits. -/
def s188Pack (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | s, n + 1 => f s % 16 + 16 * s188Pack f (s + 1) n

/-- The set of the labels of the successors of `u` among `0, …, n-1`, as a bit mask. -/
def s188Mask (m c L u : ℕ) : ℕ → ℕ
  | 0 => 0
  | w + 1 => s188Mask m c L u w ||| (bif s183Arr m c u w then 2 ^ s188Lab L w else 0)

/-- The key of `u` is equal to that of `v`. -/
def s188Same (m c L u v : ℕ) : Bool :=
  s188Lab L v == s188Lab L u && s188Mask m c L v (m + 1) == s188Mask m c L u (m + 1)

/-- The first `v ∈ [s, s + n)` with the key of `u` (`0` if there is none). -/
def s188First (m c L u : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | s, n + 1 => bif s188Same m c L u s then s else s188First m c L u (s + 1) n

/-- One round: relabel every point by the first point with its key. -/
def s188Step (m c L : ℕ) : ℕ := s188Pack (fun u => s188First m c L u 0 (m + 1)) 0 (m + 1)

/-- At most `n` rounds, stopping at a fixed point. -/
def s188Iter (m c : ℕ) : ℕ → ℕ → ℕ
  | 0, L => L
  | n + 1, L => bif s188Step m c L == L then L else s188Iter m c n (s188Step m c L)

/-- The division into `{x} ∪ M` and the rest. -/
def s188L0 (m M : ℕ) : ℕ := s188Pack (fun u => bif (u == m || M.testBit u) then 0 else 1) 0 (m + 1)

/-- All labels are different. -/
def s188Distinct (m L : ℕ) : Bool :=
  (List.range (m + 1)).all fun u => (List.range (m + 1)).all fun v =>
    s188Lab L u != s188Lab L v || u == v

/-- **The checker.** -/
def s188Check (m c : ℕ) : Bool :=
  s183NoSink m c && (List.range (2 ^ m - 1)).all fun M =>
    s188Distinct m (s188Iter m c (m + 2) (s188L0 m M))

/-! ## Correctness -/

lemma s188_lab_pack (f : ℕ → ℕ) : ∀ n s u, u < n → s188Lab (s188Pack f s n) u = f (s + u) % 16
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, s, u, h => by
    unfold s188Lab
    simp only [s188Pack]
    rcases u with _ | u
    · simp [Nat.add_mul_mod_self_left]
    · rw [pow_succ', ← Nat.div_div_eq_div_mul]
      rw [show (f s % 16 + 16 * s188Pack f (s + 1) n) / 16 = s188Pack f (s + 1) n by
        rw [Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt (Nat.mod_lt _ (by norm_num)),
          zero_add]]
      have := s188_lab_pack f n (s + 1) u (by omega)
      unfold s188Lab at this
      rw [this]
      congr 2
      ring

lemma s188_testBit_mask (m c L u b : ℕ) : ∀ n, (s188Mask m c L u n).testBit b = true ↔
    ∃ w, w < n ∧ s183Arr m c u w = true ∧ s188Lab L w = b
  | 0 => by simp [s188Mask]
  | n + 1 => by
    simp only [s188Mask, Nat.testBit_or, Bool.or_eq_true, s188_testBit_mask m c L u b n]
    cases hw : s183Arr m c u n
    · simp only [Bool.cond_false, Nat.zero_testBit, Bool.false_eq_true, or_false]
      constructor
      · rintro ⟨w, hw1, h2, h3⟩; exact ⟨w, by omega, h2, h3⟩
      · rintro ⟨w, hw1, h2, h3⟩
        refine ⟨w, ?_, h2, h3⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hw1 with h | h
        · exact h
        · subst h; rw [hw] at h2; exact absurd h2 (by simp)
    · simp only [Bool.cond_true, Nat.testBit_two_pow, decide_eq_true_eq]
      constructor
      · rintro (⟨w, hw1, h2, h3⟩ | h)
        · exact ⟨w, by omega, h2, h3⟩
        · exact ⟨n, by omega, hw, h⟩
      · rintro ⟨w, hw1, h2, h3⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hw1 with h | h
        · exact Or.inl ⟨w, h, h2, h3⟩
        · subst h; exact Or.inr h3

/-- `s188First` depends on `u` only through its key. -/
lemma s188_first_congr {m c L u u' : ℕ} (hl : s188Lab L u = s188Lab L u')
    (hm : s188Mask m c L u (m + 1) = s188Mask m c L u' (m + 1)) :
    ∀ n s, s188First m c L u s n = s188First m c L u' s n
  | 0, _ => rfl
  | n + 1, s => by
    simp only [s188First, s188Same, hl, hm, s188_first_congr hl hm n (s + 1)]

section sound

variable {m c : ℕ} {θ : Setoid (Option (Fin m))}

/-- The invariant: `θ` lies inside the division by labels. -/
def s188Inv (m : ℕ) (θ : Setoid (Option (Fin m))) (L : ℕ) : Prop :=
  ∀ a b, θ a b → s188Lab L (s183Idx a) = s188Lab L (s183Idx b)

lemma s188_idx_pt {u : ℕ} (hu : u < m + 1) : s183Idx (s183Pt m u) = u := by
  unfold s183Pt; split_ifs with h
  · rfl
  · simp [s183Idx]; omega

lemma s188_mask_sub (hθ : IsCongruence (s017codeFrame m c) θ) {L : ℕ} (hL : s188Inv m θ L)
    {a b : Option (Fin m)} (hab : θ a b) (n : ℕ)
    (h : (s188Mask m c L (s183Idx a) (m + 1)).testBit n = true) :
    (s188Mask m c L (s183Idx b) (m + 1)).testBit n = true := by
  obtain ⟨w, hw, harr, hlab⟩ := (s188_testBit_mask _ _ _ _ _ _).1 h
  have hR : s017codeFrame m c a (s183Pt m w) := by
    rw [s183_arr, s188_idx_pt hw]; exact harr
  obtain ⟨q, hq, hθq⟩ := hθ a b (s183Pt m w) hab hR
  refine (s188_testBit_mask _ _ _ _ _ _).2 ⟨s183Idx q, s183_idx_lt q, (s183_arr b q).1 hq, ?_⟩
  have := hL _ _ hθq
  rw [s188_idx_pt hw] at this
  rw [← this, hlab]

lemma s188_inv_step (hθ : IsCongruence (s017codeFrame m c) θ) {L : ℕ}
    (hL : s188Inv m θ L) : s188Inv m θ (s188Step m c L) := by
  intro a b hab
  have hmask : s188Mask m c L (s183Idx a) (m + 1) = s188Mask m c L (s183Idx b) (m + 1) :=
    Nat.eq_of_testBit_eq fun n => Bool.eq_iff_iff.2
      ⟨s188_mask_sub hθ hL hab n, s188_mask_sub hθ hL (θ.symm hab) n⟩
  unfold s188Step
  rw [s188_lab_pack _ _ _ _ (s183_idx_lt a), s188_lab_pack _ _ _ _ (s183_idx_lt b), zero_add,
    zero_add, s188_first_congr (hL a b hab) hmask]

lemma s188_inv_iter (hθ : IsCongruence (s017codeFrame m c) θ) :
    ∀ n L, s188Inv m θ L → s188Inv m θ (s188Iter m c n L) := by
  intro n
  induction n with
  | zero => intro L hL; exact hL
  | succ n ih =>
    intro L hL
    simp only [s188Iter]
    cases s188Step m c L == L
    · exact ih _ (s188_inv_step hθ hL)
    · exact hL

/-- **Correctness of the checker.** -/
theorem s188_simple_of_check (h : s188Check m c = true) :
    S225Simple (s017codeFrame m c) none := by
  classical
  simp only [s188Check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨hsink, hall⟩ := h
  refine ⟨fun y hy => ?_, fun θ hθ => ?_⟩
  · rcases y with _ | v
    · exact absurd rfl hy
    simp only [s183NoSink, List.all_eq_true, List.mem_range, List.any_eq_true,
      Bool.not_eq_true'] at hsink
    obtain ⟨u, hu, hn⟩ := hsink v v.isLt
    refine ⟨some ⟨u, hu⟩, by simp, ?_⟩
    simp [s017codeFrame, s017codeB, hn]
  by_cases htot : ∀ a, θ a none
  · left; exact fun u v => θ.trans (htot u) (θ.symm (htot v))
  right
  push Not at htot
  obtain ⟨a0, ha0⟩ := htot
  let g : ℕ → Bool := fun j => decide (θ (s183Pt m j) none)
  let M := s183Bits g m 0
  have hMbit : ∀ j, M.testBit j = (decide (j < m) && g j) := fun j => by
    simp [M, s183_testBit_bits]
  have hM : M < 2 ^ m - 1 := by
    have hlt : M < 2 ^ m := Nat.lt_pow_two_of_testBit _ fun j hj => by
      rw [hMbit]; simp; omega
    have hne : M ≠ 2 ^ m - 1 := by
      intro heq
      rcases a0 with _ | i
      · exact ha0 (θ.refl _)
      have h1 := hMbit i
      rw [heq, Nat.testBit_two_pow_sub_one] at h1
      simp only [i.isLt, decide_true, Bool.true_and, g] at h1
      have : s183Pt m i = some i := by simp [s183Pt]
      rw [this] at h1
      exact ha0 (of_decide_eq_true h1.symm)
    omega
  have hinv0 : s188Inv m θ (s188L0 m M) := by
    intro a b hab
    have key : ∀ a : Option (Fin m), s188Lab (s188L0 m M) (s183Idx a) =
        if θ a none then 0 else 1 := by
      intro a
      unfold s188L0
      rw [s188_lab_pack _ _ _ _ (s183_idx_lt a), zero_add]
      rcases a with _ | i
      · simp [s183Idx]
      · have hi : (i.val == m) = false := by simp; omega
        simp only [s183Idx, hi, Bool.false_or, hMbit, i.isLt, decide_true, Bool.true_and, g]
        have : s183Pt m i = some i := by simp [s183Pt]
        rw [this]
        by_cases h : θ (some i) none <;> simp [h]
    rw [key a, key b]
    have : θ a none ↔ θ b none := ⟨fun h => θ.trans (θ.symm hab) h, fun h => θ.trans hab h⟩
    simp only [this]
  have hfin := s188_inv_iter hθ (m + 2) _ hinv0
  have hd := hall M hM
  intro a b hab
  have h1 := hfin a b hab
  simp only [s188Distinct, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hd
  rcases hd _ (s183_idx_lt a) _ (s183_idx_lt b) with h2 | h2
  · exact absurd h1 h2
  · exact s183_idx_inj h2

end sound

/-! ## The extensions -/

/-- The frame with code `c` on `k + r` points, carried to `Option (Fin k ⊕ Fin r)`. -/
def s188sG (k r c : ℕ) : Option (Fin k ⊕ Fin r) → Option (Fin k ⊕ Fin r) → Prop :=
  fun a b => s017codeFrame (k + r) c (Equiv.optionCongr finSumFinEquiv a)
    (Equiv.optionCongr finSumFinEquiv b)

/-- The first `k` points of the code form `𝒞_k`. -/
def s188Comp (k r c : ℕ) : Bool :=
  (List.range k).all fun i => (List.range k).all fun j => c.testBit ((k + r) * i + j)

theorem s188s_ext {k r c : ℕ} (hs : s188Check (k + r) c = true) (hc : s188Comp k r c = true) :
    IsCentral (s188sG k r c) none ∧ S225Simple (s188sG k r c) none ∧
      s188Ext (fun _ _ => True) (s188sG k r c) := by
  refine ⟨?_, ?_, ?_⟩
  · have := s017codeFrame_central (k + r) c
    refine ⟨?_, fun v => ⟨?_, ?_⟩⟩
    · simpa [s188sG] using this.1
    · simpa [s188sG] using (this.2 _).1
    · simpa [s188sG] using (this.2 _).2
  · have h := s189_simple_iso (Equiv.optionCongr finSumFinEquiv).symm (R' := s188sG k r c)
      (fun u v => by simp [s188sG]) (s188_simple_of_check hs)
    exact h
  · intro a b
    simp only [true_iff]
    rcases a with _ | i <;> rcases b with _ | j <;>
      simp only [s188sG, s017codeFrame, s017codeB, Option.map_none, Option.map_some,
        Equiv.optionCongr_apply, finSumFinEquiv_apply_left]
    simp only [s188Comp, List.all_eq_true, List.mem_range] at hc
    simpa using hc i i.isLt j j.isLt

/-- The codes. -/
def s188sCode : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 16563
  | 3 => 834807
  | 4 => 216363506067391
  | 5 => 16285122626553093951
  | 6 => 57406278807552656375423
  | _ => 475369545163043880502828989951

/-- The number of extra points used for `𝒞_k`. -/
def s188sR : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 2
  | _ => 3

theorem s188s_check0 : s188Check 0 (s188sCode 0) = true := by decide +kernel
theorem s188s_check1 : s188Check 2 (s188sCode 1) = true := by decide +kernel
theorem s188s_check2 : s188Check 4 (s188sCode 2) = true := by decide +kernel
theorem s188s_check3 : s188Check 5 (s188sCode 3) = true := by decide +kernel
theorem s188s_check4 : s188Check 7 (s188sCode 4) = true := by decide +kernel
theorem s188s_check5 : s188Check 8 (s188sCode 5) = true := by decide +kernel
theorem s188s_check6 : s188Check 9 (s188sCode 6) = true := by decide +kernel
theorem s188s_check7 : s188Check 10 (s188sCode 7) = true := by decide +kernel

theorem s188s_checks : ∀ k, k ≤ 7 → s188Check (k + s188sR k) (s188sCode k) = true ∧
    s188Comp k (s188sR k) (s188sCode k) = true := by
  intro k hk
  interval_cases k
  · exact ⟨s188s_check0, by decide +kernel⟩
  · exact ⟨s188s_check1, by decide +kernel⟩
  · exact ⟨s188s_check2, by decide +kernel⟩
  · exact ⟨s188s_check3, by decide +kernel⟩
  · exact ⟨s188s_check4, by decide +kernel⟩
  · exact ⟨s188s_check5, by decide +kernel⟩
  · exact ⟨s188s_check6, by decide +kernel⟩
  · exact ⟨s188s_check7, by decide +kernel⟩

/-- **The explicit extensions**: for `k ≤ 7`, the frame `s188sG k (s188sR k) (s188sCode k)` is a
simple extension of `𝒞_k` by `s188sR k` points with the central point `none`. -/
theorem s188s_upper (k : ℕ) (hk : k ≤ 7) :
    IsCentral (s188sG k (s188sR k) (s188sCode k)) none ∧
      S225Simple (s188sG k (s188sR k) (s188sCode k)) none ∧
      s188Ext (fun _ _ => True) (s188sG k (s188sR k) (s188sCode k)) :=
  s188s_ext (s188s_checks k hk).1 (s188s_checks k hk).2

lemma s188s_clog {k r : ℕ} (h1 : k + 1 ≤ 2 ^ r) (h2 : ∀ y < r, 2 ^ y < k + 1) :
    Nat.clog 2 (k + 1) = r := by
  apply le_antisymm
  · exact (Nat.clog_le_iff_le_pow (by norm_num)).2 h1
  · by_contra hlt
    push Not at hlt
    have := (Nat.clog_le_iff_le_pow (b := 2) (x := k + 1) (y := Nat.clog 2 (k + 1))
      (by norm_num)).1 le_rfl
    exact absurd this (not_le.2 (h2 _ hlt))

/-- **The small cases**: `r(𝒞_k) = ⌈log₂(k+1)⌉` for `k ≤ 7`, with the values
`0, 1, 2, 2, 3, 3, 3, 3` for `k = 0, …, 7`. -/
theorem S188_small (k : ℕ) (hk : k ≤ 7) :
    s188rC k = s188sR k ∧ s188rC k = Nat.clog 2 (k + 1) := by
  have hup : s188rC k ≤ s188sR k := s188_rC_le k _ ⟨_, s188s_upper k hk⟩
  have hlow := (S188c k).1
  have hval : s188rC k = s188sR k := by
    interval_cases k <;> simp only [s188sR] at hup ⊢ <;> interval_cases h : s188rC _ <;>
      simp_all
  refine ⟨hval, ?_⟩
  rw [hval, s188s_clog]
  · interval_cases k <;> decide
  · interval_cases k <;> decide

/-- The values for `k = 1, …, 7`, as in the book. -/
theorem S188_small_values :
    s188rC 1 = 1 ∧ s188rC 2 = 2 ∧ s188rC 3 = 2 ∧ s188rC 4 = 3 ∧ s188rC 5 = 3 ∧ s188rC 6 = 3 ∧
      s188rC 7 = 3 :=
  ⟨(S188_small 1 (by norm_num)).1, (S188_small 2 (by norm_num)).1,
    (S188_small 3 (by norm_num)).1, (S188_small 4 (by norm_num)).1,
    (S188_small 5 (by norm_num)).1, (S188_small 6 (by norm_num)).1,
    (S188_small 7 (by norm_num)).1⟩

end Modal
