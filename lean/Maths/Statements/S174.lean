import Maths.Statements.S195c
import Maths.Statements.S197
import Maths.Statements.S168
import Maths.Statements.S012

/-!
# S174 (monograph Theorem 10.30): `Z_k` with any loops removed

**Theorem 174.** Let `k ≥ 3` and `L ⊆ {1, …, k}`; `Z_k^L` has every arrow except `y_i → y_{i+1}`
(indices mod `k`) and the loops at `y_i`, `i ∈ L`. For every fixed `0 < p < 1`:
(a) `Z_k^L` is a minimal absent frame, and every quotient by a proper congruence is complete;
(b) `Z_k^L ≅ Z_k^{L'}` iff `L'` is a rotation of `L`;
(c) the number of axiom classes with `k` non-central points is at least the number of binary
necklaces of length `k`, which is at least `2^k/k`, and the formulae `χ_{Z_k^L}` are independent.

**Formal statement.** Non-central points `Fin k` (with `[NeZero k]`, so `i + 1` is the successor
mod `k`), `L : Finset (Fin k)`; `Z_k^L` is the labelled frame `s198Frame (s174E L)` (central
point `none`).
* (a) `S174a`: `s168Axiom p` (absent, and no smaller image on any `Fin n` is absent) and
  `S174a_rigid`: `s197Rigid` (no sink, and the quotient by every proper congruence, `s197Proper`:
  neither one block nor all blocks singletons, is complete).
* (b) `S174b`: `(∃ f, FrameIso (Z_k^L) (Z_k^{L'}) f) ↔ ∃ r : Fin k, L' = L.image (· + r)`
  (isomorphisms of the whole frames; the central point may a priori move).
* (c) `S174c`: a set `S` of subsets `L`, pairwise not rotations of each other (the frames pairwise
  non-isomorphic), with `2^k ≤ k |S|`. `S174c_classes`: hence `2^k ≤ k N` for `N` the number of
  relabelling classes (`s172Cls`) of axiom frames for `p`, and for `N = s195cIsoN` (isomorphism
  classes containing an axiom frame for `p`), and a set of `|S|` pairwise non-isomorphic labelled
  axiom frames. `S174c_independent`: `χ_{Z_k^L}` (on `Fin (k+1)`, `s174Fin`) is not derivable
  from `ML^r` and the formulae of the absent frames not isomorphic to `Z_k^L` (with S12).

**Proof.** The book's: Claim 1 (`s174_step`), Claim 2 (inside `s174_discrete`, which shows that a
congruence whose quotient is not complete is discrete), rigid frames are axiom frames
(`s197_axiom_of_rigid`) in place of "no sink, Theorem 99, Lemma 10, Proposition 167(d)"; (b) by
`s195c_iso_relabel` (an isomorphism onto a frame without a sink fixes `x`), then the absent arrows
between distinct points force a rotation; (c) the fibres of `L ↦ [Z_k^L]` have at most `k`
members (the rotations).

**Not formalised.** The exact necklace number `N_2(k) = (1/k) ∑_{d | k} φ(d) 2^{k/d}`; only the
bound `2^k/k` it is used for. The mention of `χ_{K_2}, χ_{K_9}, χ_{K_5}` in (c): independence is
proved for each `χ_{Z_k^L}` against all other absent frames at once (S12), which is what the book's
proof uses.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Real Modal.Random Modal.S225

variable {k : ℕ} [NeZero k]

/-- The labelled frame `Z_k^L`: `i → j` iff `j ≠ i + 1` and not (`i = j` and `i ∈ L`). -/
def s174E (L : Finset (Fin k)) : Fin k × Fin k → Bool := fun ij =>
  decide (ij.2 ≠ ij.1 + 1) && !decide (ij.1 = ij.2 ∧ ij.1 ∈ L)

lemma s174_rel {L : Finset (Fin k)} {i j : Fin k} :
    s198Frame (s174E L) (some i) (some j) ↔ j ≠ i + 1 ∧ ¬ (i = j ∧ i ∈ L) := by
  simp only [s198Frame, s174E, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not]

lemma s174_miss {L : Finset (Fin k)} {i j : Fin k} :
    ¬ s198Frame (s174E L) (some i) (some j) ↔ j = i + 1 ∨ (i = j ∧ i ∈ L) := by
  rw [s174_rel]; tauto

lemma s174_one_ne (hk : 3 ≤ k) (i : Fin k) : i + 1 ≠ i := by
  intro h
  have h1 : (1 : Fin k) = 0 := by simpa using h
  have := congrArg Fin.val h1
  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at this
  omega

lemma s174_two_ne (hk : 3 ≤ k) (i : Fin k) : i + 1 + 1 ≠ i := by
  intro h
  have h1 : (1 + 1 : Fin k) = 0 := by rw [add_assoc] at h; simpa using h
  have := congrArg Fin.val h1
  rw [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (a := 1) (by omega),
    Nat.mod_eq_of_lt (a := 2) (by omega)] at this
  omega

lemma s174_nsmul_val (hk : 2 ≤ k) : ∀ n, n < k → (n • (1 : Fin k)).val = n := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    rw [succ_nsmul, Fin.val_add, ih (by omega), Fin.val_one',
      Nat.mod_eq_of_lt (a := 1) (by omega), Nat.mod_eq_of_lt hn]

lemma s174_nsmul_self (hk : 2 ≤ k) (x : Fin k) : x.val • (1 : Fin k) = x :=
  Fin.ext (s174_nsmul_val hk _ x.isLt)

lemma s174_shift (c : Fin k) (t : ℕ) : c - (t + 1) • (1 : Fin k) + 1 = c - t • (1 : Fin k) := by
  rw [succ_nsmul]; abel

/-- No sink: `y_{i-1}` misses `y_i`. -/
lemma s174_nosink (L : Finset (Fin k)) (i : Fin k) : ∃ j, s174E L (j, i) = false :=
  ⟨i - 1, by simp [s174E]⟩

lemma s174_loop (hk : 3 ≤ k) (L : Finset (Fin k)) (x : Fin k) :
    s174E L (x, x) = !decide (x ∈ L) := by
  have : x ≠ x + 1 := (s174_one_ne hk x).symm
  simp [s174E, this]

/-- **Claim 1**: if the block of `y_{i+1}` is `{y_{i+1}}`, the block of `y_i` is `{y_i}`. -/
lemma s174_step (hk : 3 ≤ k) {L : Finset (Fin k)} {s : Setoid (Option (Fin k))}
    (hc : IsCongruence (s198Frame (s174E L)) s) {i : Fin k}
    (h : ∀ v, s v (some (i + 1)) → v = some (i + 1)) : ∀ v, s v (some i) → v = some i := by
  intro v hv
  have hnot : ¬ s198Frame (s174E L) v (some (i + 1)) := by
    intro hz
    obtain ⟨v', hv', hsv'⟩ := hc v (some i) _ hv hz
    rw [h v' (Setoid.symm hsv')] at hv'
    exact (s174_rel.1 hv').1 rfl
  rcases v with _ | j
  · exact absurd trivial hnot
  · rcases s174_miss.1 hnot with h1 | ⟨rfl, -⟩
    · rw [add_right_cancel h1]
    · have := h (some i) (Setoid.symm hv)
      exact absurd (Option.some_injective _ this).symm (s174_one_ne hk i)

/-- A congruence of `Z_k^L` whose quotient is not complete has only singleton blocks (Claim 2
and Claim 1 round the cycle). -/
lemma s174_discrete (hk : 3 ≤ k) {L : Finset (Fin k)} {s : Setoid (Option (Fin k))}
    (hc : IsCongruence (s198Frame (s174E L)) s)
    (hnc : ¬ ∀ a b, quotRel (s198Frame (s174E L)) s a b) : ∀ u v, s u v → u = v := by
  push Not at hnc
  obtain ⟨a, b, hab⟩ := hnc
  induction a using Quotient.inductionOn with | h u => ?_
  induction b using Quotient.inductionOn with | h c => ?_
  have hmiss : ∀ c', s c' c → ¬ s198Frame (s174E L) u c' := fun c' hc' hz =>
    hab ⟨u, c', rfl, Quotient.sound hc', hz⟩
  have hmissAll : ∀ v, s v u → ∀ c', s c' c → ¬ s198Frame (s174E L) v c' := by
    intro v hv c' hc' hR
    obtain ⟨c'', hR', hs'⟩ := hc v u c' hv hR
    exact hmiss c'' (Setoid.trans (Setoid.symm hs') hc') hR'
  rcases u with _ | i
  · exact absurd trivial (hmiss c (Setoid.refl c))
  have hmem : ∀ c', s c' c → c' = some (i + 1) ∨ c' = some i := by
    intro c' hc'
    have := hmiss c' hc'
    rcases c' with _ | j
    · exact absurd trivial this
    · rcases s174_miss.1 this with h | ⟨h, -⟩
      · left; rw [h]
      · right; rw [h]
  have hsing : ∃ m, ∀ v, s v (some m) → v = some m := by
    by_cases hic : s (some i) c
    · refine ⟨i, fun v hv => ?_⟩
      rcases hmem v (Setoid.trans hv hic) with rfl | rfl
      · exfalso
        have := hmissAll _ hv (some i) hic
        rcases s174_miss.1 this with h | ⟨h, -⟩
        · exact s174_two_ne hk i h.symm
        · exact s174_one_ne hk i h
      · rfl
    · refine ⟨i + 1, fun v hv => ?_⟩
      have hcc : c = some (i + 1) := by
        rcases hmem c (Setoid.refl c) with h | h
        · exact h
        · exact absurd (h ▸ Setoid.refl c) hic
      subst hcc
      rcases hmem v hv with h | h
      · exact h
      · subst h; exact absurd hv hic
  obtain ⟨m, hm⟩ := hsing
  have hprop : ∀ t : ℕ, ∀ v, s v (some (m - t • (1 : Fin k))) → v = some (m - t • (1 : Fin k)) := by
    intro t
    induction t with
    | zero => simpa using hm
    | succ t ih =>
      refine s174_step hk hc ?_
      rw [s174_shift]
      exact ih
  have hall : ∀ j : Fin k, ∀ v, s v (some j) → v = some j := by
    intro j
    have := hprop (m - j).val
    rwa [s174_nsmul_self (by omega), sub_sub_cancel] at this
  intro u v huv
  rcases v with _ | j
  · rcases u with _ | j'
    · rfl
    · exact (Option.some_ne_none _ (hall j' none (Setoid.symm huv)).symm).elim
  · exact hall j u huv

/-- **Theorem 174(a), the quotients**: `Z_k^L` has no sink and its quotient by every proper
congruence is complete. -/
theorem S174a_rigid (hk : 3 ≤ k) (L : Finset (Fin k)) :
    s197Rigid (s198Frame (s174E L)) none := by
  refine ⟨fun y hy => ?_, fun s hc hp => ?_⟩
  · rcases y with _ | j
    · exact absurd rfl hy
    · refine ⟨some (j - 1), by simp, fun h => (s174_rel.1 h).1 (by abel)⟩
  · by_contra hnc
    exact hp.2 (s174_discrete hk hc hnc)

/-- **Theorem 174(a)**: `Z_k^L` is an axiom frame (absent, and no smaller absent image), for every
`k ≥ 3`, `L` and `0 < p < 1`. -/
theorem S174a (hk : 3 ≤ k) (L : Finset (Fin k)) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    s168Axiom p (s198Frame (s174E L)) :=
  s197_axiom_of_rigid hp0 hp1 (s198Frame_central _) ⟨some 0, by simp⟩ (S174a_rigid hk L)

/-- **Theorem 174(b)**: `Z_k^L ≅ Z_k^{L'}` iff `L'` is a rotation of `L`. -/
theorem S174b (hk : 3 ≤ k) (L L' : Finset (Fin k)) :
    (∃ f, FrameIso (s198Frame (s174E L)) (s198Frame (s174E L')) f) ↔
      ∃ r : Fin k, L' = L.image (· + r) := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨σ, hσ⟩ := s195c_iso_relabel (s174_nosink L') hf
    have hkey : ∀ a b, s174E L' (σ a, σ b) = s174E L (a, b) := by
      intro a b
      rw [hσ]
      simp [s175Relabel]
    have hstep : ∀ i, σ (i + 1) = σ i + 1 := by
      intro i
      have h0 : s174E L (i, i + 1) = false := by simp [s174E]
      rw [← hkey] at h0
      have h1 : ¬ s198Frame (s174E L') (some (σ i)) (some (σ (i + 1))) := by
        simp [s198Frame, h0]
      rcases s174_miss.1 h1 with h | ⟨h, -⟩
      · exact h
      · exact absurd (σ.injective h).symm (s174_one_ne hk i)
    have hrot0 : ∀ t : ℕ, σ (t • (1 : Fin k)) = t • 1 + σ 0 := by
      intro t
      induction t with
      | zero => simp
      | succ t ih => rw [succ_nsmul, hstep, ih]; abel
    have hrot : ∀ i, σ i = i + σ 0 := by
      intro i
      have := hrot0 i.val
      rwa [s174_nsmul_self (by omega)] at this
    refine ⟨σ 0, Finset.ext fun x => ?_⟩
    have hx : σ (x - σ 0) = x := by rw [hrot]; abel
    have h1 := hkey (x - σ 0) (x - σ 0)
    rw [hx, s174_loop hk, s174_loop hk] at h1
    have h2 : x ∈ L' ↔ x - σ 0 ∈ L := by
      have := congrArg (fun b => b = false) h1
      simpa using this
    rw [h2, mem_image]
    constructor
    · intro h; exact ⟨x - σ 0, h, by abel⟩
    · rintro ⟨a, ha, rfl⟩; simpa using ha
  · rintro ⟨r, rfl⟩
    refine ⟨Equiv.optionCongr (Equiv.addRight r), fun u v => ?_⟩
    rcases u with _ | i <;> rcases v with _ | j
    · exact Iff.rfl
    · exact Iff.rfl
    · exact Iff.rfl
    · change s198Frame (s174E L) (some i) (some j) ↔
        s198Frame (s174E (L.image (· + r))) (some (i + r)) (some (j + r))
      rw [s174_rel, s174_rel]
      have e1 : (j + r ≠ i + r + 1) ↔ j ≠ i + 1 := by
        rw [add_right_comm, Ne, add_left_inj]
      have e2 : i + r ∈ L.image (· + r) ↔ i ∈ L := by simp
      rw [e1, e2, add_left_inj]

/-- Picking representatives: from fibres of size at most `m`, a subset on which `g` is injective
with `|T| ≤ m |S|`. -/
lemma s174_reps {α β : Type*} [DecidableEq α] [DecidableEq β] (T : Finset α) (g : α → β)
    (m : ℕ) (hfib : ∀ a ∈ T, (T.filter fun b => g b = g a).card ≤ m) :
    ∃ S ⊆ T, Set.InjOn g S ∧ T.card ≤ m * S.card := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨a0, ha0⟩
  · exact ⟨∅, subset_refl _, by simp, by simp⟩
  have hTQ : T.card ≤ m * (T.image g).card := card_le_mul_card_image T m fun q hq => by
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hq
    exact hfib a ha
  let rep : β → α := fun q => if h : ∃ a ∈ T, g a = q then h.choose else a0
  have hrep : ∀ q ∈ T.image g, rep q ∈ T ∧ g (rep q) = q := by
    intro q hq
    have h : ∃ a ∈ T, g a = q := mem_image.1 hq
    simp only [rep, h, ↓reduceDIte]
    exact h.choose_spec
  refine ⟨(T.image g).image rep, fun a ha => ?_, fun a ha a' ha' h => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := mem_image.1 ha
    exact (hrep q hq).1
  · obtain ⟨q, hq, rfl⟩ := mem_image.1 (mem_coe.1 ha)
    obtain ⟨q', hq', rfl⟩ := mem_image.1 (mem_coe.1 ha')
    rw [(hrep q hq).2, (hrep q' hq').2] at h
    rw [h]
  · have hcard : ((T.image g).image rep).card = (T.image g).card := by
      refine card_image_of_injOn fun q hq q' hq' h => ?_
      have := congrArg g h
      rwa [(hrep q hq).2, (hrep q' hq').2] at this
    rw [hcard]
    exact hTQ

/-- **Theorem 174(c), the necklaces**: there is a set `S` of subsets `L`, no two of them giving
isomorphic frames `Z_k^L` (equivalently, by (b), no two rotations of each other), with
`2^k ≤ k |S|`. -/
theorem S174c (hk : 3 ≤ k) :
    ∃ S : Finset (Finset (Fin k)),
      (∀ L ∈ S, ∀ L' ∈ S, (∃ f, FrameIso (s198Frame (s174E L)) (s198Frame (s174E L')) f) →
        L = L') ∧ 2 ^ k ≤ k * S.card := by
  classical
  let g : Finset (Fin k) → Quotient (s175IsoSetoid k) := fun L => Quotient.mk _ (s174E L)
  have hfib : ∀ L0 ∈ (univ : Finset (Finset (Fin k))),
      ((univ : Finset (Finset (Fin k))).filter fun L => g L = g L0).card ≤ k := by
    intro L0 _
    have hsub : ((univ : Finset (Finset (Fin k))).filter fun L => g L = g L0) ⊆
        univ.image fun r : Fin k => L0.image (· + r) := by
      intro L hL
      have h := (mem_filter.1 hL).2
      obtain ⟨f, hf⟩ := Quotient.exact h
      obtain ⟨r, hr⟩ := (S174b hk L0 L).1 ⟨f.symm, s167_iso_symm f hf⟩
      exact mem_image.2 ⟨r, mem_univ _, hr.symm⟩
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    simp
  obtain ⟨S, -, hinj, hcard⟩ := s174_reps univ g k hfib
  refine ⟨S, fun L hL L' hL' hiso => hinj hL hL' (Quotient.sound hiso), ?_⟩
  have : (univ : Finset (Finset (Fin k))).card = 2 ^ k := by simp
  rw [← this]
  exact hcard

/-- **Theorem 174(c), the axiom classes**: for `k ≥ 3` and `0 < p < 1` there is a set of
pairwise non-isomorphic labelled frames `Z_k^L`, all axiom frames for `p`, of size `M` with
`2^k ≤ k M`; and `2^k ≤ k N` for `N` the number of relabelling classes (`s172Cls`) of axiom frames
for `p` and for `N = s195cIsoN` (isomorphism classes containing an axiom frame for `p`). -/
theorem S174c_classes (hk : 3 ≤ k) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∃ S : Finset (s175L k), (∀ e ∈ S, s168Axiom p (s198Frame e)) ∧
      (∀ e ∈ S, ∀ e' ∈ S, (∃ f, FrameIso (s198Frame e) (s198Frame e') f) → e = e') ∧
      2 ^ k ≤ k * S.card) ∧
    2 ^ k ≤ k * Nat.card (Quotient (s172Cls fun e : s175L k => s168Axiom p (s198Frame e))) ∧
    2 ^ k ≤ k * s195cIsoN fun e : s175L k => s168Axiom p (s198Frame e) := by
  classical
  obtain ⟨S, hS, hcard⟩ := S174c hk
  have hinj : Set.InjOn (s174E (k := k)) S := fun L hL L' hL' h =>
    hS L hL L' hL' ⟨Equiv.refl _, fun u v => by rw [h]; exact Iff.rfl⟩
  set S' := S.image (s174E (k := k))
  have hS'card : S'.card = S.card := card_image_of_injOn hinj
  have hax : ∀ e ∈ S', s168Axiom p (s198Frame e) := by
    intro e he
    obtain ⟨L, -, rfl⟩ := mem_image.1 he
    exact S174a hk L hp0 hp1
  have hpw : ∀ e ∈ S', ∀ e' ∈ S', (∃ f, FrameIso (s198Frame e) (s198Frame e') f) → e = e' := by
    intro e he e' he' hiso
    obtain ⟨L, hL, rfl⟩ := mem_image.1 he
    obtain ⟨L', hL', rfl⟩ := mem_image.1 he'
    rw [hS L hL L' hL' hiso]
  refine ⟨⟨S', hax, hpw, by rw [hS'card]; exact hcard⟩, ?_, ?_⟩
  · exact hcard.trans (Nat.mul_le_mul_left _
      (hS'card ▸ s195c_card_le_cls _ S' hax hpw))
  · exact hcard.trans (Nat.mul_le_mul_left _
      (hS'card ▸ s195c_card_le_iso _ S' hax hpw))

/-- `Z_k^L` on `Fin (k+1)` (central point `0`), for the characteristic formula. -/
def s174Fin (L : Finset (Fin k)) : Fin (k + 1) → Fin (k + 1) → Prop :=
  fun i j => s198Frame (s174E L) (finSuccEquiv k i) (finSuccEquiv k j)

lemma s174Fin_central (L : Finset (Fin k)) : IsCentral (s174Fin L) 0 := by
  refine ⟨?_, fun u => ?_⟩
  · show s198Frame (s174E L) (finSuccEquiv k 0) (finSuccEquiv k 0)
    rw [finSuccEquiv_zero]; trivial
  · simp only [s174Fin, finSuccEquiv_zero]
    exact (s198Frame_central _).2 _

/-- **Theorem 174(c), independence**: for `k ≥ 3`, every `L` and `0 < p < 1`, `χ_{Z_k^L}` is not
derivable from `ML^r` and the characteristic formulae of the absent frames not isomorphic to
`Z_k^L`. -/
theorem S174c_independent (hk : 3 ≤ k) (L : Finset (Fin k)) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) : ¬ Derives (s012Others p (s174Fin L)) (chiNat (s174Fin L)) := by
  refine S012_axiom (s174Fin_central L) ?_
  rw [← s168Axiom_fin_iff]
  refine (S174a hk L hp0 hp1).of_iso hp0.le hp1.le (finSuccEquiv k).symm fun u v => ?_
  simp [s174Fin]

end Modal
