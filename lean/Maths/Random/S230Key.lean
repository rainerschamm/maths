import Maths.Random.S230Anti
import Maths.Random.S230Part

/-!
# S230, part 4: the key (the classes of `D` and `E₀`) is good with probability near `1`

The *key* of a frame is the family of the patterns of the points of `D ∪ E₀` (their arrows to
`r` and `y`), that is, the classes `D_i`, `E_i`. For patterns `π` and a pair `(M_D, M_E)`,
`s230_sP π M_D M_E` is the book's `s(M) = ∑_{i ∈ M_D} |D_i| + ∑_{i ∈ M_E} |E_i|`.

`s230_KG s₀ s₁ π` (the key is good): all eight classes are non-empty and no `s(M)` with
`M_D, M_E` proper lies strictly between `s₀` and `s₁`. This is the book's (S4) (and the
non-emptiness in (S5)), for *all* pairs `M`, not only the borderline ones.

* `s230_pr_notKG`: `P(¬ KG) ≤ 4 (3/4)^{|D|} + 4 (3/4)^{|E₀|} + 256 (s₁ - s₀) · 2/w` if
  `16 w² ≤ |D|, |E₀|` (anticoncentration, `s230_ac`; the book: the local limit theorem);
* `s230_pr_notN2`: some point of `D ∪ E₀` has no arrow into some class `E_i` with probability
  at most `4 (|D| + |E₀|) (7/8)^{|E₀|}`.
-/

namespace Modal.S230

open Finset Modal.Random

local notation "Dep" => Modal.Random.DependsOn

variable {n : ℕ} (D E0 : Finset (Fin n)) (r y : Fin n)

/-- `s(M)` for the patterns `π`. -/
def s230_sP (π : Fin n → s230_P) (mD mE : s230_P → Bool) : ℕ :=
  (D.filter fun d => mD (π d) = true).card + (E0.filter fun e => mE (π e) = true).card

/-- The key is good. -/
def s230_KG (s0 s1 : ℕ) (π : Fin n → s230_P) : Prop :=
  (∀ i, ∃ d ∈ D, π d = i) ∧ (∀ i, ∃ e ∈ E0, π e = i) ∧
    ∀ mD mE : s230_P → Bool, (∃ i, mD i = false) → (∃ i, mE i = false) →
      s230_sP D E0 π mD mE ≤ s0 ∨ s1 ≤ s230_sP D E0 π mD mE

/-- Every point of `D ∪ E₀` has an arrow into every class `E_i`. -/
def s230_N2 (x : s230_St n) : Prop :=
  ∀ u ∈ D ∪ E0, ∀ i, ∃ e ∈ E0, s230_pat r y x e = i ∧ x (u, e) = true

/-- The coordinates of the key, and of the arrows from `D ∪ E₀` into `E₀`. -/
def s230_K2 : Set (Fin n × Fin n) := {c | c.1 ∈ D ∪ E0 ∧ (c.2 ∈ E0 ∨ c.2 = r ∨ c.2 = y)}

variable {D E0 r y}

lemma s230_sP_congr {π π' : Fin n → s230_P} (h : ∀ u ∈ D ∪ E0, π u = π' u)
    (mD mE : s230_P → Bool) : s230_sP D E0 π mD mE = s230_sP D E0 π' mD mE := by
  unfold s230_sP
  congr 2
  · exact filter_congr fun d hd => by rw [h d (mem_union_left _ hd)]
  · exact filter_congr fun d hd => by rw [h d (mem_union_right _ hd)]

lemma s230_KG_congr {π π' : Fin n → s230_P} (h : ∀ u ∈ D ∪ E0, π u = π' u) (s0 s1 : ℕ) :
    s230_KG D E0 s0 s1 π ↔ s230_KG D E0 s0 s1 π' := by
  have key : ∀ {π π' : Fin n → s230_P}, (∀ u ∈ D ∪ E0, π u = π' u) →
      s230_KG D E0 s0 s1 π → s230_KG D E0 s0 s1 π' := by
    intro π π' h ⟨h1, h2, h3⟩
    refine ⟨fun i => ?_, fun i => ?_, fun mD mE a b => ?_⟩
    · obtain ⟨d, hd, hi⟩ := h1 i
      exact ⟨d, hd, by rw [← h d (mem_union_left _ hd), hi]⟩
    · obtain ⟨d, hd, hi⟩ := h2 i
      exact ⟨d, hd, by rw [← h d (mem_union_right _ hd), hi]⟩
    · rw [← s230_sP_congr h]; exact h3 mD mE a b
  exact ⟨key h, key fun u hu => (h u hu).symm⟩

lemma s230_pat_congr {x x' : s230_St n} (h : ∀ c ∈ s230_K2 D E0 r y, x c = x' c) :
    ∀ u ∈ D ∪ E0, s230_pat r y x u = s230_pat r y x' u := by
  intro u hu
  unfold s230_pat
  rw [h (u, r) ⟨hu, Or.inr (Or.inl rfl)⟩, h (u, y) ⟨hu, Or.inr (Or.inr rfl)⟩]

lemma s230_dep_KG (s0 s1 : ℕ) :
    Dep (fun x : s230_St n => ¬ s230_KG D E0 s0 s1 (s230_pat r y x)) (s230_K2 D E0 r y) :=
  fun _ _ h => not_congr (s230_KG_congr (s230_pat_congr h) s0 s1)

lemma s230_dep_N2 :
    Dep (fun x : s230_St n => ¬ s230_N2 D E0 r y x) (s230_K2 D E0 r y) := by
  have key : ∀ {x x' : s230_St n}, (∀ c ∈ s230_K2 D E0 r y, x c = x' c) →
      s230_N2 D E0 r y x → s230_N2 D E0 r y x' := by
    intro x x' h hN u hu i
    obtain ⟨e, he, hi, hx⟩ := hN u hu i
    refine ⟨e, he, ?_, ?_⟩
    · rw [← s230_pat_congr h e (mem_union_right _ he), hi]
    · rw [← h (u, e) ⟨hu, Or.inl he⟩, hx]
  exact fun x x' h => not_congr ⟨key h, key fun c hc => (h c hc).symm⟩

/-! ## The classes are non-empty -/

lemma s230_pat_eq_iff (x : s230_St n) (u : Fin n) (i : s230_P) :
    s230_pat r y x u = i ↔ x (u, r) = i.1 ∧ x (u, y) = i.2 := by
  unfold s230_pat; exact Prod.ext_iff

lemma s230_pr_noclass (Q : Finset (Fin n)) (hry : r ≠ y) (i : s230_P) :
    pr (1 / 2) (fun x : s230_St n => ∀ d ∈ Q, ¬ s230_pat r y x d = i) =
      (3 / 4 : ℝ) ^ Q.card := by
  have hdep : ∀ d ∈ Q, Dep (fun x : s230_St n => ¬ s230_pat r y x d = i)
      {c | c = (d, r) ∨ c = (d, y)} := by
    intro d _ x x' h
    change ¬ _ ↔ ¬ _
    unfold s230_pat
    rw [h (d, r) (Or.inl rfl), h (d, y) (Or.inr rfl)]
  rw [pr_forall_finset Q _ _ hdep]
  · rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun d _ => ?_
    have h1 : pr (1 / 2) (fun x : s230_St n => s230_pat r y x d = i) = 1 / 4 := by
      rw [pr_congr fun x => s230_pat_eq_iff x d i]
      exact s230_pr_eq2 (fun h => hry (Prod.mk.inj h).2) _ _
    have h2 := pr_add_not (p := (1 / 2 : ℝ)) (fun x : s230_St n => s230_pat r y x d = i)
    linarith
  · intro d _ d' _ hdd'
    rw [Set.disjoint_left]
    rintro c (rfl | rfl) (h | h) <;> exact hdd' (Prod.mk.inj h).1

/-! ## Anticoncentration of `s(M)` -/

lemma s230_coords (Q : Finset (Fin n)) (hry : r ≠ y) :
    s230_Coords Q (fun u => ((u, r) : Fin n × Fin n)) (fun u => (u, y)) :=
  ⟨fun _ _ _ _ h => (Prod.mk.inj h).1, fun _ _ _ _ h => (Prod.mk.inj h).1,
    fun _ _ _ _ h => hry (Prod.mk.inj h).2⟩

/-- The size of a union of classes takes every value with probability at most `2/w`. -/
lemma s230_ac_pat (Q : Finset (Fin n)) (hry : r ≠ y) (f : s230_P → Bool)
    (h1 : ∃ i, f i = true) (h0 : ∃ i, f i = false) {w : ℕ} (hw : 0 < w)
    (hQ : 16 * w ^ 2 ≤ Q.card) (j : ℕ) :
    pr (1 / 2) (fun x : s230_St n => (Q.filter fun u => f (s230_pat r y x u) = true).card = j) ≤
      2 / w := by
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  have hQ8 : 8 * w ≤ Q.card := by nlinarith
  have hQ0 : (0 : ℝ) < Q.card := by
    have : 0 < Q.card := by omega
    exact_mod_cast this
  have hb : (8 : ℝ) / Q.card ≤ 1 / w := by
    rw [div_le_div_iff₀ hQ0 hwr]
    have : ((8 * w : ℕ) : ℝ) ≤ Q.card := by exact_mod_cast hQ8
    push_cast at this; linarith
  have e : (2 : ℝ) / w = 1 / w + 1 / w := by ring
  by_cases h : ∃ β0, f (true, β0) ≠ f (false, β0)
  · obtain ⟨β0, hβ⟩ := h
    have := s230_ac (s230_coords Q hry) (fun α β => f (α, β)) (β0 := β0) hβ hw hQ j
    rw [e]
    exact this.trans (by linarith)
  · push Not at h
    have hβ : f (true, true) ≠ f (true, false) := by
      intro heq
      obtain ⟨⟨a1, b1⟩, h1⟩ := h1
      obtain ⟨⟨a0, b0⟩, h0⟩ := h0
      have ht := h true
      have hf := h false
      cases a1 <;> cases b1 <;> cases a0 <;> cases b0 <;> simp_all
    have := s230_ac (s230_coords Q hry.symm) (fun β α => f (α, β)) (β0 := true) hβ hw hQ j
    rw [e]
    exact this.trans (by linarith)

/-- The sum of the sizes of two unions of classes, the first not trivial. -/
lemma s230_pr_sum_le {Q Q' : Finset (Fin n)} (hd : Disjoint Q Q') (hry : r ≠ y)
    (f f' : s230_P → Bool) (h1 : ∃ i, f i = true) (h0 : ∃ i, f i = false) {w : ℕ}
    (hw : 0 < w) (hQ : 16 * w ^ 2 ≤ Q.card) (s : ℕ) :
    pr (1 / 2) (fun x : s230_St n => (Q.filter fun u => f (s230_pat r y x u) = true).card +
      (Q'.filter fun u => f' (s230_pat r y x u) = true).card = s) ≤ 2 / w := by
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  have hg : ∀ x x' : s230_St n, (∀ c ∈ {c : Fin n × Fin n | c.1 ∈ Q'}, x c = x' c) →
      (Q'.filter fun u => f' (s230_pat r y x u) = true).card =
        (Q'.filter fun u => f' (s230_pat r y x' u) = true).card := by
    intro x x' h
    congr 1
    refine filter_congr fun u hu => ?_
    unfold s230_pat
    rw [h (u, r) hu, h (u, y) hu]
  have hF : ∀ e : ℕ, Dep (fun x : s230_St n =>
      (Q.filter fun u => f (s230_pat r y x u) = true).card + e = s)
      {c : Fin n × Fin n | c.1 ∈ Q'}ᶜ := by
    intro e x x' h
    have : (Q.filter fun u => f (s230_pat r y x u) = true) =
        Q.filter fun u => f (s230_pat r y x' u) = true := by
      refine filter_congr fun u hu => ?_
      have hu' : u ∉ Q' := Finset.disjoint_left.1 hd hu
      unfold s230_pat
      rw [h (u, r) hu', h (u, y) hu']
    change _ + e = s ↔ _ + e = s
    rw [this]
  have hc := pr_condition (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (K := {c : Fin n × Fin n | c.1 ∈ Q'})
    (fun x : s230_St n => (Q'.filter fun u => f' (s230_pat r y x u) = true).card) hg
    (fun _ => True)
    (fun e x => (Q.filter fun u => f (s230_pat r y x u) = true).card + e = s) hF
    (ε := 2 / w) (by positivity) (fun e _ => by
      refine (pr_mono (by norm_num) (by norm_num) (B := fun x : s230_St n =>
        (Q.filter fun u => f (s230_pat r y x u) = true).card = s - e) fun x hx => by
          omega).trans ?_
      exact s230_ac_pat Q hry f h1 h0 hw hQ _)
  refine le_trans (le_of_eq (pr_congr fun x => ?_)) hc
  simp

/-- A pair `(M_D, M_E)` one of whose members is not trivial. -/
def s230_Nc (M : (s230_P → Bool) × (s230_P → Bool)) : Prop :=
  ((∃ i, M.1 i = true) ∧ ∃ i, M.1 i = false) ∨ ((∃ i, M.2 i = true) ∧ ∃ i, M.2 i = false)

lemma s230_pr_sP_le (hry : r ≠ y) (hDE : Disjoint D E0) {w : ℕ} (hw : 0 < w)
    (hD : 16 * w ^ 2 ≤ D.card) (hE : 16 * w ^ 2 ≤ E0.card)
    (M : (s230_P → Bool) × (s230_P → Bool)) (s : ℕ) :
    pr (1 / 2) (fun x : s230_St n => s230_Nc M ∧
      s230_sP D E0 (s230_pat r y x) M.1 M.2 = s) ≤ 2 / w := by
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  by_cases hM : s230_Nc M
  · rw [pr_congr fun x => (by simp [hM] : (s230_Nc M ∧
      s230_sP D E0 (s230_pat r y x) M.1 M.2 = s) ↔ s230_sP D E0 (s230_pat r y x) M.1 M.2 = s)]
    rcases hM with ⟨h1, h0⟩ | ⟨h1, h0⟩
    · exact s230_pr_sum_le hDE hry M.1 M.2 h1 h0 hw hD s
    · rw [pr_congr fun x => (by unfold s230_sP; rw [add_comm] :
        s230_sP D E0 (s230_pat r y x) M.1 M.2 = s ↔
          (E0.filter fun u => M.2 (s230_pat r y x u) = true).card +
            (D.filter fun u => M.1 (s230_pat r y x u) = true).card = s)]
      exact s230_pr_sum_le hDE.symm hry M.2 M.1 h1 h0 hw hE s
  · rw [pr_congr fun x => (by simp [hM] : (s230_Nc M ∧
      s230_sP D E0 (s230_pat r y x) M.1 M.2 = s) ↔ False), pr_false]
    positivity

/-- **The key is good with probability near 1.** -/
theorem s230_pr_notKG (hry : r ≠ y) (hDE : Disjoint D E0) {w : ℕ} (hw : 0 < w)
    (hD : 16 * w ^ 2 ≤ D.card) (hE : 16 * w ^ 2 ≤ E0.card) (s0 s1 : ℕ) :
    pr (1 / 2) (fun x : s230_St n => ¬ s230_KG D E0 s0 s1 (s230_pat r y x)) ≤
      4 * (3 / 4 : ℝ) ^ D.card + 4 * (3 / 4 : ℝ) ^ E0.card +
        256 * ((s1 - s0 : ℕ) : ℝ) * (2 / w) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  have hsplit : ∀ x : s230_St n, ¬ s230_KG D E0 s0 s1 (s230_pat r y x) →
      ((∃ i ∈ (univ : Finset s230_P), ∀ d ∈ D, ¬ s230_pat r y x d = i) ∨
        (∃ i ∈ (univ : Finset s230_P), ∀ d ∈ E0, ¬ s230_pat r y x d = i)) ∨
      ∃ M ∈ (univ : Finset ((s230_P → Bool) × (s230_P → Bool))), ∃ s ∈ Ioo s0 s1,
        s230_Nc M ∧ s230_sP D E0 (s230_pat r y x) M.1 M.2 = s := by
    intro x hx
    by_cases h1 : ∀ i, ∃ d ∈ D, s230_pat r y x d = i
    swap
    · push Not at h1
      obtain ⟨i, hi⟩ := h1
      exact Or.inl (Or.inl ⟨i, mem_univ _, hi⟩)
    by_cases h2 : ∀ i, ∃ d ∈ E0, s230_pat r y x d = i
    swap
    · push Not at h2
      obtain ⟨i, hi⟩ := h2
      exact Or.inl (Or.inr ⟨i, mem_univ _, hi⟩)
    right
    have h3 : ¬ ∀ mD mE : s230_P → Bool, (∃ i, mD i = false) → (∃ i, mE i = false) →
        s230_sP D E0 (s230_pat r y x) mD mE ≤ s0 ∨ s1 ≤ s230_sP D E0 (s230_pat r y x) mD mE :=
      fun h3 => hx ⟨h1, h2, h3⟩
    push Not at h3
    obtain ⟨mD, mE, hmD, hmE, hs0, hs1⟩ := h3
    refine ⟨(mD, mE), mem_univ _, _, mem_Ioo.2 ⟨hs0, hs1⟩, ?_, rfl⟩
    by_contra hnc
    unfold s230_Nc at hnc
    push Not at hnc
    have hD0 : ∀ i, mD i = false := fun i => by
      by_contra hi
      obtain ⟨i0, hi0⟩ := hmD
      exact absurd hi0 (by simpa using hnc.1 ⟨i, by simpa using hi⟩ i0)
    have hE0 : ∀ i, mE i = false := fun i => by
      by_contra hi
      obtain ⟨i0, hi0⟩ := hmE
      exact absurd hi0 (by simpa using hnc.2 ⟨i, by simpa using hi⟩ i0)
    have : s230_sP D E0 (s230_pat r y x) mD mE = 0 := by
      unfold s230_sP
      simp [hD0, hE0]
    omega
  refine (pr_mono hp hp1 hsplit).trans ((pr_or_le hp hp1 _ _).trans ?_)
  refine add_le_add ((pr_or_le hp hp1 _ _).trans (add_le_add ?_ ?_)) ?_
  · refine (pr_exists_le hp hp1 _ _).trans ?_
    rw [Finset.sum_congr rfl fun i _ => s230_pr_noclass D hry i, Finset.sum_const]
    simp
  · refine (pr_exists_le hp hp1 _ _).trans ?_
    rw [Finset.sum_congr rfl fun i _ => s230_pr_noclass E0 hry i, Finset.sum_const]
    simp
  · refine (pr_exists_le hp hp1 _ _).trans ?_
    have hM : ∀ M ∈ (univ : Finset ((s230_P → Bool) × (s230_P → Bool))),
        pr (1 / 2) (fun x : s230_St n => ∃ s ∈ Ioo s0 s1,
          s230_Nc M ∧ s230_sP D E0 (s230_pat r y x) M.1 M.2 = s) ≤
          ((s1 - s0 : ℕ) : ℝ) * (2 / w) := by
      intro M _
      refine (pr_exists_le hp hp1 _ _).trans ?_
      refine (Finset.sum_le_sum fun s _ => s230_pr_sP_le hry hDE hw hD hE M s).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioo]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (by omega : s1 - s0 - 1 ≤ s1 - s0)
    refine (Finset.sum_le_sum hM).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have : (univ : Finset ((s230_P → Bool) × (s230_P → Bool))).card = 256 := by
      simp [Finset.card_univ]
    rw [this]; push_cast; ring

/-! ## Arrows from `D ∪ E₀` into the classes of `E₀` -/

/-- Some point of `D ∪ E₀` misses some class `E_i`. -/
theorem s230_pr_notN2 (hc : s230_Cf D E0 r y) :
    pr (1 / 2) (fun x : s230_St n => ¬ s230_N2 D E0 r y x) ≤
      4 * ((D ∪ E0).card : ℝ) * (7 / 8 : ℝ) ^ E0.card := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hsplit : ∀ x : s230_St n, ¬ s230_N2 D E0 r y x →
      ∃ u ∈ D ∪ E0, ∃ i ∈ (univ : Finset s230_P), ∀ e ∈ E0,
        ¬ (x (e, r) = i.1 ∧ x (e, y) = i.2 ∧ x (u, e) = true) := by
    intro x hx
    unfold s230_N2 at hx
    push Not at hx
    obtain ⟨u, hu, i, hi⟩ := hx
    refine ⟨u, hu, i, mem_univ _, fun e he ⟨h1, h2, h3⟩ => ?_⟩
    exact absurd h3 (by
      have := hi e he ((s230_pat_eq_iff x e i).2 ⟨h1, h2⟩)
      simpa using this)
  refine (pr_mono hp hp1 hsplit).trans ((pr_exists_le hp hp1 _ _).trans ?_)
  have hone : ∀ u ∈ D ∪ E0, ∀ i : s230_P,
      pr (1 / 2) (fun x : s230_St n => ∀ e ∈ E0,
        ¬ (x (e, r) = i.1 ∧ x (e, y) = i.2 ∧ x (u, e) = true)) = (7 / 8 : ℝ) ^ E0.card := by
    intro u _ i
    rw [pr_forall_finset E0 _ (fun e => {c | c = (e, r) ∨ c = (e, y) ∨ c = (u, e)})
      (fun e _ => (s230_dep_eq3 _ _ _ _ _ _).not)]
    · rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun e he => ?_
      have her : e ≠ r := fun h => hc.hrE (h ▸ he)
      have hey : e ≠ y := fun h => hc.hyE (h ▸ he)
      have h1 := s230_pr_eq3 (a := ((e, r) : Fin n × Fin n)) (b := (e, y)) (c := (u, e))
        (fun h => hc.hry (Prod.mk.inj h).2) (fun h => her (Prod.mk.inj h).2.symm)
        (fun h => hey (Prod.mk.inj h).2.symm) i.1 i.2 true
      have h2 := pr_add_not (p := (1 / 2 : ℝ)) (fun x : s230_St n =>
        x (e, r) = i.1 ∧ x (e, y) = i.2 ∧ x (u, e) = true)
      linarith
    · intro e he e' he' hee'
      have her : e ≠ r := fun h => hc.hrE (h ▸ he)
      have hey : e ≠ y := fun h => hc.hyE (h ▸ he)
      have her' : e' ≠ r := fun h => hc.hrE (h ▸ he')
      have hey' : e' ≠ y := fun h => hc.hyE (h ▸ he')
      rw [Set.disjoint_left]
      rintro c (rfl | rfl | rfl) (h | h | h)
      · exact hee' (Prod.mk.inj h).1
      · exact hee' (Prod.mk.inj h).1
      · exact her' (Prod.mk.inj h).2.symm
      · exact hee' (Prod.mk.inj h).1
      · exact hee' (Prod.mk.inj h).1
      · exact hey' (Prod.mk.inj h).2.symm
      · exact her (Prod.mk.inj h).2
      · exact hey (Prod.mk.inj h).2
      · exact hee' (Prod.mk.inj h).2
  have hu : ∀ u ∈ D ∪ E0, pr (1 / 2) (fun x : s230_St n => ∃ i ∈ (univ : Finset s230_P),
      ∀ e ∈ E0, ¬ (x (e, r) = i.1 ∧ x (e, y) = i.2 ∧ x (u, e) = true)) ≤
        4 * (7 / 8 : ℝ) ^ E0.card := by
    intro u hu
    refine (pr_exists_le hp hp1 _ _).trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl fun i _ => hone u hu i, Finset.sum_const]
    simp
  refine (Finset.sum_le_sum hu).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]; ring

end Modal.S230
