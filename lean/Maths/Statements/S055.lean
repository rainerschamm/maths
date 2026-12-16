import Maths.Statements.S017
import Maths.Statements.S171.Main
import Maths.Random.Condition
import Maths.Random.PathStages
import Maths.Random.S055Sum

/-!
# S31, S32, S33, S34, S55: frame `221` is present (monograph chapter 6, section "Frames 221 and
319")

Source: `thesis/statements/031-*.md`, `033`, `034`, `055`, `056` and the monograph, chapter 6,
labels `lem:221-partitions`, `lem:independent-sets-exist`, `lem:221-given-set`,
`thm:221-present-q-large`, `thm:221-every-p`, `cor:221-ranges`. Frame `221` is
`s017codeFrame 3 221` (`frame221`): central `x` (`none`) and `y_1, y_2, y_3`
(`some 0, some 1, some 2`) with all arrows except `y_1 → y_2`, `y_2 → y_3`, `y_3 → y_3`.
Coordinates: `x (u, v)` is the arrow `u → v`; `Z(T)` (`s055Z`) the points with no arrow into `T`.

## Verified (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* **Lemma 31** (`s055_lemma31`), both directions: the random frame maps onto frame `221` iff some
  `S` satisfies the conditions (`s055Good`): `S ≠ ∅` independent, `C = Z(S) \ S ≠ ∅`, every
  point of `S ∪ C` sends an arrow into `C`, `Q = Z(C) ≠ ∅`, every point sends an arrow into `Q`
  and into the rest `A`. (The book's "`P_1` disjoint from `P_2 ∪ P_3`" follows from the third
  condition; non-emptiness of `A` from the last.)
* **Lemma 34** (`s055_lemma34`, for `q > 1/e` and the book's `k`): there is `ε_n → 0` with
  `Pr(S independent, not the cluster P_3) ≤ ε_n Pr(S independent)` for every `k`-set `S`. With an
  explicit bound at each `n` for any `p` (`s055_lemma34_fixed`), and for a *given* class `a`
  (`s055_pr_fail_le`, `s055_pr_fail_le_eps2`), which is step 2 of Theorem 55(a). Chebyshev
  (`s055_cheb`) replaces Chernoff in steps 1 and 3; the staged exposure is `s055_pr_condition_mul`
  (conditioning on the arrows that end in `S`, then in the class `C`).
* **Lemma 33** (`s055_lemma33`, `q > 1/e`, the book's `k`): `E I → ∞` and `Pr(I ≤ E I/2) → 0`,
  from `E[I²]/E[I]² ≤ R_n` (`s055_pairs_le`) and the explicit bound
  `R_n ≤ 1/(1-x) + 1/((1-y) E I)` (`s055_R_le`, `x = O(L²/√n)`, `y = O(L³/√n)`), and
  `E I ≥ ϑ'^k/(e√k)` with `ϑ' > 1` (Stirling, `s055_EI_ge`). The book's explicit
  `E I ≥ ϑ^{L/2}/(6√L)` is not verified in that form.
* **Theorem 32** (`s055_present_q_large`; `s055_present_half` for `p = 1/2`;
  `s055_chi_notMem_MLas`): for `q = 1 - p > 1/e`, frame `221` is present and `χ_221 ∉ ML^as`.
  The proof applies the second-moment inequality to the number `W` of good `k`-sets
  (`s055_second_moment`: `Pr(W = 0) ≤ E[I²]/((1-ε)² E[I]²) - 1`) rather than the book's
  Markov + Chebyshev split; the content is the same. Explicit at each `n`: `s055_bound_fixed`.
* **Theorem 55(a), reduced to its step 3** (`s055_present_of_second_moment`): for any `p` and any
  sizes `k(n)`, `c(n)` for which the explicit step-2 bound `s055eps2 p n k c c → 0`, if
  `E[W''²]/E[W'']² → 1` (`W''` = number of independent `k`-sets whose class has `c` points), then
  frame `221` is present. **This hypothesis is step 3 of the book's proof (via S47, S48) and is
  not verified**; nor is step 1 (`E W'' ≥ L^{-C} e^{δL}`).

## Not verified

* Theorem 55(a) for `1/(eγ₊) < q ≤ 1/e` (step 3 above, a probabilistic second-moment estimate
  over pairs `(C, C')`), Theorem 55(b) (the upper bound `E Y_n ≤ exp(Lψ(n) + O(log² L))`), and
  Corollary 56 (presence for `q > 1/(eγ₊) ≈ 0.068677`, oscillation below). So `Present p frame221`
  is verified for `p < 1 - 1/e ≈ 0.632` only, not for the book's full range `p < 0.9313`.
* The remark `rem:independent-sets-general`.
-/

namespace Modal.Random

open Finset Filter Real Topology

/-! ## Lemma 31: the `221`-partitions -/

section Partitions

variable {n : ℕ}

/-- `Z(T)`: the points that send no arrow into `T`. -/
def s055Z (x : Fin n × Fin n → Bool) (T : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun u => ∀ v ∈ T, x (u, v) = false

/-- The class `Z(S) \ S`. -/
def s055cls (x : Fin n × Fin n → Bool) (S : Finset (Fin n)) : Finset (Fin n) :=
  s055Z x S \ S

/-- `u` sends an arrow into `T`. -/
def s055Sees (x : Fin n × Fin n → Bool) (u : Fin n) (T : Finset (Fin n)) : Prop :=
  ∃ v ∈ T, x (u, v) = true

/-- The cluster of the central point: the rest. -/
def s055rest (x : Fin n × Fin n → Bool) (S : Finset (Fin n)) : Finset (Fin n) :=
  (S ∪ s055cls x S ∪ s055Z x (s055cls x S))ᶜ

/-- The conditions of Lemma 31 for `P_3 = S`, `P_2 = Z(S) \ S`, `P_1 = Z(P_2)`, `A` the rest. -/
def s055Good (x : Fin n × Fin n → Bool) (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ (∀ u ∈ S, ∀ v ∈ S, x (u, v) = false) ∧ (s055cls x S).Nonempty ∧
    (∀ u ∈ S ∪ s055cls x S, s055Sees x u (s055cls x S)) ∧
    (s055Z x (s055cls x S)).Nonempty ∧ (∀ u, s055Sees x u (s055Z x (s055cls x S))) ∧
    ∀ u, s055Sees x u (s055rest x S)

/-- Frame `221` (chapter 2 coding): `none` is the central point, `some i` is `y_{i+1}`. -/
abbrev frame221 : Option (Fin 3) → Option (Fin 3) → Prop := s017codeFrame 3 221

lemma frame221_iff (a b : Option (Fin 3)) :
    frame221 a b ↔ ¬ ((a = some 0 ∧ b = some 1) ∨ (a = some 1 ∧ b = some 2) ∨
      (a = some 2 ∧ b = some 2)) := by
  revert a b
  decide

/-- The map of Lemma 31: `S ↦ y_3`, the class `↦ y_2`, `Z(class) ↦ y_1`, the rest `↦ x`. -/
noncomputable def s055map (x : Fin n × Fin n → Bool) (S : Finset (Fin n)) (u : Fin n) :
    Option (Fin 3) := by
  classical
  exact if u ∈ S then some 2 else if u ∈ s055cls x S then some 1
    else if u ∈ s055Z x (s055cls x S) then some 0 else none

lemma s055_mem_Z {x : Fin n × Fin n → Bool} {T : Finset (Fin n)} {u : Fin n} :
    u ∈ s055Z x T ↔ ∀ v ∈ T, x (u, v) = false := by simp [s055Z]

lemma s055_mem_cls {x : Fin n × Fin n → Bool} {S : Finset (Fin n)} {u : Fin n} :
    u ∈ s055cls x S ↔ u ∈ s055Z x S ∧ u ∉ S := by simp [s055cls]

lemma s055_not_mem_Z {x : Fin n × Fin n → Bool} {T : Finset (Fin n)} {u : Fin n} :
    u ∉ s055Z x T ↔ s055Sees x u T := by
  simp only [s055_mem_Z, s055Sees, not_forall, Bool.not_eq_false, exists_prop]

/-- **Lemma 31, "if".** The conditions give a surjective p-morphism onto frame `221`. -/
theorem s055_mapsOnto_of_good {x : Fin n × Fin n → Bool} {S : Finset (Fin n)}
    (h : s055Good x S) : MapsOnto (fun u v : Fin n => x (u, v) = true) frame221 := by
  classical
  obtain ⟨hS, hind, hC, hCC, hQ, hQall, hAall⟩ := h
  set C := s055cls x S with hCdef
  set Q := s055Z x C with hQdef
  have hCZ : ∀ u ∈ C, u ∈ s055Z x S ∧ u ∉ S := fun u hu => by
    simpa [hCdef, s055cls] using hu
  -- points of `Q` are outside `S ∪ C`
  have hQout : ∀ u ∈ Q, u ∉ S ∧ u ∉ C := by
    intro u hu
    have hno : ¬ s055Sees x u C := s055_not_mem_Z.not.1 (not_not.2 hu)
    exact ⟨fun h => hno (hCC u (mem_union_left _ h)),
      fun h => hno (hCC u (mem_union_right _ h))⟩
  -- points outside `S ∪ C` see `S`
  have hseeS : ∀ u, u ∉ S → u ∉ C → s055Sees x u S := by
    intro u h1 h2
    refine s055_not_mem_Z.1 fun hz => h2 ?_
    simp [hCdef, s055cls, hz, h1]
  have hf : ∀ u, s055map x S u =
      if u ∈ S then some 2 else if u ∈ C then some 1 else if u ∈ Q then some 0 else none :=
    fun u => by simp only [s055map, hCdef, hQdef]
  refine ⟨s055map x S, ?_, ⟨?_, ?_⟩⟩
  · intro t
    rcases t with _ | ⟨t, ht⟩
    · obtain ⟨v, hv, -⟩ := hAall hS.choose
      refine ⟨v, ?_⟩
      simp only [s055rest, mem_compl, mem_union, not_or] at hv
      have h2 : v ∉ C := hv.1.2
      have h3 : v ∉ Q := hv.2
      rw [hf]; simp [hv.1.1, h2, h3]
    · interval_cases t
      · obtain ⟨v, hv⟩ := hQ
        refine ⟨v, ?_⟩
        rw [hf]; simp [(hQout v hv).1, (hQout v hv).2, hv]
      · obtain ⟨v, hv⟩ := hC
        refine ⟨v, ?_⟩
        rw [hf]; simp [(hCZ v hv).2, hv]
      · obtain ⟨v, hv⟩ := hS
        exact ⟨v, by rw [hf]; simp [hv]⟩
  · intro u v huv
    rw [frame221_iff, hf, hf]
    by_cases hu : u ∈ S
    · by_cases hv : v ∈ S
      · exact absurd huv (by rw [hind u hu v hv]; simp)
      · by_cases hvC : v ∈ C <;> by_cases hvQ : v ∈ Q <;> simp [hu, hv, hvC, hvQ]
    · by_cases huC : u ∈ C
      · by_cases hv : v ∈ S
        · exact absurd huv (by rw [s055_mem_Z.1 (hCZ u huC).1 v hv]; simp)
        · by_cases hvC : v ∈ C <;> by_cases hvQ : v ∈ Q <;> simp [hu, huC, hv, hvC, hvQ]
      · by_cases huQ : u ∈ Q
        · by_cases hv : v ∈ S
          · simp [hu, huC, huQ, hv]
          · by_cases hvC : v ∈ C
            · exact absurd huv (by rw [s055_mem_Z.1 huQ v hvC]; simp)
            · by_cases hvQ : v ∈ Q <;> simp [hu, huC, huQ, hv, hvC, hvQ]
        · by_cases hv : v ∈ S
          · simp [hu, huC, huQ, hv]
          · by_cases hvC : v ∈ C <;> by_cases hvQ : v ∈ Q <;> simp [hu, huC, huQ, hv, hvC, hvQ]
  · intro u t hut
    rw [frame221_iff] at hut
    rcases t with _ | ⟨t, ht⟩
    · obtain ⟨v, hv, hx⟩ := hAall u
      refine ⟨v, hx, ?_⟩
      simp only [s055rest, mem_compl, mem_union, not_or] at hv
      have h2 : v ∉ C := hv.1.2
      have h3 : v ∉ Q := hv.2
      rw [hf]; simp [hv.1.1, h2, h3]
    · interval_cases t
      · obtain ⟨v, hv, hx⟩ := hQall u
        refine ⟨v, hx, ?_⟩
        rw [hf]; simp [(hQout v hv).1, (hQout v hv).2, hv]
      · have hsee : s055Sees x u C := by
          by_cases h1 : u ∈ S ∪ C
          · exact hCC u h1
          · have hu : u ∉ Q := by
              intro huQ
              apply hut; left
              rw [hf]; simp only [mem_union, not_or] at h1; simp [h1.1, h1.2, huQ]
            exact s055_not_mem_Z.1 hu
        obtain ⟨v, hv, hx⟩ := hsee
        exact ⟨v, hx, by rw [hf]; simp [(hCZ v hv).2, hv]⟩
      · have h1 : u ∉ S := fun h => hut (by right; right; rw [hf]; simp [h])
        have h2 : u ∉ C := fun h => hut (by right; left; rw [hf]; simp [h1, h])
        obtain ⟨v, hv, hx⟩ := hseeS u h1 h2
        exact ⟨v, hx, by rw [hf]; simp [hv]⟩

/-- **Lemma 31, "only if".** A surjective p-morphism onto frame `221` gives a set `S` (the
cluster of `y_3`) satisfying the conditions. -/
theorem s055_good_of_mapsOnto {x : Fin n × Fin n → Bool}
    (h : MapsOnto (fun u v : Fin n => x (u, v) = true) frame221) : ∃ S, s055Good x S := by
  classical
  obtain ⟨f, hsurj, hf⟩ := h
  let fib : Option (Fin 3) → Finset (Fin n) := fun t => univ.filter fun u => f u = t
  have hsee : ∀ u t, s055Sees x u (fib t) ↔ frame221 (f u) t := by
    intro u t
    constructor
    · rintro ⟨v, hv, hx⟩
      have := hf.forth u v hx
      simp only [fib, mem_filter, mem_univ, true_and] at hv
      rwa [hv] at this
    · intro ht
      obtain ⟨v, hx, hv⟩ := hf.back u t ht
      exact ⟨v, by simp [fib, hv], hx⟩
  have hZ : ∀ t u, u ∈ s055Z x (fib t) ↔ ¬ frame221 (f u) t := fun t u => by
    rw [← hsee, ← s055_not_mem_Z, not_not]
  have hcls : s055cls x (fib (some 2)) = fib (some 1) := by
    ext u
    rw [s055_mem_cls, hZ, frame221_iff]
    simp only [fib, mem_filter, mem_univ, true_and]
    rcases f u with _ | ⟨t, ht⟩
    · simp
    · interval_cases t <;> simp
  have hQ : s055Z x (fib (some 1)) = fib (some 0) := by
    ext u
    rw [hZ, frame221_iff]
    simp only [fib, mem_filter, mem_univ, true_and]
    rcases f u with _ | ⟨t, ht⟩
    · simp
    · interval_cases t <;> simp
  have hrest : s055rest x (fib (some 2)) = fib none := by
    ext u
    rw [s055rest, hcls, hQ, mem_compl, mem_union, mem_union]
    simp only [fib, mem_filter, mem_univ, true_and]
    rcases f u with _ | ⟨t, ht⟩
    · simp
    · interval_cases t <;> simp
  have hne : ∀ t, (fib t).Nonempty := fun t => by
    obtain ⟨u, hu⟩ := hsurj t
    exact ⟨u, by simp [fib, hu]⟩
  refine ⟨fib (some 2), hne _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv
    by_contra hx
    have := hf.forth u v (by simpa using hx)
    simp only [fib, mem_filter, mem_univ, true_and] at hu hv
    rw [hu, hv, frame221_iff] at this
    simp at this
  · rw [hcls]; exact hne _
  · rw [hcls]
    intro u hu
    rw [hsee, frame221_iff]
    simp only [mem_union, fib, mem_filter, mem_univ, true_and] at hu
    rcases hu with hu | hu <;> simp [hu]
  · rw [hcls, hQ]; exact hne _
  · intro u
    rw [hcls, hQ, hsee, frame221_iff]
    simp
  · intro u
    rw [hrest, hsee, frame221_iff]
    simp

/-- **Lemma 31.** -/
theorem s055_lemma31 (x : Fin n × Fin n → Bool) :
    MapsOnto (fun u v : Fin n => x (u, v) = true) frame221 ↔ ∃ S, s055Good x S :=
  ⟨s055_good_of_mapsOnto, fun ⟨_, h⟩ => s055_mapsOnto_of_good h⟩

end Partitions

/-! ## Probability tools -/

section Tools

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}

/-- **Conditioning**, keeping the probability of an event `H` on the examined coordinates. -/
theorem s055_pr_condition_mul (hp : 0 ≤ p) (hp1 : p ≤ 1) {K : Set ι} {α : Type*}
    (H : (ι → Bool) → Prop) (hH : DependsOn H K) (g : (ι → Bool) → α)
    (hg : ∀ x y, (∀ i ∈ K, x i = y i) → g x = g y) (G : α → Prop) (F : α → (ι → Bool) → Prop)
    (hF : ∀ a, G a → DependsOn (F a) Kᶜ) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ a, G a → pr p (F a) ≤ ε) :
    pr p (fun x => H x ∧ G (g x) ∧ F (g x) x) ≤ pr p H * ε := by
  classical
  rw [pr_eq_sum_value g (fun a x => H x ∧ G a ∧ F a x)]
  have hterm : ∀ a ∈ (univ : Finset (ι → Bool)).image g,
      pr p (fun x => g x = a ∧ (H x ∧ G a ∧ F a x)) ≤ pr p (fun x => g x = a ∧ H x) * ε := by
    intro a _
    by_cases hGa : G a
    · have hdep : DependsOn (fun x => g x = a ∧ H x) K := fun x y h => by
        show (g x = a ∧ H x) ↔ (g y = a ∧ H y)
        rw [hg x y h, hH x y h]
      have := pr_and (p := p) hdep (hF a hGa) disjoint_compl_right
      calc pr p (fun x => g x = a ∧ (H x ∧ G a ∧ F a x))
          = pr p (fun x => (g x = a ∧ H x) ∧ F a x) := pr_congr fun x => by
            simp only [hGa, true_and]; tauto
        _ = pr p (fun x => g x = a ∧ H x) * pr p (F a) := this
        _ ≤ pr p (fun x => g x = a ∧ H x) * ε :=
            mul_le_mul_of_nonneg_left (hε a hGa) (pr_nonneg hp hp1 _)
    · calc pr p (fun x => g x = a ∧ (H x ∧ G a ∧ F a x)) = 0 := by
            unfold pr; simp [hGa]
        _ ≤ pr p (fun x => g x = a ∧ H x) * ε := mul_nonneg (pr_nonneg hp hp1 _) hε0
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, ← pr_eq_sum_value (p := p) g (fun _ x => H x)]

/-- **Chebyshev** for a count of pairwise independent events of equal probability `t`. -/
theorem s055_cheb (hp : 0 ≤ p) (hp1 : p ≤ 1) {κ : Type*} (R : Finset κ)
    (A : κ → (ι → Bool) → Prop) [∀ u, DecidablePred (A u)] {t : ℝ} (ht0 : 0 ≤ t)
    (h1 : ∀ u ∈ R, pr p (A u) = t)
    (h2 : ∀ u ∈ R, ∀ w ∈ R, u ≠ w → pr p (fun x => A u x ∧ A w x) = t ^ 2)
    {s : ℝ} (hs : 0 < s) :
    pr p (fun x => s ≤ |((R.filter fun u => A u x).card : ℝ) - R.card * t|) ≤
      R.card * t / s ^ 2 := by
  classical
  set μ : ℝ := R.card * t with hμdef
  have hμ0 : 0 ≤ μ := mul_nonneg (Nat.cast_nonneg _) ht0
  let X : (ι → Bool) → ℝ := fun x => ((R.filter fun u => A u x).card : ℝ)
  have hX : ∀ x, X x = ∑ u ∈ R, (if A u x then (1 : ℝ) else 0) := by
    intro x
    simp only [X, Finset.card_filter]
    push_cast
    rfl
  have hwt : ∀ x : ι → Bool, 0 ≤ wt p x := wt_nonneg hp hp1
  have hS1 : ∑ x, wt p x * X x = μ := by
    simp only [hX, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ u ∈ R, ∑ x, wt p x * (if A u x then (1 : ℝ) else 0) = t := by
      intro u hu
      rw [← pr_eq_sum_ind, h1 u hu]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  have hS2 : ∑ x, wt p x * X x ^ 2 ≤ μ ^ 2 + μ := by
    have hsq : ∀ x, X x ^ 2 = ∑ u ∈ R, ∑ w ∈ R,
        (if (A u x ∧ A w x) then (1 : ℝ) else 0) := by
      intro x
      rw [hX, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
      by_cases h1 : A u x <;> by_cases h2 : A w x <;> simp [h1, h2]
    simp only [hsq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ u ∈ R, ∀ w ∈ R,
        ∑ x, wt p x * (if (A u x ∧ A w x) then (1 : ℝ) else 0) ≤
          t ^ 2 + (if u = w then t else 0) := by
      intro u hu w hw
      rw [← pr_eq_sum_ind]
      by_cases huw : u = w
      · subst huw
        simp only [↓reduceIte]
        have : pr p (fun x => A u x ∧ A u x) = t := by
          rw [← h1 u hu]; exact pr_congr fun x => and_self_iff
        rw [this]; nlinarith
      · simp only [huw, ↓reduceIte]
        rw [h2 u hu w hw huw, add_zero]
    calc ∑ u ∈ R, ∑ x, ∑ w ∈ R, wt p x * (if (A u x ∧ A w x) then (1 : ℝ) else 0)
        = ∑ u ∈ R, ∑ w ∈ R, ∑ x, wt p x * (if (A u x ∧ A w x) then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ ≤ ∑ u ∈ R, ∑ w ∈ R, (t ^ 2 + (if u = w then t else 0)) :=
          Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun w hw => hterm u hu w hw
      _ = μ ^ 2 + μ := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            Finset.sum_ite_eq]
          simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
          rw [hμdef]; ring
  have hW1 : ∑ x : ι → Bool, wt p x = 1 := sum_wt
  have hvar : ∑ x, wt p x * (X x - μ) ^ 2 ≤ μ := by
    have e : ∑ x, wt p x * (X x - μ) ^ 2 =
        ∑ x, wt p x * X x ^ 2 - 2 * μ * ∑ x, wt p x * X x +
          μ ^ 2 * ∑ x : ι → Bool, wt p x := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e, hS1, hW1]; nlinarith
  have hcheb : pr p (fun x => s ≤ |X x - μ|) * s ^ 2 ≤ μ := by
    refine le_trans ?_ hvar
    rw [pr_eq_sum_ind, Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with h
    · have : s ^ 2 ≤ (X x - μ) ^ 2 := by
        have := sq_le_sq' (by linarith [abs_nonneg (X x - μ), neg_abs_le (X x - μ)]) h
        rwa [sq_abs] at this
      nlinarith [hwt x]
    · simp only [mul_zero, zero_mul]; exact mul_nonneg (hwt x) (sq_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  exact hcheb

end Tools

/-! ## Rows: arrows from one point into a set -/

section Rows

variable {n : ℕ} {p : ℝ}

lemma s055_dep_noSee (u : Fin n) (T : Finset (Fin n)) :
    DependsOn (fun x : Fin n × Fin n → Bool => ∀ v ∈ T, x (u, v) = false) {i | i.2 ∈ T} :=
  fun x y h => forall₂_congr fun v hv => by rw [h (u, v) hv]

lemma s055_pr_noSee (u : Fin n) (T : Finset (Fin n)) :
    pr p (fun x : Fin n × Fin n → Bool => ∀ v ∈ T, x (u, v) = false) = (1 - p) ^ T.card := by
  have hinj : Function.Injective (fun v : Fin n => (u, v)) := fun v v' h => by
    simpa using congrArg Prod.snd h
  rw [← Finset.card_image_of_injective T hinj, ← pr_allFalse]
  exact pr_congr fun x => by simp

lemma s055_pr_noSee_two {u w : Fin n} (huw : u ≠ w) (T : Finset (Fin n)) :
    pr p (fun x : Fin n × Fin n → Bool => (∀ v ∈ T, x (u, v) = false) ∧
      ∀ v ∈ T, x (w, v) = false) = ((1 - p) ^ T.card) ^ 2 := by
  have hc : (({u, w} : Finset (Fin n)) ×ˢ T).card = 2 * T.card := by
    rw [Finset.card_product, Finset.card_pair huw]
  rw [← pow_mul, mul_comm, ← hc, ← pr_allFalse]
  refine pr_congr fun x => ?_
  simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, and_imp,
    Prod.forall]
  constructor
  · rintro ⟨h1, h2⟩ a v ha hv
    rcases ha with rfl | rfl
    · exact h1 v hv
    · exact h2 v hv
  · intro h
    exact ⟨fun v hv => h u v (Or.inl rfl) hv, fun v hv => h w v (Or.inr rfl) hv⟩

lemma s055_not_sees_iff {x : Fin n × Fin n → Bool} {u : Fin n} {T : Finset (Fin n)} :
    ¬ s055Sees x u T ↔ ∀ v ∈ T, x (u, v) = false := by
  simp [s055Sees]

/-- Union bound: some point of `U` sends no arrow into `T`. -/
lemma s055_pr_exists_noSee (hp : 0 ≤ p) (hp1 : p ≤ 1) (U T : Finset (Fin n)) :
    pr p (fun x => ∃ u ∈ U, ¬ s055Sees x u T) ≤ U.card * (1 - p) ^ T.card := by
  refine (pr_exists_le hp hp1 U _).trans ?_
  have : ∀ u ∈ U, pr p (fun x => ¬ s055Sees x u T) = (1 - p) ^ T.card := fun u _ =>
    (pr_congr fun x => s055_not_sees_iff).trans (s055_pr_noSee u T)
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]

lemma s055_qpow_le_exp (_hp : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    (1 - p) ^ m ≤ Real.exp (-p * m) := by
  have h : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  calc (1 - p) ^ m ≤ Real.exp (-p) ^ m := pow_le_pow_left₀ (by linarith) h m
    _ = Real.exp (-p * m) := by rw [← Real.exp_natCast_mul]; ring_nf

/-- The count `|{u ∈ R : u sends no arrow into T}|` concentrates (Chebyshev). -/
lemma s055_cheb_rows (hp : 0 ≤ p) (hp1 : p ≤ 1) (R T : Finset (Fin n)) {s : ℝ} (hs : 0 < s) :
    pr p (fun x => s ≤ |((R.filter fun u => ∀ v ∈ T, x (u, v) = false).card : ℝ) -
      R.card * (1 - p) ^ T.card|) ≤ R.card * (1 - p) ^ T.card / s ^ 2 :=
  s055_cheb hp hp1 R (fun u x => ∀ v ∈ T, x (u, v) = false) (pow_nonneg (by linarith) _)
    (fun u _ => s055_pr_noSee u T) (fun _ _ _ _ huw => s055_pr_noSee_two huw T) hs

end Rows

/-! ## Lemma 34: a given set `S` with a given class `a` -/

section Fail

variable {n : ℕ} {p : ℝ}

/-- The mean size of `Z(a) \ (S ∪ a)`. -/
noncomputable def s055mu (p : ℝ) (S a : Finset (Fin n)) : ℝ :=
  ((S ∪ a)ᶜ.card : ℝ) * (1 - p) ^ a.card

/-- `Z(a) \ (S ∪ a)`. -/
def s055Qa (S a : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  (S ∪ a)ᶜ.filter fun u => ∀ v ∈ a, x (u, v) = false

/-- Steps 4 and 5 of Lemma 34 for a given `b = P_1`. -/
def s055F45 (S a b : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∃ u ∈ (univ : Finset (Fin n)), ¬ s055Sees x u b) ∨
    ∃ u ∈ (univ : Finset (Fin n)), ¬ s055Sees x u (S ∪ a ∪ b)ᶜ

/-- The failure event of steps 2–5 of Lemma 34, for a given class `a`. -/
def s055Fail (p : ℝ) (S a : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∃ u ∈ S ∪ a, ¬ s055Sees x u a) ∨
    s055mu p S a / 2 ≤ |((s055Qa S a x).card : ℝ) - s055mu p S a| ∨ s055F45 S a (s055Qa S a x) x

lemma s055_dep_Qa (S a : Finset (Fin n)) {x y : Fin n × Fin n → Bool}
    (h : ∀ i ∈ {i : Fin n × Fin n | i.2 ∈ a}, x i = y i) : s055Qa S a x = s055Qa S a y := by
  unfold s055Qa
  exact Finset.filter_congr fun u _ => forall₂_congr fun v hv => by rw [h (u, v) hv]

lemma s055_dep_sees (u : Fin n) (T : Finset (Fin n)) :
    DependsOn (fun x : Fin n × Fin n → Bool => s055Sees x u T) {i | i.2 ∈ T} :=
  fun x y h => by
    show (∃ v ∈ T, x (u, v) = true) ↔ (∃ v ∈ T, y (u, v) = true)
    exact exists_congr fun v => and_congr_right fun hv => by rw [h (u, v) hv]

lemma s055_dep_F45 (S a b : Finset (Fin n)) (hb : b ⊆ (S ∪ a)ᶜ) :
    DependsOn (s055F45 S a b) {i : Fin n × Fin n | i.2 ∉ S ∪ a} := by
  intro x y h
  have h1 : ∀ u, s055Sees x u b ↔ s055Sees y u b := fun u =>
    s055_dep_sees u b x y fun i hi => h i (mem_compl.1 (hb hi))
  have h2 : ∀ u, s055Sees x u (S ∪ a ∪ b)ᶜ ↔ s055Sees y u (S ∪ a ∪ b)ᶜ := fun u =>
    s055_dep_sees u _ x y fun i hi => h i (by
      simp only [Set.mem_ofPred_eq, mem_compl, mem_union, not_or] at hi ⊢
      exact ⟨hi.1.1, hi.1.2⟩)
  unfold s055F45
  simp only [h1, h2]

lemma s055_pr_F45 (hp : 0 ≤ p) (hp1 : p ≤ 1) (S a b : Finset (Fin n)) :
    pr p (s055F45 S a b) ≤
      n * Real.exp (-p * b.card) + n * Real.exp (-p * (S ∪ a ∪ b)ᶜ.card) := by
  refine (pr_or_le hp hp1 _ _).trans ?_
  have h1 := s055_pr_exists_noSee (p := p) hp hp1 univ b
  have h2 := s055_pr_exists_noSee (p := p) hp hp1 univ (S ∪ a ∪ b)ᶜ
  rw [Finset.card_univ, Fintype.card_fin] at h1 h2
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e1 := mul_le_mul_of_nonneg_left (s055_qpow_le_exp hp hp1 b.card) hn
  have e2 := mul_le_mul_of_nonneg_left (s055_qpow_le_exp hp hp1 (S ∪ a ∪ b)ᶜ.card) hn
  linarith

/-- **Lemma 34, steps 2–5**, for a given class `a` disjoint from `S` (explicit bound). -/
theorem s055_pr_fail_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (S a : Finset (Fin n)) (hμ : 0 < s055mu p S a) :
    pr p (s055Fail p S a) ≤ (S.card + a.card) * (1 - p) ^ a.card + 4 / s055mu p S a +
      n * Real.exp (-p * (s055mu p S a / 2)) +
      n * Real.exp (-p * (n - S.card - a.card - 3 * s055mu p S a / 2)) := by
  classical
  set μ := s055mu p S a with hμdef
  -- step 2
  have hA : pr p (fun x => ∃ u ∈ S ∪ a, ¬ s055Sees x u a) ≤
      (S.card + a.card) * (1 - p) ^ a.card := by
    refine (s055_pr_exists_noSee hp hp1 (S ∪ a) a).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith) _)
    exact_mod_cast Finset.card_union_le S a
  -- step 3
  have hB : pr p (fun x => μ / 2 ≤ |((s055Qa S a x).card : ℝ) - μ|) ≤ 4 / μ := by
    have := s055_cheb_rows (p := p) hp hp1 (S ∪ a)ᶜ a (s := μ / 2) (by positivity)
    have hμ0 : μ ≠ 0 := hμ.ne'
    have e : 4 / μ = μ / (μ / 2) ^ 2 := by field_simp; norm_num
    rw [e]; exact this
  -- steps 4, 5 by conditioning on the arrows that end in `a`
  have hC : pr p (fun x => True ∧
      (fun b : Finset (Fin n) => b ⊆ (S ∪ a)ᶜ ∧ μ / 2 < b.card ∧ (b.card : ℝ) < 3 * μ / 2)
        (s055Qa S a x) ∧ s055F45 S a (s055Qa S a x) x) ≤
      pr p (fun _ : Fin n × Fin n → Bool => True) * (n * Real.exp (-p * (μ / 2)) +
        n * Real.exp (-p * (n - S.card - a.card - 3 * μ / 2))) := by
    refine s055_pr_condition_mul hp hp1 (K := ({i | i.2 ∈ a} : Set (Fin n × Fin n)))
      (fun _ => True)
      (fun _ _ _ => Iff.rfl) (s055Qa S a) (fun x y h => s055_dep_Qa S a h)
      (fun b : Finset (Fin n) => b ⊆ (S ∪ a)ᶜ ∧ μ / 2 < b.card ∧ (b.card : ℝ) < 3 * μ / 2)
      (s055F45 S a)
      (fun b hb => (s055_dep_F45 S a b hb.1).mono fun i hi => by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, mem_union, not_or] at hi ⊢
        exact hi.2) (by positivity) ?_
    rintro b ⟨hbS, hb1, hb2⟩
    refine (s055_pr_F45 hp hp1 S a b).trans ?_
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hc : (n : ℝ) - S.card - a.card - 3 * μ / 2 ≤ (S ∪ a ∪ b)ᶜ.card := by
      have h1 : (S ∪ a ∪ b)ᶜ.card + (S ∪ a ∪ b).card = n := by
        rw [add_comm, Finset.card_add_card_compl, Fintype.card_fin]
      have h2 : (S ∪ a ∪ b).card ≤ S.card + a.card + b.card :=
        (Finset.card_union_le _ _).trans (by linarith [Finset.card_union_le S a])
      have h1' : ((S ∪ a ∪ b)ᶜ.card : ℝ) + (S ∪ a ∪ b).card = n := by exact_mod_cast h1
      have h2' : ((S ∪ a ∪ b).card : ℝ) ≤ S.card + a.card + b.card := by exact_mod_cast h2
      linarith
    have e1 : Real.exp (-p * b.card) ≤ Real.exp (-p * (μ / 2)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have e2 : Real.exp (-p * (S ∪ a ∪ b)ᶜ.card) ≤
        Real.exp (-p * (n - S.card - a.card - 3 * μ / 2)) := Real.exp_le_exp.2 (by nlinarith)
    have := mul_le_mul_of_nonneg_left e1 hn
    have := mul_le_mul_of_nonneg_left e2 hn
    linarith
  rw [pr_true, one_mul] at hC
  have hsplit : ∀ x, s055Fail p S a x → (∃ u ∈ S ∪ a, ¬ s055Sees x u a) ∨
      (μ / 2 ≤ |((s055Qa S a x).card : ℝ) - μ|) ∨
      (True ∧ (s055Qa S a x ⊆ (S ∪ a)ᶜ ∧ μ / 2 < (s055Qa S a x).card ∧
        ((s055Qa S a x).card : ℝ) < 3 * μ / 2) ∧ s055F45 S a (s055Qa S a x) x) := by
    intro x hx
    rcases hx with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · by_cases h' : μ / 2 ≤ |((s055Qa S a x).card : ℝ) - μ|
      · exact Or.inr (Or.inl h')
      · push Not at h'
        rw [abs_lt] at h'
        refine Or.inr (Or.inr ⟨trivial, ⟨Finset.filter_subset _ _, by linarith, by linarith⟩, h⟩)
  refine (pr_mono hp hp1 hsplit).trans ?_
  refine (pr_or_le hp hp1 _ _).trans ?_
  have := pr_or_le hp hp1 (fun x => μ / 2 ≤ |((s055Qa S a x).card : ℝ) - μ|)
    (fun x => True ∧ (s055Qa S a x ⊆ (S ∪ a)ᶜ ∧ μ / 2 < (s055Qa S a x).card ∧
        ((s055Qa S a x).card : ℝ) < 3 * μ / 2) ∧ s055F45 S a (s055Qa S a x) x)
  linarith

lemma s055_mu_nonneg (hp1 : p ≤ 1) (S a : Finset (Fin n)) : 0 ≤ s055mu p S a :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)

/-- Outside the failure event the conditions of Lemma 31 hold (the end of Lemma 34). -/
lemma s055_good_of_not_fail (hp1 : p ≤ 1) {x : Fin n × Fin n → Bool} {S a : Finset (Fin n)}
    (hS : S.Nonempty) (hind : ∀ u ∈ S, ∀ v ∈ S, x (u, v) = false) (ha : s055cls x S = a)
    (hane : a.Nonempty) (hF : ¬ s055Fail p S a x) : s055Good x S := by
  classical
  simp only [s055Fail, not_or, s055F45, not_exists, not_and, not_not] at hF
  obtain ⟨h2, h3, h4, h5⟩ := hF
  have h2' : ∀ u ∈ S ∪ a, s055Sees x u a := h2
  have hZ : s055Z x a = s055Qa S a x := by
    ext u
    simp only [s055_mem_Z, s055Qa, mem_filter, mem_compl]
    constructor
    · intro hu
      refine ⟨fun hmem => ?_, hu⟩
      exact s055_not_sees_iff.2 hu (h2' u hmem)
    · exact fun h => h.2
  have hμ := s055_mu_nonneg hp1 S a
  have hQne : (s055Qa S a x).Nonempty := by
    rw [← Finset.card_pos]
    have := lt_of_not_ge h3
    rw [abs_lt] at this
    have : (0 : ℝ) < (s055Qa S a x).card := by linarith [this.1]
    exact_mod_cast this
  have hrest : s055rest x S = (S ∪ a ∪ s055Qa S a x)ᶜ := by
    rw [s055rest, ha, hZ]
  refine ⟨hS, hind, ha ▸ hane, ha ▸ h2', ?_, ?_, ?_⟩
  · rw [ha, hZ]; exact hQne
  · intro u; rw [ha, hZ]; exact h4 u (mem_univ _)
  · intro u; rw [hrest]; exact h5 u (mem_univ _)

lemma s055_dep_cls (S : Finset (Fin n)) {x y : Fin n × Fin n → Bool}
    (h : ∀ i ∈ {i : Fin n × Fin n | i.2 ∈ S}, x i = y i) : s055cls x S = s055cls y S := by
  unfold s055cls s055Z
  congr 1
  exact Finset.filter_congr fun u _ => forall₂_congr fun v hv => by rw [h (u, v) hv]

lemma s055_dep_fail (S a : Finset (Fin n)) (had : Disjoint a S) :
    DependsOn (s055Fail p S a) {i : Fin n × Fin n | i.2 ∈ S}ᶜ := by
  intro x y h
  have hsub : ∀ i ∈ {i : Fin n × Fin n | i.2 ∈ a}, x i = y i := fun i hi =>
    h i fun hiS => Finset.disjoint_left.1 had hi hiS
  have hQ : s055Qa S a x = s055Qa S a y := s055_dep_Qa S a hsub
  have h2 : ∀ u, s055Sees x u a ↔ s055Sees y u a := fun u => s055_dep_sees u a x y hsub
  have h45 : s055F45 S a (s055Qa S a y) x ↔ s055F45 S a (s055Qa S a y) y :=
    s055_dep_F45 S a _ (Finset.filter_subset _ _) x y fun i hi => h i fun hiS => by
      simp only [Set.mem_ofPred_eq, mem_union, not_or] at hi; exact hi.1 hiS
  unfold s055Fail
  rw [hQ]
  simp only [h2, h45]

/-- **Lemma 34** (for a pre-event `P` on the arrows that end in `S`, such as "`S` is
independent" or "`S` is independent and its class has `c` points"): the probability that `P`
holds but `S` is not the cluster `P_3` of a `221`-partition is at most the probability that the
class has a size outside `[m₁, m₂]` plus `Pr(P) ε`, where `ε` bounds the failure probability of
steps 2–5 for every class `a` with `m₁ ≤ |a| ≤ m₂`. -/
theorem s055_bad_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset (Fin n)) (hS : S.Nonempty)
    (P : (Fin n × Fin n → Bool) → Prop) (hPdep : DependsOn P {i | i.2 ∈ S})
    (hPind : ∀ x, P x → ∀ u ∈ S, ∀ v ∈ S, x (u, v) = false) (m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ a : Finset (Fin n), Disjoint a S → m₁ ≤ a.card → a.card ≤ m₂ →
      pr p (s055Fail p S a) ≤ ε) :
    pr p (fun x => P x ∧ ¬ s055Good x S) ≤
      pr p (fun x => P x ∧ ¬ (m₁ ≤ (s055cls x S).card ∧ (s055cls x S).card ≤ m₂)) +
        pr p P * ε := by
  classical
  have hsplit : ∀ x, P x ∧ ¬ s055Good x S →
      (P x ∧ ¬ (m₁ ≤ (s055cls x S).card ∧ (s055cls x S).card ≤ m₂)) ∨
      (P x ∧ (fun a : Finset (Fin n) => Disjoint a S ∧ m₁ ≤ a.card ∧ a.card ≤ m₂)
        (s055cls x S) ∧ s055Fail p S (s055cls x S) x) := by
    rintro x ⟨hP, hG⟩
    by_cases hr : m₁ ≤ (s055cls x S).card ∧ (s055cls x S).card ≤ m₂
    · refine Or.inr ⟨hP, ⟨?_, hr⟩, ?_⟩
      · exact Finset.disjoint_left.2 fun u hu huS => (s055_mem_cls.1 hu).2 huS
      · by_contra hF
        refine hG (s055_good_of_not_fail hp1 hS (hPind x hP) rfl ?_ hF)
        rw [← Finset.card_pos]; omega
    · exact Or.inl ⟨hP, hr⟩
  refine (pr_mono hp hp1 hsplit).trans ((pr_or_le hp hp1 _ _).trans ?_)
  have := s055_pr_condition_mul hp hp1 (K := ({i | i.2 ∈ S} : Set (Fin n × Fin n))) P hPdep
    (fun x => s055cls x S) (fun x y h => s055_dep_cls S h)
    (fun a : Finset (Fin n) => Disjoint a S ∧ m₁ ≤ a.card ∧ a.card ≤ m₂) (s055Fail p S)
    (fun a ha => s055_dep_fail S a ha.1) hε0 (fun a ha => hε a ha.1 ha.2.1 ha.2.2)
  linarith

end Fail

/-! ## The second moment over a family of candidate sets -/

section Count

variable {n : ℕ} {p : ℝ}

lemma s055_ex_ind (A : (Fin n × Fin n → Bool) → Prop) [DecidablePred A] :
    ex p (fun x => if A x then (1 : ℝ) else 0) = pr p A := by
  rw [ex, pr_eq_sum_ind]

lemma s055_ex_sum {κ : Type*} (s : Finset κ) (f : κ → (Fin n × Fin n → Bool) → ℝ) :
    ex p (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, ex p (f j) := by
  unfold ex
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma s055_ex_mono (hp : 0 ≤ p) (hp1 : p ≤ 1) {f g : (Fin n × Fin n → Bool) → ℝ}
    (h : ∀ x, f x ≤ g x) : ex p f ≤ ex p g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (wt_nonneg hp hp1 x)

/-- **The second-moment reduction** (proofs of Theorems 32 and 55(a)): if, for each candidate
set `S` of a family `𝒮`, the pre-event `P S` holds but `S` is not the cluster of `y_3` of a
`221`-partition with probability at most `ε Pr(P S)`, then
`Pr(no 221-partition) ≤ E[Y²] / ((1-ε)² E[Y]²) - 1`, with `Y` the number of `S ∈ 𝒮` with `P S`. -/
theorem s055_second_moment (hp : 0 ≤ p) (hp1 : p ≤ 1) (𝒮 : Finset (Finset (Fin n)))
    (P : Finset (Fin n) → (Fin n × Fin n → Bool) → Prop) [∀ S, DecidablePred (P S)]
    {ε : ℝ} (hε : ε < 1)
    (hbad : ∀ S ∈ 𝒮, pr p (fun x => P S x ∧ ¬ s055Good x S) ≤ ε * pr p (P S))
    (hpos : 0 < ∑ S ∈ 𝒮, pr p (P S)) :
    pr p (fun x => ¬ MapsOnto (fun u v : Fin n => x (u, v) = true) frame221) ≤
      (∑ S ∈ 𝒮, ∑ S' ∈ 𝒮, pr p (fun x => P S x ∧ P S' x)) /
        ((1 - ε) ^ 2 * (∑ S ∈ 𝒮, pr p (P S)) ^ 2) - 1 := by
  classical
  set EY := ∑ S ∈ 𝒮, pr p (P S) with hEY
  let W : (Fin n × Fin n → Bool) → ℝ := fun x =>
    ∑ S ∈ 𝒮, if (P S x ∧ s055Good x S) then (1 : ℝ) else 0
  let Y : (Fin n × Fin n → Bool) → ℝ := fun x => ∑ S ∈ 𝒮, if P S x then (1 : ℝ) else 0
  have hW0 : ∀ x, 0 ≤ W x := fun x => Finset.sum_nonneg fun S _ => by split_ifs <;> norm_num
  have hWY : ∀ x, W x ≤ Y x := fun x => Finset.sum_le_sum fun S _ => by
    by_cases h1 : P S x <;> by_cases h2 : s055Good x S <;> simp [h1, h2]
  have hEW : ex p W = ∑ S ∈ 𝒮, pr p (fun x => P S x ∧ s055Good x S) := by
    simp only [W]; rw [s055_ex_sum]
    exact Finset.sum_congr rfl fun S _ => s055_ex_ind _
  have hEW' : (1 - ε) * EY ≤ ex p W := by
    rw [hEW, hEY, Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS => ?_
    have h1 := pr_and_add_or (p := p) (fun x => P S x ∧ s055Good x S)
      (fun x => P S x ∧ ¬ s055Good x S)
    have h2 : pr p (fun x => (P S x ∧ s055Good x S) ∧ P S x ∧ ¬ s055Good x S) = 0 :=
      (pr_congr fun x => by tauto).trans pr_false
    have h3 : pr p (fun x => (P S x ∧ s055Good x S) ∨ P S x ∧ ¬ s055Good x S) = pr p (P S) :=
      pr_congr fun x => by tauto
    have := hbad S hS
    linarith
  have hEY2 : ex p (fun x => Y x ^ 2) =
      ∑ S ∈ 𝒮, ∑ S' ∈ 𝒮, pr p (fun x => P S x ∧ P S' x) := by
    have : ∀ x, Y x ^ 2 = ∑ S ∈ 𝒮, ∑ S' ∈ 𝒮, if (P S x ∧ P S' x) then (1 : ℝ) else 0 := by
      intro x
      simp only [Y, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun S' _ => ?_
      by_cases h1 : P S x <;> by_cases h2 : P S' x <;> simp [h1, h2]
    simp only [this]
    rw [s055_ex_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [s055_ex_sum]
    exact Finset.sum_congr rfl fun S' _ => s055_ex_ind _
  have hW2 : ex p (fun x => W x ^ 2) ≤ ex p (fun x => Y x ^ 2) :=
    s055_ex_mono hp hp1 fun x => pow_le_pow_left₀ (hW0 x) (hWY x) 2
  have h1ε : 0 < 1 - ε := by linarith
  have hEWpos : 0 < ex p W := lt_of_lt_of_le (mul_pos h1ε hpos) hEW'
  have hmain := pr_eq_zero_le hp hp1 W hEWpos
  have hsub : pr p (fun x => ¬ MapsOnto (fun u v : Fin n => x (u, v) = true) frame221) ≤
      pr p (fun x => W x = 0) := by
    refine pr_mono hp hp1 fun x hx => ?_
    refine le_antisymm ?_ (hW0 x)
    refine Finset.sum_nonpos fun S _ => ?_
    split_ifs with h
    · exact absurd (s055_mapsOnto_of_good h.2) hx
    · exact le_refl 0
  refine hsub.trans (hmain.trans ?_)
  rw [← hEY2]
  have hden : ((1 - ε) * EY) ^ 2 ≤ ex p W ^ 2 :=
    pow_le_pow_left₀ (by positivity) hEW' 2
  have hnum0 : 0 ≤ ex p (fun x => W x ^ 2) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (wt_nonneg hp hp1 x) (sq_nonneg _)
  have : ex p (fun x => W x ^ 2) / ex p W ^ 2 ≤
      ex p (fun x => Y x ^ 2) / ((1 - ε) ^ 2 * EY ^ 2) := by
    rw [← mul_pow]
    exact div_le_div₀ (hnum0.trans hW2) hW2 (by positivity) hden
  linarith

end Count

/-! ## Independent `k`-sets (Lemma 33, Lemma 34, Theorem 32) -/

section IndepSets

variable {n : ℕ} {p : ℝ}

/-- `S` is independent. -/
def s055Ind (S : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, x (u, v) = false

lemma s055_ind_iff (S : Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    s055Ind S x ↔ ∀ i ∈ S ×ˢ S, x i = false := by
  simp only [s055Ind, mem_product, and_imp, Prod.forall]
  exact ⟨fun h a b ha hb => h a ha b hb, fun h a ha b hb => h a b ha hb⟩

lemma s055_pr_ind (S : Finset (Fin n)) : pr p (s055Ind S) = (1 - p) ^ (S.card ^ 2) := by
  rw [pr_congr (s055_ind_iff S), pr_allFalse, Finset.card_product, sq]

lemma s055_pr_ind_two (S S' : Finset (Fin n)) :
    pr p (fun x => s055Ind S x ∧ s055Ind S' x) = (1 - p) ^ (S ×ˢ S ∪ S' ×ˢ S').card := by
  rw [← pr_allFalse]
  refine pr_congr fun x => ?_
  rw [s055_ind_iff, s055_ind_iff]
  simp only [mem_union]
  constructor
  · rintro ⟨h1, h2⟩ i (hi | hi)
    · exact h1 i hi
    · exact h2 i hi
  · intro h; exact ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩

lemma s055_card_union_sq (S S' : Finset (Fin n)) :
    (S ×ˢ S ∪ S' ×ˢ S').card + (S ∩ S').card ^ 2 = S.card ^ 2 + S'.card ^ 2 := by
  have h := Finset.card_union_add_card_inter (S ×ˢ S) (S' ×ˢ S')
  rw [Finset.product_inter_product, Finset.card_product, Finset.card_product,
    Finset.card_product] at h
  simpa [sq] using h

lemma s055_dep_ind (S : Finset (Fin n)) :
    DependsOn (s055Ind S) {i : Fin n × Fin n | i.2 ∈ S} := fun x y h => by
  unfold s055Ind
  exact forall₂_congr fun u _ => forall₂_congr fun v hv => by rw [h (u, v) hv]

lemma s055_cls_eq (S : Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    s055cls x S = Sᶜ.filter fun u => ∀ v ∈ S, x (u, v) = false := by
  ext u; simp [s055cls, s055Z, and_comm]

/-- Step 1 of Lemma 34: `S` independent and its class of the wrong size (Chebyshev). -/
lemma s055_pr_ind_range (hp : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset (Fin n)) (m₁ m₂ : ℕ)
    (h1 : (m₁ : ℝ) < (n - S.card) * (1 - p) ^ S.card)
    (h2 : (n - S.card) * (1 - p) ^ S.card < m₂) :
    pr p (fun x => s055Ind S x ∧ ¬ (m₁ ≤ (s055cls x S).card ∧ (s055cls x S).card ≤ m₂)) ≤
      (1 - p) ^ (S.card ^ 2) *
        ((n - S.card) * (1 - p) ^ S.card / ((n - S.card) * (1 - p) ^ S.card - m₁) ^ 2 +
          (n - S.card) * (1 - p) ^ S.card / (m₂ - (n - S.card) * (1 - p) ^ S.card) ^ 2) := by
  classical
  set μ := ((n : ℝ) - S.card) * (1 - p) ^ S.card with hμ
  have hSc : ((Sᶜ.card : ℕ) : ℝ) = n - S.card := by
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using Finset.card_le_univ S)]
  let B : (Fin n × Fin n → Bool) → Prop := fun x =>
    ¬ (m₁ ≤ (Sᶜ.filter fun u => ∀ v ∈ S, x (u, v) = false).card ∧
      (Sᶜ.filter fun u => ∀ v ∈ S, x (u, v) = false).card ≤ m₂)
  have hdep1 : DependsOn (s055Ind S) {i : Fin n × Fin n | i.1 ∈ S ∧ i.2 ∈ S} :=
    fun x y h => by
      unfold s055Ind
      exact forall₂_congr fun u hu => forall₂_congr fun v hv => by rw [h (u, v) ⟨hu, hv⟩]
  have hdep2 : DependsOn B {i : Fin n × Fin n | i.1 ∉ S ∧ i.2 ∈ S} := fun x y h => by
    have : (Sᶜ.filter fun u => ∀ v ∈ S, x (u, v) = false) =
        Sᶜ.filter fun u => ∀ v ∈ S, y (u, v) = false :=
      Finset.filter_congr fun u hu => forall₂_congr fun v hv => by
        rw [h (u, v) ⟨mem_compl.1 hu, hv⟩]
    simp only [B, this]
  have hdisj : Disjoint {i : Fin n × Fin n | i.1 ∈ S ∧ i.2 ∈ S}
      {i : Fin n × Fin n | i.1 ∉ S ∧ i.2 ∈ S} :=
    Set.disjoint_left.2 fun i h1 h2 => h2.1 h1.1
  have heq : pr p (fun x => s055Ind S x ∧ ¬ (m₁ ≤ (s055cls x S).card ∧
      (s055cls x S).card ≤ m₂)) = pr p (s055Ind S) * pr p B := by
    rw [← pr_and hdep1 hdep2 hdisj]
    exact pr_congr fun x => by simp only [B, s055_cls_eq]
  rw [heq, s055_pr_ind]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) _)
  have hc := s055_cheb_rows (p := p) hp hp1 Sᶜ S (s := μ - m₁) (by linarith)
  have hc' := s055_cheb_rows (p := p) hp hp1 Sᶜ S (s := m₂ - μ) (by linarith)
  rw [hSc] at hc hc'
  refine (pr_mono hp hp1 (B := fun x =>
    μ - m₁ ≤ |((Sᶜ.filter fun u => ∀ v ∈ S, x (u, v) = false).card : ℝ) - μ| ∨
    m₂ - μ ≤ |((Sᶜ.filter fun u => ∀ v ∈ S, x (u, v) = false).card : ℝ) - μ|) ?_).trans
    ((pr_or_le hp hp1 _ _).trans (add_le_add hc hc'))
  intro x hx
  simp only [B, not_and_or, not_le] at hx
  rcases hx with h | h
  · left
    have : ((Sᶜ.filter fun u => ∀ v ∈ S, x (u, v) = false).card : ℝ) < m₁ := by exact_mod_cast h
    rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
  · right
    have : (m₂ : ℝ) < (Sᶜ.filter fun u => ∀ v ∈ S, x (u, v) = false).card := by exact_mod_cast h
    rw [abs_of_pos (by linarith)]; linarith

lemma s055_pr_fail_le_eps2 (hp0 : 0 < p) (hp1 : p < 1) (S a : Finset (Fin n)) (m₁ m₂ : ℕ)
    (had : Disjoint a S) (h1 : m₁ ≤ a.card) (h2 : a.card ≤ m₂)
    (hlo : 0 < ((n : ℝ) - S.card - m₂) * (1 - p) ^ m₂) :
    pr p (s055Fail p S a) ≤ s055eps2 p n S.card m₁ m₂ := by
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  set k := S.card
  set c := a.card
  have hcard : (((S ∪ a)ᶜ.card : ℕ) : ℝ) = n - k - c := by
    have h := Finset.card_add_card_compl (S ∪ a)
    rw [Fintype.card_fin, Finset.card_union_of_disjoint had.symm] at h
    have h' : ((S ∪ a)ᶜ.card : ℝ) + (k + c) = n := by exact_mod_cast (by omega : _ = n)
    linarith
  have hμ : s055mu p S a = ((n : ℝ) - k - c) * (1 - p) ^ c := by rw [s055mu, hcard]
  have hc1 : (m₁ : ℝ) ≤ c := by exact_mod_cast h1
  have hc2 : (c : ℝ) ≤ m₂ := by exact_mod_cast h2
  have hpow1 : (1 - p) ^ c ≤ (1 - p) ^ m₁ := pow_le_pow_of_le_one hq0.le hq1 h1
  have hpow2 : (1 - p) ^ m₂ ≤ (1 - p) ^ c := pow_le_pow_of_le_one hq0.le hq1 h2
  have hqm₂ : 0 < (1 - p) ^ m₂ := pow_pos hq0 _
  have hnk : 0 < (n : ℝ) - k - m₂ := pos_of_mul_pos_left hlo hqm₂.le
  have hlo' : ((n : ℝ) - k - m₂) * (1 - p) ^ m₂ ≤ s055mu p S a := by
    rw [hμ]; exact mul_le_mul (by linarith) hpow2 hqm₂.le (by linarith)
  have hhi : s055mu p S a ≤ n * (1 - p) ^ m₁ := by
    rw [hμ]
    exact mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) k]) hpow1
      (pow_nonneg hq0.le _) (Nat.cast_nonneg _)
  have hμpos : 0 < s055mu p S a := lt_of_lt_of_le hlo hlo'
  refine (s055_pr_fail_le hp0.le hp1.le S a hμpos).trans ?_
  unfold s055eps2
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have t1 : ((k : ℝ) + c) * (1 - p) ^ c ≤ (k + m₂) * (1 - p) ^ m₁ :=
    mul_le_mul (by linarith) hpow1 (pow_nonneg hq0.le _) (by positivity)
  have t2 : 4 / s055mu p S a ≤ 4 / (((n : ℝ) - k - m₂) * (1 - p) ^ m₂) :=
    div_le_div_of_nonneg_left (by norm_num) hlo hlo'
  have t3 : (n : ℝ) * Real.exp (-p * (s055mu p S a / 2)) ≤
      n * Real.exp (-p * (((n : ℝ) - k - m₂) * (1 - p) ^ m₂ / 2)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hn
  have t4 : (n : ℝ) * Real.exp (-p * (n - k - c - 3 * s055mu p S a / 2)) ≤
      n * Real.exp (-p * (n - k - m₂ - 3 * (n * (1 - p) ^ m₁) / 2)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hn
  linarith

/-- The number of `k`-sets meeting a given `k`-set `S` in `i` points is at most
`C(k,i) C(n-k,k-i)`, so a sum over `k`-sets of a function of `|S ∩ S'|` is bounded. -/
lemma s055_sum_inter_le (S : Finset (Fin n)) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ S' ∈ (univ : Finset (Fin n)).powersetCard S.card, f (S ∩ S').card ≤
      ∑ i ∈ range (S.card + 1),
        (S.card.choose i : ℝ) * ((n - S.card).choose (S.card - i) : ℝ) * f i := by
  classical
  set k := S.card
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun S' => (S ∩ S').card) (t := range (k + 1))
    (fun S' _ => mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_card inter_subset_left)))]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.sum_congr rfl (fun S' hS' => by rw [(mem_filter.1 hS').2]), Finset.sum_const,
    nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf i)
  have hcard : (((univ : Finset (Fin n)).powersetCard k).filter
      fun S' => (S ∩ S').card = i).card ≤ (S.powersetCard i ×ˢ Sᶜ.powersetCard (k - i)).card := by
    refine Finset.card_le_card_of_injOn (fun S' => (S ∩ S', S' \ S)) ?_ ?_
    · intro S' hS'
      rw [mem_coe, mem_filter, mem_powersetCard] at hS'
      rw [mem_coe, mem_product, mem_powersetCard, mem_powersetCard]
      refine ⟨⟨inter_subset_left, hS'.2⟩, ?_, ?_⟩
      · intro u hu; exact mem_compl.2 (Finset.mem_sdiff.1 hu).2
      · show (S' \ S).card = k - i
        have h1 := Finset.card_sdiff_add_card_inter S' S
        have h2 : (S' ∩ S).card = i := by rw [inter_comm]; exact hS'.2
        have h3 := hS'.1.2
        omega
    · intro A _ B _ h
      simp only [Prod.mk.injEq] at h
      rw [← Finset.sdiff_union_inter A S, ← Finset.sdiff_union_inter B S, h.2, inter_comm A,
        inter_comm B, h.1]
  rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_compl,
    Fintype.card_fin] at hcard
  exact_mod_cast hcard

/-- **Lemma 34 at a fixed `n`, explicit**: for a `k`-set `S` (`k ≥ 1`) and class sizes in
`[m₁, m₂]` around the mean `(n-k) q^k`, the probability that `S` is independent but not the
cluster `P_3` of a `221`-partition is at most `(ε_C + ε_2) Pr(S independent)`. -/
theorem s055_lemma34_fixed (hp0 : 0 < p) (hp1 : p < 1) (S : Finset (Fin n)) (k m₁ m₂ : ℕ)
    (hSk : S.card = k) (hk : 1 ≤ k) (hm₁ : 1 ≤ m₁)
    (h1 : (m₁ : ℝ) < (n - k) * (1 - p) ^ k) (h2 : (n - k) * (1 - p) ^ k < m₂)
    (hlo : 0 < ((n : ℝ) - k - m₂) * (1 - p) ^ m₂) :
    pr p (fun x => s055Ind S x ∧ ¬ s055Good x S) ≤
      (s055epsC p n k m₁ m₂ + s055eps2 p n k m₁ m₂) * pr p (s055Ind S) := by
  have hq0 : 0 < 1 - p := by linarith
  have hmu1 : 0 < ((n : ℝ) - k) * (1 - p) ^ k := lt_of_le_of_lt (Nat.cast_nonneg _) h1
  have hε2 : 0 ≤ s055eps2 p n k m₁ m₂ := by
    unfold s055eps2
    have : 0 < ((n : ℝ) - k - m₂) * (1 - p) ^ m₂ := hlo
    have : (0 : ℝ) ≤ k + m₂ := by positivity
    positivity
  have hSne : S.Nonempty := by rw [← Finset.card_pos]; omega
  have := s055_bad_le hp0.le hp1.le S hSne (s055Ind S) (s055_dep_ind S) (fun x h => h) m₁ m₂
    hm₁ hε2 (fun a had ha1 ha2 => by
      have := s055_pr_fail_le_eps2 hp0 hp1 S a m₁ m₂ had ha1 ha2 (by rw [hSk]; exact hlo)
      rwa [hSk] at this)
  have hr := s055_pr_ind_range hp0.le hp1.le S m₁ m₂ (by rw [hSk]; exact h1)
    (by rw [hSk]; exact h2)
  rw [s055_pr_ind, hSk] at this ⊢
  rw [hSk] at hr
  have e : s055epsC p n k m₁ m₂ = ((n : ℝ) - k) * (1 - p) ^ k /
      (((n : ℝ) - k) * (1 - p) ^ k - m₁) ^ 2 +
      ((n : ℝ) - k) * (1 - p) ^ k / (m₂ - ((n : ℝ) - k) * (1 - p) ^ k) ^ 2 := rfl
  rw [e]
  nlinarith

/-- **Lemma 33, the second moment**: `∑_{S,S'} Pr(S, S' independent) ≤ (C(n,k) q^{k²})² R`. -/
lemma s055_pairs_le (hp1 : p < 1) (k : ℕ) (hkn : k ≤ n) :
    ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, ∑ S' ∈ (univ : Finset (Fin n)).powersetCard k,
      pr p (fun x => s055Ind S x ∧ s055Ind S' x) ≤
      (n.choose k : ℝ) * ((1 - p) ^ (k ^ 2)) ^ 2 * s055R p n k * n.choose k := by
  have hq0 : 0 < 1 - p := by linarith
  have hchoose : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  set 𝒮 := (univ : Finset (Fin n)).powersetCard k with h𝒮
  have hterm : ∀ S ∈ 𝒮, ∀ S' ∈ 𝒮, pr p (fun x => s055Ind S x ∧ s055Ind S' x) =
      ((1 - p) ^ (k ^ 2)) ^ 2 / (1 - p) ^ ((S ∩ S').card ^ 2) := by
    intro S hS S' hS'
    rw [s055_pr_ind_two, eq_div_iff (pow_pos hq0 _).ne', ← pow_add, ← pow_mul,
      s055_card_union_sq, (mem_powersetCard.1 hS).2, (mem_powersetCard.1 hS').2]
    ring_nf
  have hinner : ∀ S ∈ 𝒮, ∑ S' ∈ 𝒮, pr p (fun x => s055Ind S x ∧ s055Ind S' x) ≤
      ((1 - p) ^ (k ^ 2)) ^ 2 * (s055R p n k * n.choose k) := by
    intro S hS
    have hSk : S.card = k := (mem_powersetCard.1 hS).2
    rw [Finset.sum_congr rfl (hterm S hS)]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := s055_sum_inter_le S (fun i => ((1 - p) ^ (i ^ 2))⁻¹) fun i => by positivity
    rw [hSk] at this
    refine this.trans (le_of_eq ?_)
    rw [s055R, div_mul_cancel₀ _ hchoose.ne']
    exact Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv]
  calc _ ≤ ∑ _S ∈ 𝒮, ((1 - p) ^ (k ^ 2)) ^ 2 * (s055R p n k * n.choose k) :=
        Finset.sum_le_sum hinner
    _ = _ := by
        rw [Finset.sum_const, card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; ring

/-- **Theorem 32 for a fixed `n`** (Lemmas 31, 33, 34 combined, explicit): with `k`-sets,
class sizes in `[m₁, m₂]`, `Pr(no 221-partition) ≤ R / (1 - ε_C - ε_2)² - 1`. -/
theorem s055_bound_fixed (hp0 : 0 < p) (hp1 : p < 1) (k m₁ m₂ : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hm₁ : 1 ≤ m₁)
    (h1 : (m₁ : ℝ) < (n - k) * (1 - p) ^ k) (h2 : (n - k) * (1 - p) ^ k < m₂)
    (hlo : 0 < ((n : ℝ) - k - m₂) * (1 - p) ^ m₂)
    (hε : s055epsC p n k m₁ m₂ + s055eps2 p n k m₁ m₂ < 1) :
    pr p (fun x => ¬ MapsOnto (fun u v : Fin n => x (u, v) = true) frame221) ≤
      s055R p n k / (1 - (s055epsC p n k m₁ m₂ + s055eps2 p n k m₁ m₂)) ^ 2 - 1 := by
  classical
  have hq0 : 0 < 1 - p := by linarith
  set 𝒮 := (univ : Finset (Fin n)).powersetCard k with h𝒮
  set ε := s055epsC p n k m₁ m₂ + s055eps2 p n k m₁ m₂ with hεdef
  have hbad : ∀ S ∈ 𝒮, pr p (fun x => s055Ind S x ∧ ¬ s055Good x S) ≤
      ε * pr p (s055Ind S) := fun S hS =>
    s055_lemma34_fixed hp0 hp1 S k m₁ m₂ (mem_powersetCard.1 hS).2 hk hm₁ h1 h2 hlo
  have hEY : ∑ S ∈ 𝒮, pr p (s055Ind S) = (n.choose k : ℝ) * (1 - p) ^ (k ^ 2) := by
    rw [Finset.sum_congr rfl fun S hS => by rw [s055_pr_ind, (mem_powersetCard.1 hS).2],
      Finset.sum_const, card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hchoose : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  have hpos : 0 < ∑ S ∈ 𝒮, pr p (s055Ind S) := by rw [hEY]; positivity
  have hmain := s055_second_moment hp0.le hp1.le 𝒮 s055Ind hε hbad hpos
  refine hmain.trans ?_
  -- the second moment
  have hEY2 := s055_pairs_le (p := p) hp1 k hkn
  have h1ε : 0 < 1 - ε := by linarith
  rw [hEY]
  have hden : 0 < (1 - ε) ^ 2 * ((n.choose k : ℝ) * (1 - p) ^ (k ^ 2)) ^ 2 := by positivity
  have := div_le_div_of_nonneg_right hEY2 hden.le
  have e : (n.choose k : ℝ) * ((1 - p) ^ (k ^ 2)) ^ 2 * s055R p n k * n.choose k /
      ((1 - ε) ^ 2 * ((n.choose k : ℝ) * (1 - p) ^ (k ^ 2)) ^ 2) = s055R p n k / (1 - ε) ^ 2 := by
    have : (1 - p) ^ (k ^ 2) ≠ 0 := (pow_pos hq0 _).ne'
    field_simp
  linarith

end IndepSets

/-! ## Theorem 32: frame `221` is present for `q > 1/e` -/

/-- **Theorem 32** (monograph `thm:221-present-q-large`, superseded by S55 in the book): for
`0 < p < 1` with `q = 1 - p > 1/e` (in particular `p = 1/2`), the random frame has a
`221`-partition with probability tending to `1`: frame `221` is present. -/
theorem s055_present_q_large {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : 1 < Real.exp 1 * (1 - p)) : Modal.Present p frame221 := by
  obtain ⟨hev, hB, -⟩ := s055_analysis hp0 hp1 hq
  have hbound : ∀ᶠ n : ℕ in atTop,
      pr p (fun x : Fin n × Fin n → Bool =>
        ¬ MapsOnto (fun u v : Fin n => x (u, v) = true) frame221) ≤ s055B p n := by
    filter_upwards [hev] with n h
    obtain ⟨hk1, hkn, hm1, h1, h2, hlo, hε, h2k, hkL, hr, hx, hy⟩ := h
    have hfix := s055_bound_fixed hp0 hp1 (s055k p n) (s055m₁ p n) (s055m₂ p n) hk1 hkn hm1 h1 h2
      hlo hε
    have hR := s055_R_le (q := 1 - p) (by linarith) (by linarith) n (s055k p n) h2k hkL hr hx hy
    rw [sub_sub_cancel] at hR
    refine hfix.trans ?_
    unfold s055B
    have hpos : 0 < (1 - s055ε p n) ^ 2 := by
      have : 0 < 1 - s055ε p n := by linarith
      positivity
    have : s055R p n (s055k p n) / (1 - s055ε p n) ^ 2 ≤
        (1 / (1 - s055x p n) + 1 / ((1 - s055y p n) * s055EI p n)) / (1 - s055ε p n) ^ 2 :=
      div_le_div_of_nonneg_right hR hpos.le
    unfold s055ε at this ⊢
    linarith
  unfold Modal.Present
  have hnot : Tendsto (fun n => pr p (fun x : Fin n × Fin n → Bool =>
      ¬ MapsOnto (fun u v : Fin n => x (u, v) = true) frame221)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
      (Eventually.of_forall fun n => pr_nonneg hp0.le hp1.le _) hbound
  have e : ∀ n, prob p (fun E : Config n => MapsOnto (rel E) frame221) =
      1 - pr p (fun x : Fin n × Fin n → Bool =>
        ¬ MapsOnto (fun u v : Fin n => x (u, v) = true) frame221) := by
    intro n
    rw [prob_eq_pr]
    have := pr_add_not (p := p) (fun x : Fin n × Fin n → Bool =>
      MapsOnto (fun u v : Fin n => x (u, v) = true) frame221)
    have h' : pr p (fun x : Fin n × Fin n → Bool =>
        MapsOnto (rel (fun u v => x (u, v))) frame221) =
        pr p (fun x : Fin n × Fin n → Bool =>
          MapsOnto (fun u v : Fin n => x (u, v) = true) frame221) := rfl
    linarith
  simp only [e]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hnot

/-! ## Theorem 55(a): the reduction to the second moment of `W''` -/

/-- The pre-event of Theorem 55(a): `S` is independent and its class `Z(S) \ S` has `c` points. -/
def s055F'' (c : ℕ) {n : ℕ} (S : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  s055Ind S x ∧ (s055cls x S).card = c

lemma s055_dep_F'' (c : ℕ) {n : ℕ} (S : Finset (Fin n)) :
    DependsOn (s055F'' c S) {i : Fin n × Fin n | i.2 ∈ S} := fun x y h => by
  unfold s055F''
  rw [s055_dep_cls S h]
  exact and_congr (s055_dep_ind S x y h) Iff.rfl

/-- **Theorem 55(a), reduced to its step 3.** Let `k = k(n)`, `c = c(n)` be sizes such that
the explicit bound of step 2 tends to `0`, and let `W''` count the independent `k`-sets whose
class has `c` points. If `E[W''²]/E[W'']² → 1` (step 3 of the book's proof, **a hypothesis
here**), then frame `221` is present. Steps 2 (Lemma 34 with a given class) and the
second-moment inequality are verified. -/
theorem s055_present_of_second_moment {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k c : ℕ → ℕ)
    (hev : ∀ᶠ n : ℕ in atTop, 1 ≤ k n ∧ 1 ≤ c n ∧
      0 < ((n : ℝ) - k n - c n) * (1 - p) ^ c n ∧
      0 < ∑ S ∈ (univ : Finset (Fin n)).powersetCard (k n), pr p (s055F'' (c n) S))
    (hε : Tendsto (fun n => s055eps2 p n (k n) (c n) (c n)) atTop (𝓝 0))
    (hsm : Tendsto (fun n : ℕ =>
      (∑ S ∈ (univ : Finset (Fin n)).powersetCard (k n),
        ∑ S' ∈ (univ : Finset (Fin n)).powersetCard (k n),
          pr p (fun x => s055F'' (c n) S x ∧ s055F'' (c n) S' x)) /
      (∑ S ∈ (univ : Finset (Fin n)).powersetCard (k n), pr p (s055F'' (c n) S)) ^ 2)
      atTop (𝓝 1)) :
    Modal.Present p frame221 := by
  classical
  have hbound : ∀ᶠ n : ℕ in atTop,
      pr p (fun x : Fin n × Fin n → Bool =>
        ¬ MapsOnto (fun u v : Fin n => x (u, v) = true) frame221) ≤
      ((∑ S ∈ (univ : Finset (Fin n)).powersetCard (k n),
        ∑ S' ∈ (univ : Finset (Fin n)).powersetCard (k n),
          pr p (fun x => s055F'' (c n) S x ∧ s055F'' (c n) S' x)) /
      (∑ S ∈ (univ : Finset (Fin n)).powersetCard (k n), pr p (s055F'' (c n) S)) ^ 2) /
        (1 - s055eps2 p n (k n) (c n) (c n)) ^ 2 - 1 := by
    filter_upwards [hev, hε.eventually (gt_mem_nhds one_pos)] with n h hε1
    obtain ⟨hk1, hc1, hlo, hpos⟩ := h
    have hε0 : 0 ≤ s055eps2 p n (k n) (c n) (c n) := by
      unfold s055eps2
      have : (0 : ℝ) ≤ (k n : ℝ) + c n := by positivity
      have : 0 ≤ ((k n : ℝ) + c n) * (1 - p) ^ c n := mul_nonneg this (pow_nonneg (by linarith) _)
      have := div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hlo.le
      have h3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Real.exp_pos
        (-p * (((n : ℝ) - k n - c n) * (1 - p) ^ c n / 2))).le
      have h4 := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Real.exp_pos
        (-p * (n - k n - c n - 3 * (n * (1 - p) ^ c n) / 2))).le
      linarith
    have hbad : ∀ S ∈ (univ : Finset (Fin n)).powersetCard (k n),
        pr p (fun x => s055F'' (c n) S x ∧ ¬ s055Good x S) ≤
          s055eps2 p n (k n) (c n) (c n) * pr p (s055F'' (c n) S) := by
      intro S hS
      have hSk : S.card = k n := (mem_powersetCard.1 hS).2
      have hSne : S.Nonempty := by rw [← Finset.card_pos]; omega
      have := s055_bad_le hp0.le hp1.le S hSne (s055F'' (c n) S) (s055_dep_F'' (c n) S)
        (fun x h => h.1) (c n) (c n) hc1 hε0 (fun a had ha1 ha2 => by
          have := s055_pr_fail_le_eps2 hp0 hp1 S a (c n) (c n) had ha1 ha2
            (by rw [hSk]; exact hlo)
          rwa [hSk] at this)
      have h0 : pr p (fun x => s055F'' (c n) S x ∧
          ¬ (c n ≤ (s055cls x S).card ∧ (s055cls x S).card ≤ c n)) = 0 :=
        (pr_congr fun x => by
          simp only [s055F'', iff_false, not_and]; intro _ h; omega).trans pr_false
      rw [h0, zero_add] at this
      linarith
    have := s055_second_moment hp0.le hp1.le _ (s055F'' (c n)) hε1 hbad hpos
    refine this.trans (le_of_eq ?_)
    have : (1 - s055eps2 p n (k n) (c n) (c n)) ≠ 0 := by linarith
    field_simp
  unfold Modal.Present
  have hlim : Tendsto (fun n : ℕ =>
      ((∑ S ∈ (univ : Finset (Fin n)).powersetCard (k n),
        ∑ S' ∈ (univ : Finset (Fin n)).powersetCard (k n),
          pr p (fun x => s055F'' (c n) S x ∧ s055F'' (c n) S' x)) /
      (∑ S ∈ (univ : Finset (Fin n)).powersetCard (k n), pr p (s055F'' (c n) S)) ^ 2) /
        (1 - s055eps2 p n (k n) (c n) (c n)) ^ 2 - 1) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n => (1 - s055eps2 p n (k n) (c n) (c n)) ^ 2) atTop (𝓝 1) := by
      have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hε).pow 2
      simpa using this
    have := (hsm.div h3 one_ne_zero).sub_const 1
    simpa using this
  have hnot : Tendsto (fun n => pr p (fun x : Fin n × Fin n → Bool =>
      ¬ MapsOnto (fun u v : Fin n => x (u, v) = true) frame221)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun n => pr_nonneg hp0.le hp1.le _) hbound
  have e : ∀ n, prob p (fun E : Config n => MapsOnto (rel E) frame221) =
      1 - pr p (fun x : Fin n × Fin n → Bool =>
        ¬ MapsOnto (fun u v : Fin n => x (u, v) = true) frame221) := by
    intro n
    rw [prob_eq_pr]
    have := pr_add_not (p := p) (fun x : Fin n × Fin n → Bool =>
      MapsOnto (fun u v : Fin n => x (u, v) = true) frame221)
    have h' : pr p (fun x : Fin n × Fin n → Bool =>
        MapsOnto (rel (fun u v => x (u, v))) frame221) =
        pr p (fun x : Fin n × Fin n → Bool =>
          MapsOnto (fun u v : Fin n => x (u, v) = true) frame221) := rfl
    linarith
  simp only [e]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hnot

/-- **Theorem 32** at `p = 1/2`. -/
theorem s055_present_half : Modal.Present (1 / 2) frame221 :=
  s055_present_q_large (by norm_num) (by norm_num) (by
    have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith)

/-- **Theorem 32, second sentence**: for `q > 1/e`, `χ_221 ∉ ML^as`. -/
theorem s055_chi_notMem_MLas {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : 1 < Real.exp 1 * (1 - p)) : Modal.chi frame221 ∉ MLas p (Option (Fin 3)) := by
  intro h
  have hv := Modal.validOn_of_present hp0.le hp1.le (s055_present_q_large hp0 hp1 hq) h
  have hself : MapsOnto frame221 frame221 :=
    ⟨id, Function.surjective_id, ⟨fun _ _ h => h, fun _ t h => ⟨t, h, rfl⟩⟩⟩
  exact (Modal.lemma_2_2 frame221 (s017codeFrame_central 3 221).twoStepComplete frame221).2
    hself hv

/-! ## Lemmas 33 and 34 as stated in the book -/

section Lemma33

variable {n : ℕ} {p : ℝ}

/-- `I`: the number of independent `k`-sets. -/
noncomputable def s055I (k : ℕ) (x : Fin n × Fin n → Bool) : ℝ := by
  classical
  exact ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, if s055Ind S x then (1 : ℝ) else 0

lemma s055_ex_I (k : ℕ) : ex p (s055I (n := n) k) = (n.choose k : ℝ) * (1 - p) ^ (k ^ 2) := by
  classical
  unfold s055I
  rw [s055_ex_sum, Finset.sum_congr rfl fun S hS => by
    rw [s055_ex_ind, s055_pr_ind, (mem_powersetCard.1 hS).2]]
  rw [Finset.sum_const, card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma s055_ex_I2 (k : ℕ) : ex p (fun x => s055I (n := n) k x ^ 2) =
    ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, ∑ S' ∈ (univ : Finset (Fin n)).powersetCard k,
      pr p (fun x => s055Ind S x ∧ s055Ind S' x) := by
  classical
  have : ∀ x, s055I (n := n) k x ^ 2 = ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
      ∑ S' ∈ (univ : Finset (Fin n)).powersetCard k,
        if (s055Ind S x ∧ s055Ind S' x) then (1 : ℝ) else 0 := by
    intro x
    simp only [s055I, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun S' _ => ?_
    by_cases h1 : s055Ind S x <;> by_cases h2 : s055Ind S' x <;> simp [h1, h2]
  simp only [this]
  rw [s055_ex_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [s055_ex_sum]
  exact Finset.sum_congr rfl fun S' _ => s055_ex_ind _

/-- Chebyshev's inequality in the form used by Lemma 33. -/
lemma s055_pr_le_half (hp : 0 ≤ p) (hp1 : p ≤ 1) (f : (Fin n × Fin n → Bool) → ℝ)
    (hμ : 0 < ex p f) :
    pr p (fun x => f x ≤ ex p f / 2) ≤ 4 * (ex p (fun x => f x ^ 2) / ex p f ^ 2 - 1) := by
  classical
  set μ := ex p f
  have hvar : ∑ x, wt p x * (f x - μ) ^ 2 = ex p (fun x => f x ^ 2) - μ ^ 2 := by
    have e : ∑ x, wt p x * (f x - μ) ^ 2 =
        ex p (fun x => f x ^ 2) - 2 * μ * μ + μ ^ 2 * ∑ x : Fin n × Fin n → Bool, wt p x := by
      have e2 : 2 * μ * μ = 2 * μ * ∑ x, wt p x * f x := rfl
      rw [e2, ex, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e, sum_wt]; ring
  have key : μ ^ 2 / 4 * pr p (fun x => f x ≤ μ / 2) ≤ ex p (fun x => f x ^ 2) - μ ^ 2 := by
    rw [← hvar, pr, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hw := wt_nonneg hp hp1 x
    split_ifs with h
    · have : μ ^ 2 / 4 ≤ (f x - μ) ^ 2 := by nlinarith
      nlinarith
    · simp only [mul_zero]; exact mul_nonneg hw (sq_nonneg _)
  have hμ2 : 0 < μ ^ 2 := by positivity
  rw [div_sub_one hμ2.ne', mul_div_assoc', le_div_iff₀ hμ2]
  nlinarith

/-- **Lemma 33** (`lem:independent-sets-exist`), for `q > 1/e` and the book's `k`: the expected
number of independent `k`-sets tends to `∞`, and `Pr(I ≤ E I/2) → 0`. -/
theorem s055_lemma33 (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 < Real.exp 1 * (1 - p)) :
    Tendsto (fun n => ex p (s055I (n := n) (s055k p n))) atTop atTop ∧
    Tendsto (fun n => pr p (fun x : Fin n × Fin n → Bool =>
      s055I (s055k p n) x ≤ ex p (s055I (n := n) (s055k p n)) / 2)) atTop (𝓝 0) := by
  obtain ⟨hev, -, -, hx, hy, hz, hEI⟩ := s055_analysis hp0 hp1 hq
  have hEIeq : ∀ n, ex p (s055I (n := n) (s055k p n)) = s055EI p n := fun n => s055_ex_I _
  simp only [hEIeq]
  constructor
  · have h : Tendsto (fun n => 1 / s055EI p n) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hz, hEI.mono fun n h => one_div_pos.2 h⟩
    refine (tendsto_inv_nhdsGT_zero.comp h).congr fun n => ?_
    simp
  · have hlim : Tendsto (fun n => 4 * ((1 - s055x p n)⁻¹ + (1 - s055y p n)⁻¹ * (1 / s055EI p n)
        - 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => (1 - s055x p n)⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds.sub hx).inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0)
      have h2 : Tendsto (fun n => (1 - s055y p n)⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds.sub hy).inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0)
      have := ((h1.add (h2.mul hz)).sub_const 1).const_mul 4
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun n => pr_nonneg hp0.le hp1.le _) ?_
    filter_upwards [hev, hEI] with n h hpos
    obtain ⟨hk1, hkn, -, -, -, -, -, h2k, hkL, hr, hx1, hy1⟩ := h
    have hR := s055_R_le (q := 1 - p) (by linarith) (by linarith) n (s055k p n) h2k hkL hr hx1 hy1
    rw [sub_sub_cancel] at hR
    have hμ : 0 < ex p (s055I (n := n) (s055k p n)) := by rw [hEIeq]; exact hpos
    have hc := s055_pr_le_half hp0.le hp1.le _ hμ
    rw [hEIeq] at hc
    refine hc.trans ?_
    have hpairs := s055_pairs_le (p := p) hp1 (s055k p n) hkn
    rw [← s055_ex_I2] at hpairs
    have e : (n.choose (s055k p n) : ℝ) * ((1 - p) ^ (s055k p n ^ 2)) ^ 2 *
        s055R p n (s055k p n) * n.choose (s055k p n) = s055EI p n ^ 2 * s055R p n (s055k p n) := by
      unfold s055EI; ring
    rw [e] at hpairs
    have h1 : ex p (fun x => s055I (n := n) (s055k p n) x ^ 2) / s055EI p n ^ 2 ≤
        s055R p n (s055k p n) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h2 : 1 / ((1 - s055y p n) * s055EI p n) = (1 - s055y p n)⁻¹ * (1 / s055EI p n) := by
      rw [one_div, one_div, mul_inv]
    have hR' : s055R p n (s055k p n) ≤
        1 / (1 - s055x p n) + 1 / ((1 - s055y p n) * s055EI p n) := hR
    rw [one_div (1 - s055x p n), h2] at hR'
    linarith

/-- **Lemma 34** (`lem:221-given-set`), for `q > 1/e` and the book's `k`: there is `ε_n → 0`
(depending only on `n` and `q`) such that for every `k`-set `S`,
`Pr(S independent, but not the cluster P_3 of a 221-partition) ≤ ε_n Pr(S independent)`. -/
theorem s055_lemma34 (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 < Real.exp 1 * (1 - p)) :
    Tendsto (s055ε p) atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop, ∀ S : Finset (Fin n),
      S.card = s055k p n → pr p (fun x => s055Ind S x ∧ ¬ s055Good x S) ≤
        s055ε p n * pr p (s055Ind S) := by
  obtain ⟨hev, -, hε, -⟩ := s055_analysis hp0 hp1 hq
  refine ⟨hε, ?_⟩
  filter_upwards [hev] with n h S hS
  obtain ⟨hk1, -, hm1, h1, h2, hlo, -⟩ := h
  exact s055_lemma34_fixed hp0 hp1 S _ _ _ hS hk1 hm1 h1 h2 hlo

end Lemma33

end Modal.Random
