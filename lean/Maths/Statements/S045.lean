import Maths.Random.Cover
import Maths.Random.PathStages
import Maths.Statements.S171.Main
import Maths.Statements.S017
import Maths.Random.S045Sum

/-!
# S45 (monograph `thm:215-present`, Theorem [S45]): frame 215 is present at `p = 1/2`

Monograph chapter 6, section "Frame 215: the template", with Lemma 29 (`lem:215-determined`),
Lemmas 46–49 and Theorem 45; statement files `029`, `045`–`049` of the repository.

**Main result** (`S045_present`): `Present (1 / 2) frame215`, i.e. the probability that `𝒢_n`
maps onto frame 215 (`s017codeFrame 3 215`: among `y₁, y₂, y₃` all arrows except `y₂ → y₁`,
`y₂ → y₃` and the loop at `y₃`) tends to `1` at `p = 1/2`. Verified with no hypotheses. Also
`S045_chi`: `χ_{215} ∉ ML^as`.

## Structure (the book's template T1–T6)

* **Events.** `Good S C P` is the book's "`S` independent and `G_{S,C,P}`" ((g1)–(g5)).
  `good_unique`: `C` and `P` are determined by `S` (the remark after the definition of good
  sets); `NS_le`: `N_S ≤ 1_{S independent}`.
* **Lemma 29(2)** (`mapsOnto_of_good`): a good triple with nonempty parts, a point outside, and
  every point having a successor outside `S ∪ C ∪ P`, gives a 215-partition `(A, P, C, S)`.
  Condition (g4) is not needed here (only for uniqueness). Lemma 29(1) and Proposition 30 are not
  formalised (not needed for Theorem 45).
* **One configuration** (`pr_good`): `Pr(G_ω) = q^{k²+c(k+j)} ι e₀^{n-t}` exactly
  (`piG_eq`), by independence over the points (`good_iff`, `Ks_disjoint`). `ex_W`:
  `E W = C(n,k) C(n-k,c) C(n-k-c,j) π`; `ex_W_sq`: `E[W²] = ∑_{S,S'} E[N_S N_{S'}]`.
* **Pairs with many common points.** `ex_pair_diag` (`i = k`), `ex_pair_ind` (the book's
  `B_i ≤ 1`), `ex_pair_R1` (the book's **Lemma 49**, with the sum over `C` bounded by the
  elementary symmetric bound `esymm_le` instead of counting by `x₁, x₂`); `card_meet_le`: at most
  `C(k,i) C(n-k,k-i)` sets `S'` meet `S` in `i` points.
* **Pairs with few common points** (the book's **Lemma 48**). `pr_pair_le` (Step 1: the absent
  arrows of both triples and the four requirements of each outside point; `pr_Eout_pair_le`:
  `Pr(E_v ∧ E'_v) ≤ e₀² + ∑_{16 pairs} q^{|K ∪ K'|}`); `card_Aset_inter` (the book's formula for
  `Λ`, as an upper bound); `lam_le` (`Λ ≤ ℓ₁ i + ℓ₁ a_C + M a_P` with `M = ℓ₂` or `M = c`);
  `pr_pair_linear`: the pair probability is at most `π²`-like factors times a sum of three
  terms that are products of weights over the points of the second triple. **Step 2 differs from
  the book**: instead of counting pairs by the overlap vector `(x₁,…,x₈)`, the three terms are
  summed over *all* second triples with `e_m(z) ≤ (∑ z)^m/m!` (`sum_Pi3_le`, `sum_R3_le`); the
  case split is `a_C ≤ ℓ₂, ov ≤ ℓ₃` / `a_C ≤ ℓ₂, ov > ℓ₃` / `a_C > ℓ₂` (with `θ^{a_C - ℓ₂} ≥ 1`
  and `θ'^{ov - ℓ₃} ≥ 1`), where the book uses "large overlap".
* **The reduction** (`prob_not_maps_le`, any `0 < p < 1`, any sizes and parameters):
  `Pr(no 215-partition) ≤ E[W²]/E[W]² - 1 + n C(n,t) q^{n-t}` with `E[W²] ≤ EW2` explicit
  (`ex_W_sq_le`); Chebyshev is `pr_eq_zero_le` of `Maths/Random/Cover.lean`.
* **Analysis at `p = 1/2`.** Sizes `k = ⌈L - log₂ L - 3/2⌉`, `c = ⌈L - log₂ L + 1/2⌉ = k + 2`,
  `j = ⌈L⌉` (`L = log₂ n`; these are the book's "smallest `k` with `n 2^{-k} ≤ 2√2 L`" etc.),
  `ℓ₁ = ⌊L/3⌋`, `ℓ₂ = ⌊L/2⌋`, `ℓ₃ = ⌊L/4⌋`, `θ = 2^{ℓ₁}`, `θ' = 2^{ℓ₃}`. `facts_eventually`
  collects the facts used; `Facts.bound_le` bounds the reduction by
  `g/(1-h) - 1 + (1 + (L+2) 2e γ)/E W + (L+2) e^{3L} β^{ℓ₃}/E W² + 2^{...}` with explicit `g → 1`,
  `h, γ, β → 0` (`Maths/Random/S045Sum.lean`); `S045_of_lemma46` gives presence from
  `E W → ∞`.
* **Lemma 46** (`lemma46`, `EW_ge_exp`): `E W ≥ e^{0.49 L - 12 log(L+1) - 20}`, by the book's
  argument (`C(N,r) ≥ (N-r+1)^r/r!`, `r! ≤ e r (r/e)^r` from Stirling's sequence,
  `log(1-x) ≥ -x - 2x²`, and `Φ(γ) = 3 + 3 log γ - 2 log 2 - 3γ/2 ≥ 0.49` on `[√2, 2√2]` by the
  chord of `log`, `phi_ge`), using `c = k + 2`, i.e. `β = γ/4`.

## Not verified / differences

* Only `p = 1/2` is concluded; the reduction `prob_not_maps_le` holds for every `p`, but the
  analysis (and S53, `p < 0.7485`) is not done for other `p`.
* The book's explicit constants (`E W ≥ L^{-8} e^{0.49 L}`, `Δ ≤ e^{121 L}`, the ranges'
  bounds `(2L²/√n)^i` etc.) are replaced by others (`e^{192 L}` from 16 failure pairs; the bound
  becomes small only for very large `n`, roughly `n ≥ 2^{1000}` by a float evaluation); only the
  limit is verified, not a rate.
* Lemma 47 is used in the form `C(k,d) C(n-k,d) 2^{-(k²-(k-d)²)} ≤ (k n 2^{-2k} 2^d)^d`
  (`Facts.X_le`, the book's (b)); the book's (a) is not needed.
* No error was found in the book's proof; all its steps hold (with the reorganisation above).
-/

namespace Modal.S045

open Modal.Random Finset

/-! ## Events -/

section events

variable {n : ℕ}

/-- The triple `(S, C, P)` is good: (g1)–(g5) of the monograph and `S` independent. -/
def Good (S C P : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ u ∈ S, ∀ v ∈ S, x (u, v) = false) ∧
  (∀ u ∈ C, ∀ v ∈ S ∪ P, x (u, v) = false) ∧
  (∀ u, u ∉ S → u ∉ C → ∃ v ∈ S, x (u, v) = true) ∧
  (∀ u, ∃ v ∈ C, x (u, v) = true) ∧
  (∀ u, u ∉ S → u ∉ C → u ∉ P → ∃ v ∈ C, x (v, u) = true) ∧
  (∀ u, u ∉ C → ∃ v ∈ P, x (u, v) = true)

/-- The four sets of arrows that the requirements of a point `u` look at: arrows from `u` into
`S`, `C`, `P`, and arrows from `C` to `u`. -/
def H (S C P : Finset (Fin n)) (u : Fin n) : Fin 4 → Finset (Fin n × Fin n)
  | 0 => {u} ×ˢ S
  | 1 => {u} ×ˢ C
  | 2 => {u} ×ˢ P
  | 3 => C ×ˢ {u}

/-- Which of the four requirements apply to `u`. -/
def Mk (S C P : Finset (Fin n)) (u : Fin n) : Finset (Fin 4) :=
  if u ∈ S then {1, 2} else if u ∈ C then {1} else if u ∈ P then {0, 1, 2} else univ

/-- The arrows out of `u` that must be absent. -/
def Zs (S C P : Finset (Fin n)) (u : Fin n) : Finset (Fin n × Fin n) :=
  if u ∈ S then {u} ×ˢ S else if u ∈ C then {u} ×ˢ (S ∪ P) else ∅

/-- The requirements of one point. -/
def Req (S C P : Finset (Fin n)) (u : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ Zs S C P u, x i = false) ∧ ∀ r ∈ Mk S C P u, ∃ i ∈ H S C P u r, x i = true

/-- The arrows on which `Req u` depends. -/
def Ks (S C P : Finset (Fin n)) (u : Fin n) : Finset (Fin n × Fin n) :=
  Zs S C P u ∪ (Mk S C P u).biUnion (H S C P u)

variable {S C P : Finset (Fin n)}

lemma good_iff (hSC : Disjoint S C)
    (x : Fin n × Fin n → Bool) : Good S C P x ↔ ∀ u, Req S C P u x := by
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩ u
    by_cases hS : u ∈ S
    · have hC : u ∉ C := Finset.disjoint_left.1 hSC hS
      refine ⟨fun i hi => ?_, fun r hr => ?_⟩
      · simp only [Zs, hS, ite_true, Finset.mem_product, Finset.mem_singleton] at hi
        obtain ⟨h1', h2'⟩ := hi
        rw [show i = (u, i.2) from Prod.ext h1' rfl]; exact h0 u hS _ h2'
      · simp only [Mk, hS, ite_true, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · obtain ⟨v, hv, hx⟩ := h3 u; exact ⟨(u, v), by simp [H, hv], hx⟩
        · obtain ⟨v, hv, hx⟩ := h5 u hC; exact ⟨(u, v), by simp [H, hv], hx⟩
    by_cases hC : u ∈ C
    · refine ⟨fun i hi => ?_, fun r hr => ?_⟩
      · simp only [Zs, hS, hC, ite_true, ite_false, Finset.mem_product, Finset.mem_singleton] at hi
        obtain ⟨h1', h2'⟩ := hi
        rw [show i = (u, i.2) from Prod.ext h1' rfl]; exact h1 u hC _ h2'
      · simp only [Mk, hS, hC, ite_true, ite_false, Finset.mem_singleton] at hr
        subst hr
        obtain ⟨v, hv, hx⟩ := h3 u; exact ⟨(u, v), by simp [H, hv], hx⟩
    have hZ : Zs S C P u = ∅ := by simp [Zs, hS, hC]
    refine ⟨fun i hi => by simp [hZ] at hi, fun r _ => ?_⟩
    have a0 : ∃ i ∈ H S C P u 0, x i = true := by
      obtain ⟨v, hv, hx⟩ := h2 u hS hC; exact ⟨(u, v), by simp [H, hv], hx⟩
    have a1 : ∃ i ∈ H S C P u 1, x i = true := by
      obtain ⟨v, hv, hx⟩ := h3 u; exact ⟨(u, v), by simp [H, hv], hx⟩
    have a2 : ∃ i ∈ H S C P u 2, x i = true := by
      obtain ⟨v, hv, hx⟩ := h5 u hC; exact ⟨(u, v), by simp [H, hv], hx⟩
    by_cases hP : u ∈ P
    · fin_cases r
      · exact a0
      · exact a1
      · exact a2
      · simp [Mk, hS, hC, hP] at *
    · fin_cases r
      · exact a0
      · exact a1
      · exact a2
      · obtain ⟨v, hv, hx⟩ := h4 u hS hC hP; exact ⟨(v, u), by simp [H, hv], hx⟩
  · intro h
    have hreq := h
    refine ⟨fun u hu v hv => ?_, fun u hu v hv => ?_, fun u hS hC => ?_, fun u => ?_,
      fun u hS hC hP => ?_, fun u hC => ?_⟩
    · exact (h u).1 (u, v) (by simp [Zs, hu, hv])
    · have hS : u ∉ S := Finset.disjoint_right.1 hSC hu
      exact (h u).1 (u, v) (by simp only [Zs, hS, hu, ite_true, ite_false, Finset.mem_product,
        Finset.mem_singleton, true_and]; exact hv)
    · by_cases hP : u ∈ P
      · obtain ⟨i, hi, hx⟩ := (h u).2 0 (by simp [Mk, hS, hC, hP])
        simp only [H, Finset.mem_product, Finset.mem_singleton] at hi
        exact ⟨i.2, hi.2, by rw [show i = (u, i.2) from Prod.ext hi.1 rfl] at hx; exact hx⟩
      · obtain ⟨i, hi, hx⟩ := (h u).2 0 (by simp [Mk, hS, hC, hP])
        simp only [H, Finset.mem_product, Finset.mem_singleton] at hi
        exact ⟨i.2, hi.2, by rw [show i = (u, i.2) from Prod.ext hi.1 rfl] at hx; exact hx⟩
    · have h1 : (1 : Fin 4) ∈ Mk S C P u := by
        unfold Mk; split_ifs <;> simp
      obtain ⟨i, hi, hx⟩ := (h u).2 1 h1
      simp only [H, Finset.mem_product, Finset.mem_singleton] at hi
      exact ⟨i.2, hi.2, by rw [show i = (u, i.2) from Prod.ext hi.1 rfl] at hx; exact hx⟩
    · obtain ⟨i, hi, hx⟩ := (h u).2 3 (by simp [Mk, hS, hC, hP])
      simp only [H, Finset.mem_product, Finset.mem_singleton] at hi
      exact ⟨i.1, hi.1, by rw [show i = (i.1, u) from Prod.ext rfl hi.2] at hx; exact hx⟩
    · have h2 : (2 : Fin 4) ∈ Mk S C P u := by
        unfold Mk; split_ifs <;> simp_all
      obtain ⟨i, hi, hx⟩ := (h u).2 2 h2
      simp only [H, Finset.mem_product, Finset.mem_singleton] at hi
      exact ⟨i.2, hi.2, by rw [show i = (u, i.2) from Prod.ext hi.1 rfl] at hx; exact hx⟩

/-- The arrows of `Ks u`: out of `u` into `S ∪ C ∪ P`, or (for `u` outside) from `C` to `u`. -/
lemma mem_Ks {u : Fin n} {i : Fin n × Fin n} (hi : i ∈ Ks S C P u) :
    (i.1 = u ∧ i.2 ∈ S ∪ C ∪ P) ∨ (i.2 = u ∧ i.1 ∈ C ∧ u ∉ S ∪ C ∪ P) := by
  unfold Ks at hi
  rcases Finset.mem_union.1 hi with hi | hi
  · left
    unfold Zs at hi
    split_ifs at hi with h1 h2
    · simp only [Finset.mem_product, Finset.mem_singleton] at hi; exact ⟨hi.1, by simp [hi.2]⟩
    · simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_union] at hi
      exact ⟨hi.1, by simp; tauto⟩
    · simp at hi
  · obtain ⟨r, hr, hi⟩ := Finset.mem_biUnion.1 hi
    fin_cases r <;> simp only [H, Finset.mem_product, Finset.mem_singleton] at hi
    · left; exact ⟨hi.1, by simp [hi.2]⟩
    · left; exact ⟨hi.1, by simp [hi.2]⟩
    · left; exact ⟨hi.1, by simp [hi.2]⟩
    · right
      refine ⟨hi.2, hi.1, ?_⟩
      unfold Mk at hr
      split_ifs at hr <;> simp_all

lemma Ks_disjoint {u u' : Fin n} (h : u ≠ u') : Disjoint (Ks S C P u) (Ks S C P u') := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  rcases mem_Ks hi with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ <;>
    rcases mem_Ks hi' with ⟨b1, b2⟩ | ⟨b1, b2, b3⟩
  · exact h (a1.symm.trans b1)
  · exact b3 (b1 ▸ a2)
  · exact a3 (a1 ▸ b2)
  · exact h (a1.symm.trans b1)

end events

/-! ## Probabilities of requirements -/

section reqprob

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}

omit [Fintype ι] [DecidableEq ι] in
lemma dep_allFalse (K : Finset ι) :
    Modal.Random.DependsOn (fun x : ι → Bool => ∀ i ∈ K, x i = false) ↑K := fun x y h => by
  constructor
  · intro hx i hi; rw [← h i (Finset.mem_coe.2 hi)]; exact hx i hi
  · intro hy i hi; rw [h i (Finset.mem_coe.2 hi)]; exact hy i hi

omit [Fintype ι] [DecidableEq ι] in
lemma dep_someTrue (K : Finset ι) :
    Modal.Random.DependsOn (fun x : ι → Bool => ∃ i ∈ K, x i = true) ↑K := fun x y h => by
  constructor
  · rintro ⟨i, hi, hx⟩; exact ⟨i, hi, by rw [← h i (Finset.mem_coe.2 hi)]; exact hx⟩
  · rintro ⟨i, hi, hy⟩; exact ⟨i, hi, by rw [h i (Finset.mem_coe.2 hi)]; exact hy⟩

/-- A set of absent arrows and several sets each containing a present arrow, all disjoint. -/
lemma pr_req {κ : Type*} (Z : Finset ι) (M : Finset κ) (Hs : κ → Finset ι)
    (hZ : ∀ r ∈ M, Disjoint Z (Hs r))
    (hH : ∀ r ∈ M, ∀ s ∈ M, r ≠ s → Disjoint (Hs r) (Hs s)) :
    pr p (fun x => (∀ i ∈ Z, x i = false) ∧ ∀ r ∈ M, ∃ i ∈ Hs r, x i = true) =
      (1 - p) ^ Z.card * ∏ r ∈ M, (1 - (1 - p) ^ (Hs r).card) := by
  classical
  have hdep : Modal.Random.DependsOn (fun x : ι → Bool => ∀ r ∈ M, ∃ i ∈ Hs r, x i = true)
      (⋃ r ∈ M, ↑(Hs r)) :=
    DependsOn.forall_finset M (fun r x => ∃ i ∈ Hs r, x i = true) (fun r => ↑(Hs r))
      fun r _ => dep_someTrue _
  rw [pr_and (dep_allFalse Z) hdep ?_, pr_allFalse,
    pr_forall_finset M (fun r x => ∃ i ∈ Hs r, x i = true) (fun r => ↑(Hs r))
      (fun r _ => dep_someTrue _) (fun r hr s hs hrs => Finset.disjoint_coe.2 (hH r hr s hs hrs))]
  · congr 1
    exact Finset.prod_congr rfl fun r _ => pr_someTrue _
  · refine Set.disjoint_iUnion₂_right.2 fun r hr => Finset.disjoint_coe.2 (hZ r hr)

end reqprob


/-! ## Products and sums over the regions `S`, `C`, `P`, rest -/

section piece

variable {α : Type*} [DecidableEq α]

/-- The value attached to a point by its region. -/
def piece (S C P : Finset α) {β : Type*} (a b c d : β) (v : α) : β :=
  if v ∈ S then a else if v ∈ C then b else if v ∈ P then c else d

lemma filters_eq (T S C P : Finset α) (hSC : Disjoint S C) (hSP : Disjoint S P)
    (hCP : Disjoint C P) :
    T.filter (· ∈ S) = T ∩ S ∧ (T.filter (· ∉ S)).filter (· ∈ C) = T ∩ C ∧
      ((T.filter (· ∉ S)).filter (· ∉ C)).filter (· ∈ P) = T ∩ P ∧
      ((T.filter (· ∉ S)).filter (· ∉ C)).filter (· ∉ P) = T \ (S ∪ C ∪ P) := by
  refine ⟨Finset.filter_mem_eq_inter, ?_, ?_, ?_⟩ <;> ext v <;>
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union] <;>
    constructor <;> intro h
  · exact ⟨h.1.1, h.2⟩
  · exact ⟨⟨h.1, Finset.disjoint_right.1 hSC h.2⟩, h.2⟩
  · exact ⟨h.1.1.1, h.2⟩
  · exact ⟨⟨⟨h.1, Finset.disjoint_right.1 hSP h.2⟩, Finset.disjoint_right.1 hCP h.2⟩, h.2⟩
  · exact ⟨h.1.1.1, by tauto⟩
  · exact ⟨⟨⟨h.1, by tauto⟩, by tauto⟩, by tauto⟩

lemma prod_piece {β : Type*} [CommMonoid β] (T S C P : Finset α) (hSC : Disjoint S C)
    (hSP : Disjoint S P) (hCP : Disjoint C P) (a b c d : β) :
    ∏ v ∈ T, piece S C P a b c d v =
      a ^ (T ∩ S).card * b ^ (T ∩ C).card * c ^ (T ∩ P).card * d ^ (T \ (S ∪ C ∪ P)).card := by
  obtain ⟨h1, h2, h3, h4⟩ := filters_eq T S C P hSC hSP hCP
  unfold piece
  rw [Finset.prod_ite, Finset.prod_ite, Finset.prod_ite]
  simp only [Finset.prod_const, h1, h2, h3, h4, mul_assoc]

lemma sum_piece {β : Type*} [AddCommMonoid β] (T S C P : Finset α) (hSC : Disjoint S C)
    (hSP : Disjoint S P) (hCP : Disjoint C P) (a b c d : β) :
    ∑ v ∈ T, piece S C P a b c d v =
      (T ∩ S).card • a + (T ∩ C).card • b + (T ∩ P).card • c + (T \ (S ∪ C ∪ P)).card • d := by
  obtain ⟨h1, h2, h3, h4⟩ := filters_eq T S C P hSC hSP hCP
  unfold piece
  rw [Finset.sum_ite, Finset.sum_ite, Finset.sum_ite]
  simp only [Finset.sum_const, h1, h2, h3, h4]
  abel

lemma card_rest [Fintype α] (S C P : Finset α) (hSC : Disjoint S C) (hSP : Disjoint S P)
    (hCP : Disjoint C P) :
    (univ \ (S ∪ C ∪ P)).card = Fintype.card α - (S.card + C.card + P.card) := by
  rw [Finset.card_sdiff, Finset.card_univ, Finset.inter_univ,
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hSP, hCP⟩),
    Finset.card_union_of_disjoint hSC]

end piece

/-! ## The probability of a good triple -/

section goodprob

variable {n : ℕ} {p : ℝ}

/-- The probability of the requirements of a point, by its region. -/
noncomputable def reqVal (q : ℝ) (k c j : ℕ) : ℝ × ℝ × ℝ × ℝ :=
  (q ^ k * (1 - q ^ c) * (1 - q ^ j), q ^ (k + j) * (1 - q ^ c),
    (1 - q ^ k) * (1 - q ^ c) * (1 - q ^ j), (1 - q ^ k) * (1 - q ^ c) * (1 - q ^ j) * (1 - q ^ c))

/-- `e₀`: the probability of the four requirements of a point outside the configuration. -/
noncomputable def e0 (q : ℝ) (k c j : ℕ) : ℝ := (1 - q ^ k) * (1 - q ^ c) ^ 2 * (1 - q ^ j)

variable {S C P : Finset (Fin n)}

lemma card_single_prod (u : Fin n) (X : Finset (Fin n)) : ({u} ×ˢ X).card = X.card := by
  simp

lemma card_prod_single (u : Fin n) (X : Finset (Fin n)) : (X ×ˢ {u}).card = X.card := by
  simp

lemma disj_rows {u : Fin n} {X Y : Finset (Fin n)} (h : Disjoint X Y) :
    Disjoint ({u} ×ˢ X) ({u} ×ˢ Y) :=
  Finset.disjoint_product.2 (Or.inr h)

lemma disj_row_col {u : Fin n} {X : Finset (Fin n)} (hu : u ∉ C) :
    Disjoint ({u} ×ˢ X) (C ×ˢ {u}) :=
  Finset.disjoint_product.2 (Or.inl (Finset.disjoint_singleton_left.2 hu))

theorem pr_Req (hSC : Disjoint S C) (hSP : Disjoint S P) (hCP : Disjoint C P) (u : Fin n) :
    pr p (Req S C P u) =
      piece S C P (reqVal (1 - p) S.card C.card P.card).1
        (reqVal (1 - p) S.card C.card P.card).2.1 (reqVal (1 - p) S.card C.card P.card).2.2.1
        (reqVal (1 - p) S.card C.card P.card).2.2.2 u := by
  unfold Req piece reqVal
  by_cases hS : u ∈ S
  · have hC : u ∉ C := Finset.disjoint_left.1 hSC hS
    simp only [Zs, Mk, hS, ite_true]
    rw [pr_req]
    · rw [Finset.prod_pair (by decide)]
      simp only [H, card_single_prod]; ring
    · intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact disj_rows hSC
      · exact disj_rows hSP
    · intro r hr s hs hrs; simp only [Finset.mem_insert, Finset.mem_singleton] at hr hs
      rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
      · exact absurd rfl hrs
      · exact disj_rows hCP
      · exact disj_rows hCP.symm
      · exact absurd rfl hrs
  by_cases hC : u ∈ C
  · simp only [Zs, Mk, hS, hC, ite_true, ite_false]
    rw [pr_req]
    · simp only [Finset.prod_singleton, H, card_single_prod]
      rw [Finset.card_union_of_disjoint hSP, pow_add]
    · intro r hr; rw [Finset.mem_singleton.1 hr]
      exact disj_rows (Finset.disjoint_union_left.2 ⟨hSC, hCP.symm⟩)
    · intro r hr s hs hrs
      rw [Finset.mem_singleton.1 hr, Finset.mem_singleton.1 hs] at hrs; exact absurd rfl hrs
  by_cases hP : u ∈ P
  · simp only [Zs, Mk, hS, hC, hP, ite_true, ite_false]
    have := pr_req (p := p) (∅ : Finset (Fin n × Fin n)) ({0, 1, 2} : Finset (Fin 4))
      (H S C P u) (fun _ _ => Finset.disjoint_empty_left _) (by
        intro r hr s hs hrs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr hs
        rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;>
          first | exact absurd rfl hrs | exact disj_rows hSC | exact disj_rows hSP |
            exact disj_rows hCP | exact disj_rows hSC.symm | exact disj_rows hSP.symm |
            exact disj_rows hCP.symm)
    rw [this, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    simp only [H, card_single_prod, Finset.card_empty, pow_zero]; ring
  · simp only [Zs, Mk, hS, hC, hP, ite_false]
    have := pr_req (p := p) (∅ : Finset (Fin n × Fin n)) (univ : Finset (Fin 4))
      (H S C P u) (fun _ _ => Finset.disjoint_empty_left _) (by
        intro r _ s _ hrs
        fin_cases r <;> fin_cases s <;>
          first | exact absurd rfl hrs | exact disj_rows hSC | exact disj_rows hSP |
            exact disj_rows hCP | exact disj_rows hSC.symm | exact disj_rows hSP.symm |
            exact disj_rows hCP.symm | exact disj_row_col hC | exact (disj_row_col hC).symm)
    rw [this, Fin.prod_univ_four]
    simp only [H, card_single_prod, card_prod_single, Finset.card_empty, pow_zero]; ring

lemma dep_Req (u : Fin n) : Modal.Random.DependsOn (Req S C P u) ↑(Ks S C P u) := by
  unfold Req Ks
  refine ((dep_allFalse _).and (DependsOn.forall_finset _ (fun r x => ∃ i ∈ H S C P u r, x i = true)
    (fun r => ↑(H S C P u r)) fun r _ => dep_someTrue _)).mono ?_
  intro i hi
  simp only [Set.mem_union, Finset.mem_coe, Set.mem_iUnion, Finset.coe_union,
    Finset.coe_biUnion] at hi ⊢
  exact hi

/-- **The probability of a good triple** (the book's `q^{k²} π₀`). -/
theorem pr_good (hSC : Disjoint S C) (hSP : Disjoint S P) (hCP : Disjoint C P) :
    pr p (Good S C P) =
      (reqVal (1 - p) S.card C.card P.card).1 ^ S.card *
        (reqVal (1 - p) S.card C.card P.card).2.1 ^ C.card *
        (reqVal (1 - p) S.card C.card P.card).2.2.1 ^ P.card *
        (reqVal (1 - p) S.card C.card P.card).2.2.2 ^ (n - (S.card + C.card + P.card)) := by
  have h1 : pr p (Good S C P) = pr p (fun x => ∀ u ∈ (univ : Finset (Fin n)), Req S C P u x) :=
    pr_congr fun x => by rw [good_iff hSC]; simp
  rw [h1, pr_forall_finset univ (Req S C P) (fun u => ↑(Ks S C P u)) (fun u _ => dep_Req u)
    (fun u _ u' _ h => Finset.disjoint_coe.2 (Ks_disjoint h))]
  simp only [pr_Req hSC hSP hCP]
  rw [prod_piece _ _ _ _ hSC hSP hCP, card_rest _ _ _ hSC hSP hCP]
  simp [Fintype.card_fin]

end goodprob

/-! ## A good triple is determined by `S` -/

section determined

variable {n : ℕ} {S C P C' P' : Finset (Fin n)} {x : Fin n × Fin n → Bool}

lemma mem_C_iff (hg : Good S C P x) (hSC : Disjoint S C) (u : Fin n) :
    u ∈ C ↔ u ∉ S ∧ ∀ v ∈ S, x (u, v) = false := by
  constructor
  · intro hu
    exact ⟨Finset.disjoint_right.1 hSC hu, fun v hv => hg.2.1 u hu v (Finset.mem_union_left _ hv)⟩
  · rintro ⟨hS, hno⟩
    by_contra hC
    obtain ⟨v, hv, hx⟩ := hg.2.2.1 u hS hC
    rw [hno v hv] at hx; exact Bool.false_ne_true hx

lemma mem_P_iff (hg : Good S C P x) (hSP : Disjoint S P) (hCP : Disjoint C P) (u : Fin n) :
    u ∈ P ↔ u ∉ S ∧ u ∉ C ∧ ∀ w ∈ C, x (w, u) = false := by
  constructor
  · intro hu
    exact ⟨Finset.disjoint_right.1 hSP hu, Finset.disjoint_right.1 hCP hu,
      fun w hw => hg.2.1 w hw u (Finset.mem_union_right _ hu)⟩
  · rintro ⟨hS, hC, hno⟩
    by_contra hP
    obtain ⟨w, hw, hx⟩ := hg.2.2.2.2.1 u hS hC hP
    rw [hno w hw] at hx; exact Bool.false_ne_true hx

/-- `C` and `P` are determined by `S` (the book's remark after the definition of good sets). -/
theorem good_unique (hg : Good S C P x) (hg' : Good S C' P' x) (hSC : Disjoint S C)
    (hSP : Disjoint S P) (hCP : Disjoint C P) (hSC' : Disjoint S C') (hSP' : Disjoint S P')
    (hCP' : Disjoint C' P') : C = C' ∧ P = P' := by
  have hC : C = C' := by
    ext u; rw [mem_C_iff hg hSC, mem_C_iff hg' hSC']
  subst hC
  refine ⟨rfl, ?_⟩
  ext u; rw [mem_P_iff hg hSP hCP, mem_P_iff hg' hSP' hCP']

end determined

/-! ## The count `W` and its moments -/

section moments

variable {n : ℕ} {p : ℝ}

/-- `S` is independent. -/
def Ind (S : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ i ∈ S ×ˢ S, x i = false

noncomputable def ind (A : (Fin n × Fin n → Bool) → Prop) (x : Fin n × Fin n → Bool) : ℝ :=
  by classical exact if A x then 1 else 0

/-- `N_S`: the number of good triples with first set `S`. -/
noncomputable def NS (c j : ℕ) (S : Finset (Fin n)) (x : Fin n × Fin n → Bool) : ℝ :=
  ∑ C ∈ powersetCard c (univ \ S), ∑ P ∈ powersetCard j (univ \ (S ∪ C)), ind (Good S C P) x

/-- `W`: the number of good triples of sizes `k, c, j` (= the number of good sets). -/
noncomputable def Wc (k c j : ℕ) (x : Fin n × Fin n → Bool) : ℝ :=
  ∑ S ∈ powersetCard k (univ : Finset (Fin n)), NS c j S x

lemma ind_nonneg (A : (Fin n × Fin n → Bool) → Prop) (x) : 0 ≤ ind A x := by
  unfold ind; split_ifs <;> norm_num

lemma ind_le_one (A : (Fin n × Fin n → Bool) → Prop) (x) : ind A x ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

lemma mem_range_C {S C : Finset (Fin n)} {c : ℕ} (h : C ∈ powersetCard c (univ \ S)) :
    Disjoint S C ∧ C.card = c := by
  rw [Finset.mem_powersetCard] at h
  exact ⟨Finset.disjoint_right.2 fun u hu => (Finset.mem_sdiff.1 (h.1 hu)).2, h.2⟩

lemma mem_range_P {S C P : Finset (Fin n)} {j : ℕ} (h : P ∈ powersetCard j (univ \ (S ∪ C))) :
    Disjoint S P ∧ Disjoint C P ∧ P.card = j := by
  rw [Finset.mem_powersetCard] at h
  have : ∀ u ∈ P, u ∉ S ∧ u ∉ C := fun u hu => by
    have := (Finset.mem_sdiff.1 (h.1 hu)).2; simp only [Finset.mem_union, not_or] at this
    exact this
  exact ⟨Finset.disjoint_right.2 fun u hu => (this u hu).1,
    Finset.disjoint_right.2 fun u hu => (this u hu).2, h.2⟩

lemma NS_nonneg (c j : ℕ) (S : Finset (Fin n)) (x) : 0 ≤ NS c j S x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ind_nonneg _ _

/-- `N_S ≤ 1_{S independent}`: by `good_unique`. -/
theorem NS_le (c j : ℕ) (S : Finset (Fin n)) (x) : NS c j S x ≤ ind (Ind S) x := by
  classical
  by_cases h : ∃ C ∈ powersetCard c (univ \ S), ∃ P ∈ powersetCard j (univ \ (S ∪ C)),
      Good S C P x
  · obtain ⟨C0, hC0, P0, hP0, hg0⟩ := h
    obtain ⟨hSC0, -⟩ := mem_range_C hC0
    obtain ⟨hSP0, hCP0, -⟩ := mem_range_P hP0
    have hind : Ind S x := fun i hi => by
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hi
      rw [show i = (i.1, i.2) from rfl]; exact hg0.1 _ h1 _ h2
    have hval : NS c j S x = 1 := by
      unfold NS
      rw [Finset.sum_eq_single C0]
      · rw [Finset.sum_eq_single P0]
        · simp [ind, hg0]
        · intro P hP hne
          obtain ⟨hSP, hCP, -⟩ := mem_range_P hP
          simp only [ind]
          split_ifs with hg
          · exact absurd (good_unique hg0 hg hSC0 hSP0 hCP0 hSC0 hSP hCP).2 (Ne.symm hne)
          · rfl
        · intro h; exact absurd hP0 h
      · intro C hC hne
        obtain ⟨hSC, -⟩ := mem_range_C hC
        refine Finset.sum_eq_zero fun P hP => ?_
        obtain ⟨hSP, hCP, -⟩ := mem_range_P hP
        simp only [ind]
        split_ifs with hg
        · exact absurd (good_unique hg0 hg hSC0 hSP0 hCP0 hSC hSP hCP).1 (Ne.symm hne)
        · rfl
      · intro h; exact absurd hC0 h
    rw [hval]; simp [ind, hind]
  · push Not at h
    have : NS c j S x = 0 :=
      Finset.sum_eq_zero fun C hC => Finset.sum_eq_zero fun P hP => by simp [ind, h C hC P hP]
    rw [this]; exact ind_nonneg _ _

/-! ### Expectations -/

lemma ex_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin n × Fin n → Bool) → ℝ) :
    ex p (fun x => ∑ a ∈ s, f a x) = ∑ a ∈ s, ex p (f a) := by
  unfold ex
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma ex_ind (A : (Fin n × Fin n → Bool) → Prop) : ex p (ind A) = pr p A := by
  classical
  unfold ex pr ind
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

lemma ex_mono (hp : 0 ≤ p) (hp1 : p ≤ 1) {f g : (Fin n × Fin n → Bool) → ℝ}
    (h : ∀ x, f x ≤ g x) : ex p f ≤ ex p g := by
  unfold ex
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (wt_nonneg hp hp1 x)

lemma ind_mul_ind (A B : (Fin n × Fin n → Bool) → Prop) (x) :
    ind A x * ind B x = ind (fun y => A y ∧ B y) x := by
  classical
  unfold ind; by_cases hA : A x <;> by_cases hB : B x <;> simp [hA, hB]

lemma card_univ_sdiff (S : Finset (Fin n)) : (univ \ S).card = n - S.card := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

lemma card_univ_sdiff2 {S C : Finset (Fin n)} (h : Disjoint S C) :
    (univ \ (S ∪ C)).card = n - S.card - C.card := by
  rw [card_univ_sdiff, Finset.card_union_of_disjoint h, Nat.sub_sub]

/-- The probability of a good triple of sizes `k, c, j` (from `pr_good`). -/
noncomputable def piG (q : ℝ) (n k c j : ℕ) : ℝ :=
  (reqVal q k c j).1 ^ k * (reqVal q k c j).2.1 ^ c * (reqVal q k c j).2.2.1 ^ j *
    (reqVal q k c j).2.2.2 ^ (n - (k + c + j))

lemma pr_good' {S C P : Finset (Fin n)} {k c j : ℕ} (hS : S.card = k) (hC : C.card = c)
    (hP : P.card = j) (hSC : Disjoint S C) (hSP : Disjoint S P) (hCP : Disjoint C P) :
    pr p (Good S C P) = piG (1 - p) n k c j := by
  rw [pr_good hSC hSP hCP, hS, hC, hP]; rfl

/-- **The first moment.** `E W = C(n,k) C(n-k,c) C(n-k-c,j) π`. -/
theorem ex_W (k c j : ℕ) :
    ex p (Wc (n := n) k c j) =
      (n.choose k * (n - k).choose c * (n - k - c).choose j : ℝ) * piG (1 - p) n k c j := by
  unfold Wc NS
  rw [ex_sum]
  simp_rw [ex_sum, ex_ind]
  have : ∀ S ∈ powersetCard k (univ : Finset (Fin n)),
      ∑ C ∈ powersetCard c (univ \ S), ∑ P ∈ powersetCard j (univ \ (S ∪ C)), pr p (Good S C P)
        = ((n - k).choose c * (n - k - c).choose j : ℝ) * piG (1 - p) n k c j := by
    intro S hS
    have hSk := (Finset.mem_powersetCard.1 hS).2
    rw [Finset.sum_congr rfl fun C hC => Finset.sum_congr rfl fun P hP =>
      pr_good' hSk (mem_range_C hC).2 (mem_range_P hP).2.2 (mem_range_C hC).1
        (mem_range_P hP).1 (mem_range_P hP).2.1]
    rw [Finset.sum_congr rfl fun C hC => by
      rw [Finset.sum_const, Finset.card_powersetCard, card_univ_sdiff2 (mem_range_C hC).1,
        hSk, (mem_range_C hC).2]]
    rw [Finset.sum_const, Finset.card_powersetCard, card_univ_sdiff, hSk]
    simp only [nsmul_eq_mul]; ring
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]
  simp only [nsmul_eq_mul]; ring

/-- `E[W²] = ∑_{S,S'} E[N_S N_{S'}]`. -/
theorem ex_W_sq (k c j : ℕ) :
    ex p (fun x => Wc (n := n) k c j x ^ 2) =
      ∑ S ∈ powersetCard k (univ : Finset (Fin n)), ∑ S' ∈ powersetCard k (univ : Finset (Fin n)),
        ex p (fun x => NS c j S x * NS c j S' x) := by
  unfold Wc
  simp_rw [sq, Finset.sum_mul_sum]
  rw [ex_sum]
  simp_rw [ex_sum]

end moments

/-! ## Two counting tools -/

section counting

/-- `p^{m+1} + (m+1) z p^m ≤ (p+z)^{m+1}`. -/
lemma pow_add_ge (p z : ℝ) (hp : 0 ≤ p) (hz : 0 ≤ z) (m : ℕ) :
    p ^ (m + 1) + (m + 1) * z * p ^ m ≤ (p + z) ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 0 ≤ p ^ m := pow_nonneg hp m
    have h2 : 0 ≤ (m + 1 : ℝ) * z ^ 2 * p ^ m := by positivity
    calc p ^ (m + 1 + 1) + ((m + 1 : ℕ) + 1 : ℝ) * z * p ^ (m + 1)
        ≤ (p + z) * (p ^ (m + 1) + (m + 1) * z * p ^ m) := by
          push_cast; ring_nf; nlinarith [h2]
      _ ≤ (p + z) * (p + z) ^ (m + 1) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (p + z) ^ (m + 1 + 1) := by ring

/-- **The elementary symmetric bound** `e_m(z) ≤ (∑ z)^m / m!`. -/
theorem esymm_le {α : Type*} [DecidableEq α] (z : α → ℝ) (hz : ∀ v, 0 ≤ z v) (s : Finset α)
    (m : ℕ) : ∑ T ∈ powersetCard m s, ∏ v ∈ T, z v ≤ (∑ v ∈ s, z v) ^ m / m.factorial := by
  induction s using Finset.induction_on generalizing m with
  | empty =>
    cases m with
    | zero => simp
    | succ m => simp [Finset.powersetCard_eq_empty.2 (by simp : (∅ : Finset α).card < m + 1)]
  | insert a s ha ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
      · rw [Finset.sum_image]
        · have hT : ∀ T ∈ powersetCard m s, ∏ v ∈ insert a T, z v = z a * ∏ v ∈ T, z v :=
            fun T hT => Finset.prod_insert fun h =>
              ha ((Finset.mem_powersetCard.1 hT).1 h)
          rw [Finset.sum_congr rfl hT, ← Finset.mul_sum, Finset.sum_insert ha]
          have e1 := ih (m + 1)
          have e2 := ih m
          have hp : 0 ≤ ∑ v ∈ s, z v := Finset.sum_nonneg fun v _ => hz v
          have key := pow_add_ge (∑ v ∈ s, z v) (z a) hp (hz a) m
          have hf : ((m + 1).factorial : ℝ) = (m + 1) * m.factorial := by
            push_cast [Nat.factorial_succ]; ring
          have hm : (0 : ℝ) < m.factorial := by positivity
          rw [add_comm (z a)]
          calc ∑ T ∈ powersetCard (m + 1) s, ∏ v ∈ T, z v +
                z a * ∑ T ∈ powersetCard m s, ∏ v ∈ T, z v
              ≤ (∑ v ∈ s, z v) ^ (m + 1) / ((m + 1).factorial : ℝ) +
                z a * ((∑ v ∈ s, z v) ^ m / m.factorial) :=
                add_le_add e1 (mul_le_mul_of_nonneg_left e2 (hz a))
            _ = ((∑ v ∈ s, z v) ^ (m + 1) + (m + 1) * z a * (∑ v ∈ s, z v) ^ m) /
                ((m + 1).factorial : ℝ) := by
                rw [hf]; field_simp
            _ ≤ (∑ v ∈ s, z v + z a) ^ (m + 1) / ((m + 1).factorial : ℝ) :=
                div_le_div_of_nonneg_right key (by positivity)
        · intro T hT T' hT' h
          have h1 : a ∉ T := fun h' => ha ((Finset.mem_powersetCard.1 hT).1 h')
          have h2 : a ∉ T' := fun h' => ha ((Finset.mem_powersetCard.1 hT').1 h')
          have := congrArg (fun X => Finset.erase X a) h
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
      · rw [Finset.disjoint_left]
        intro T hT hT'
        obtain ⟨T0, -, rfl⟩ := Finset.mem_image.1 hT'
        exact ha ((Finset.mem_powersetCard.1 hT).1 (Finset.mem_insert_self a T0))

/-- The number of `k`-sets meeting a given `k`-set in `i` points is at most
`C(k,i) C(n-k,k-i)`. -/
theorem card_meet_le {n k i : ℕ} (S : Finset (Fin n)) (hS : S.card = k) :
    ((powersetCard k (univ : Finset (Fin n))).filter fun S' => (S ∩ S').card = i).card ≤
      k.choose i * (n - k).choose (k - i) := by
  classical
  have hmaps : Set.MapsTo (fun S' : Finset (Fin n) => (S ∩ S', S' \ S))
      ↑((powersetCard k (univ : Finset (Fin n))).filter fun S' => (S ∩ S').card = i)
      ↑(powersetCard i S ×ˢ powersetCard (k - i) (univ \ S)) := by
    intro S' hS'
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq] at hS'
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨⟨Finset.inter_subset_left, hS'.2⟩, ⟨Finset.sdiff_subset_sdiff
      (Finset.subset_univ _) le_rfl, ?_⟩⟩
    have := Finset.card_sdiff_add_card_inter S' S
    rw [Finset.inter_comm] at this; omega
  have hinj : Set.InjOn (fun S' : Finset (Fin n) => (S ∩ S', S' \ S))
      ↑((powersetCard k (univ : Finset (Fin n))).filter fun S' => (S ∩ S').card = i) := by
    intro A _ B _ h
    simp only [Prod.mk.injEq] at h
    rw [← Finset.sdiff_union_inter A S, ← Finset.sdiff_union_inter B S, Finset.inter_comm A,
      Finset.inter_comm B, h.1, h.2]
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  rwa [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hS,
    card_univ_sdiff, hS] at this

end counting

/-! ## Bounds for pairs `S, S'` that share many points (the book's Lemma 49 and `B_i ≤ 1`) -/

section manyCommon

variable {n : ℕ} {p : ℝ}

/-- The four requirements of a point outside the configuration. -/
def Eout (S C P : Finset (Fin n)) (v : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ r : Fin 4, ∃ i ∈ H S C P v r, x i = true

variable {S C P S' : Finset (Fin n)}

lemma req_out {v : Fin n} (hv : v ∉ S ∪ C ∪ P) (x) : Req S C P v x ↔ Eout S C P v x := by
  simp only [Finset.mem_union, not_or] at hv
  simp [Req, Eout, Zs, Mk, hv.1.1, hv.1.2, hv.2]

lemma good_out (hSC : Disjoint S C) {x} (hg : Good S C P x) {v : Fin n} (hv : v ∉ S ∪ C ∪ P) :
    Eout S C P v x :=
  (req_out hv x).1 ((good_iff hSC x).1 hg v)

lemma pr_Eout (hSC : Disjoint S C) (hSP : Disjoint S P) (hCP : Disjoint C P) {v : Fin n}
    (hv : v ∉ S ∪ C ∪ P) : pr p (Eout S C P v) = e0 (1 - p) S.card C.card P.card := by
  have h := pr_Req (p := p) hSC hSP hCP v
  simp only [Finset.mem_union, not_or] at hv
  rw [show Req S C P v = Eout S C P v from funext fun x => propext (req_out (by
    simp only [Finset.mem_union, not_or]; exact hv) x)] at h
  rw [h]; simp only [piece, hv.1.1, hv.1.2, hv.2, ite_false, reqVal, e0]; ring

lemma dep_Eout (v : Fin n) (hv : v ∉ S ∪ C ∪ P) :
    Modal.Random.DependsOn (Eout S C P v) ↑(Ks S C P v) := by
  have := dep_Req (S := S) (C := C) (P := P) v
  intro x y hxy
  rw [← req_out hv, ← req_out hv]; exact this x y hxy

lemma dep_allF (K : Finset (Fin n × Fin n)) :
    Modal.Random.DependsOn (fun x : Fin n × Fin n → Bool => ∀ i ∈ K, x i = false) ↑K :=
  dep_allFalse K

/-- `|S×S ∪ S'×S'| + |S∩S'|² = |S|² + |S'|²`. -/
lemma card_sq_union (S S' : Finset (Fin n)) :
    (S ×ˢ S ∪ S' ×ˢ S').card + (S ∩ S').card ^ 2 = S.card ^ 2 + S'.card ^ 2 := by
  have := Finset.card_union_add_card_inter (S ×ˢ S) (S' ×ˢ S')
  rw [Finset.product_inter_product, Finset.card_product, Finset.card_product,
    Finset.card_product] at this
  rw [sq, sq, sq]; exact this

variable (hp : 0 ≤ p) (hp1 : p ≤ 1)
include hp hp1

/-- `E[N_S N_{S'}] ≤ Pr(S, S' independent) = q^{|S×S ∪ S'×S'|}` (the book's `B_i ≤ 1`). -/
theorem ex_pair_ind (c j : ℕ) (S S' : Finset (Fin n)) :
    ex p (fun x => NS c j S x * NS c j S' x) ≤ (1 - p) ^ (S ×ˢ S ∪ S' ×ˢ S').card := by
  calc ex p (fun x => NS c j S x * NS c j S' x)
      ≤ ex p (ind (fun x => Ind S x ∧ Ind S' x)) := ex_mono hp hp1 fun x => by
        rw [← ind_mul_ind]
        exact mul_le_mul (NS_le c j S x) (NS_le c j S' x) (NS_nonneg _ _ _ _) (ind_nonneg _ _)
    _ = pr p (fun x => ∀ i ∈ S ×ˢ S ∪ S' ×ˢ S', x i = false) := by
        rw [ex_ind]; exact pr_congr fun x => by simp [Ind, or_imp, forall_and]
    _ = _ := pr_allFalse _

omit hp hp1 in
lemma ex_NS (c j : ℕ) {k : ℕ} (S : Finset (Fin n)) (hS : S.card = k) :
    ex p (NS c j S) = ((n - k).choose c * (n - k - c).choose j : ℝ) * piG (1 - p) n k c j := by
  unfold NS
  simp_rw [ex_sum, ex_ind]
  rw [Finset.sum_congr rfl fun C hC => Finset.sum_congr rfl fun P hP =>
    pr_good' hS (mem_range_C hC).2 (mem_range_P hP).2.2 (mem_range_C hC).1
      (mem_range_P hP).1 (mem_range_P hP).2.1]
  rw [Finset.sum_congr rfl fun C hC => by
    rw [Finset.sum_const, Finset.card_powersetCard, card_univ_sdiff2 (mem_range_C hC).1,
      hS, (mem_range_C hC).2]]
  rw [Finset.sum_const, Finset.card_powersetCard, card_univ_sdiff, hS]
  simp only [nsmul_eq_mul]; ring

/-- The diagonal: `E[N_S²] ≤ E[N_S]`. -/
theorem ex_pair_diag (c j : ℕ) (S : Finset (Fin n)) :
    ex p (fun x => NS c j S x * NS c j S x) ≤ ex p (NS c j S) := ex_mono hp hp1 fun x => by
  have h0 := NS_nonneg c j S x
  have h1 := (NS_le c j S x).trans (ind_le_one _ _)
  nlinarith

/-- One good triple and an independent `S'`. -/
theorem pr_good_ind_le (hSC : Disjoint S C) (hSP : Disjoint S P) (hCP : Disjoint C P) :
    pr p (fun x => Good S C P x ∧ Ind S' x) ≤
      (1 - p) ^ (S ×ˢ S ∪ S' ×ˢ S' ∪ C ×ˢ (S ∪ P)).card *
        e0 (1 - p) S.card C.card P.card ^ (univ \ (S ∪ C ∪ P ∪ S')).card := by
  classical
  set V1 := univ \ (S ∪ C ∪ P ∪ S')
  have hV1 : ∀ v ∈ V1, v ∉ S ∪ C ∪ P := fun v hv h => by
    simp only [V1, Finset.mem_sdiff, Finset.mem_union] at hv h; tauto
  have hmono : pr p (fun x => Good S C P x ∧ Ind S' x) ≤
      pr p (fun x => (∀ i ∈ S ×ˢ S ∪ S' ×ˢ S' ∪ C ×ˢ (S ∪ P), x i = false) ∧
        ∀ v ∈ V1, Eout S C P v x) := by
    refine pr_mono hp hp1 fun x ⟨hg, hI⟩ => ⟨fun i hi => ?_, fun v hv => good_out hSC hg (hV1 v hv)⟩
    simp only [Finset.mem_union, Finset.mem_product] at hi
    rcases hi with (⟨h1, h2⟩ | h) | ⟨h1, h2⟩
    · exact hg.1 _ h1 _ h2
    · exact hI i (Finset.mem_product.2 h)
    · exact hg.2.1 _ h1 _ (Finset.mem_union.2 h2)
  refine hmono.trans (le_of_eq ?_)
  have hdep := DependsOn.forall_finset V1 (Eout S C P) (fun v => ↑(Ks S C P v))
    fun v hv => dep_Eout v (hV1 v hv)
  rw [pr_and (dep_allF _) hdep, pr_allFalse, pr_forall_finset V1 (Eout S C P)
    (fun v => ↑(Ks S C P v)) (fun v hv => dep_Eout v (hV1 v hv))
    (fun v _ v' _ h => Finset.disjoint_coe.2 (Ks_disjoint h))]
  · rw [Finset.prod_congr rfl fun v hv => pr_Eout hSC hSP hCP (hV1 v hv), Finset.prod_const]
  · refine Set.disjoint_iUnion₂_right.2 fun v hv => Finset.disjoint_coe.2 ?_
    rw [Finset.disjoint_left]
    intro i hi hi'
    have hv' := hV1 v hv
    simp only [V1, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      not_or] at hv
    rcases mem_Ks hi' with ⟨a1, -⟩ | ⟨a1, a2, -⟩ <;>
      simp only [Finset.mem_union, Finset.mem_product] at hi
    · rw [a1] at hi; tauto
    · rw [a1] at hi
      rcases hi with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
      · exact hv.1.1.1 h2
      · exact hv.2 h2
      · rcases h2 with h2 | h2
        · exact hv.1.1.1 h2
        · exact hv.1.2 h2

end manyCommon

/-! ### The sum over `(C, P)` for a pair with many common points -/

section R1

variable {n : ℕ} {p : ℝ}

lemma e0_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k c j : ℕ) : 0 ≤ e0 q k c j := by
  unfold e0
  have := pow_le_one₀ hq0 hq1 (n := k)
  have := pow_le_one₀ hq0 hq1 (n := c)
  have := pow_le_one₀ hq0 hq1 (n := j)
  apply mul_nonneg (mul_nonneg _ (sq_nonneg _)) <;> linarith

lemma e0_le_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k c j : ℕ) : e0 q k c j ≤ 1 := by
  unfold e0
  have a := pow_nonneg hq0 k
  have b := pow_nonneg hq0 c
  have d := pow_nonneg hq0 j
  have a1 := pow_le_one₀ hq0 hq1 (n := k)
  have b1 := pow_le_one₀ hq0 hq1 (n := c)
  have d1 := pow_le_one₀ hq0 hq1 (n := j)
  have h1 : (1 - q ^ c) ^ 2 ≤ 1 := by nlinarith
  have h2 : 0 ≤ (1 - q ^ c) ^ 2 := sq_nonneg _
  calc (1 - q ^ k) * (1 - q ^ c) ^ 2 * (1 - q ^ j) ≤ 1 * 1 * 1 := by
        apply mul_le_mul (mul_le_mul _ h1 h2 _) _ _ _ <;> linarith
    _ = 1 := by ring

/-- `q^a ≤ q^b (q⁻¹)^d` when `a + d ≥ b`. -/
lemma qpow_le {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {a b d : ℕ} (h : b ≤ a + d) :
    q ^ a ≤ q ^ b * q⁻¹ ^ d := by
  have : q ^ (a + d) ≤ q ^ b := pow_le_pow_of_le_one hq0.le hq1 h
  rw [pow_add] at this
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hq0 d)]; exact this

/-- `|S×S ∪ S'×S' ∪ C×(S∪P)| + k|C∩S'| ≥ |S×S ∪ S'×S'| + c(k+j)`. -/
lemma card_A1 {S C P S' : Finset (Fin n)} (hSC : Disjoint S C) (hSP : Disjoint S P) {k : ℕ}
    (hS' : S'.card = k) :
    (S ×ˢ S ∪ S' ×ˢ S').card + C.card * (S.card + P.card) ≤
      (S ×ˢ S ∪ S' ×ˢ S' ∪ C ×ˢ (S ∪ P)).card + k * (C ∩ S').card := by
  have h1 := Finset.card_union_add_card_inter (S ×ˢ S ∪ S' ×ˢ S') (C ×ˢ (S ∪ P))
  have h2 : ((S ×ˢ S ∪ S' ×ˢ S') ∩ C ×ˢ (S ∪ P)).card ≤ (C ∩ S').card * k := by
    have hsub : (S ×ˢ S ∪ S' ×ˢ S') ∩ C ×ˢ (S ∪ P) ⊆ (C ∩ S') ×ˢ (S' ∩ (S ∪ P)) := by
      intro i hi
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_product] at hi ⊢
      rcases hi with ⟨⟨h1, -⟩ | ⟨h1, h2⟩, h3, h4⟩
      · exact absurd h3 (Finset.disjoint_left.1 hSC h1)
      · exact ⟨⟨h3, h1⟩, h2, h4⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ = (C ∩ S').card * (S' ∩ (S ∪ P)).card := Finset.card_product _ _
      _ ≤ (C ∩ S').card * k := Nat.mul_le_mul_left _ (hS' ▸ Finset.card_le_card
          Finset.inter_subset_left)
  rw [Finset.card_product, Finset.card_union_of_disjoint hSP] at h1
  nlinarith [h1, h2]

variable (hp : 0 ≤ p) (hp1 : p < 1)
include hp hp1

/-- **The book's Lemma 49**, in the form used here: for `k`-sets `S, S'` meeting in `i` points,
`E[N_S N_{S'}] ≤ q^{|S×S ∪ S'×S'|} q^{c(k+j)} e₀^{n-t-(k-i)} C(n-k-c,j)
((n-k)+(k-i)q^{-k})^c/c!`. -/
theorem ex_pair_R1 {k c j : ℕ} {S S' : Finset (Fin n)} (hS : S.card = k) (hS' : S'.card = k) :
    ex p (fun x => NS c j S x * NS c j S' x) ≤
      (1 - p) ^ (S ×ˢ S ∪ S' ×ˢ S').card * (1 - p) ^ (c * (k + j)) *
        e0 (1 - p) k c j ^ (n - (k + c + j) - (k - (S ∩ S').card)) *
        (n - k - c).choose j *
          (((n - k : ℕ) : ℝ) + (k - (S ∩ S').card : ℕ) * (1 - p)⁻¹ ^ k) ^ c / c.factorial := by
  set q := 1 - p with hqdef
  have hq0 : 0 < q := by linarith
  have hq1 : q ≤ 1 := by linarith
  set i := (S ∩ S').card
  set K0 := q ^ (S ×ˢ S ∪ S' ×ˢ S').card * q ^ (c * (k + j)) *
    e0 q k c j ^ (n - (k + c + j) - (k - i))
  have hK0 : 0 ≤ K0 := by
    have := e0_nonneg hq0.le hq1 k c j; positivity
  -- step 1: drop `N_{S'}` to `1_{S' independent}`
  have step1 : ex p (fun x => NS c j S x * NS c j S' x) ≤
      ∑ C ∈ powersetCard c (univ \ S), ∑ P ∈ powersetCard j (univ \ (S ∪ C)),
        pr p (fun x => Good S C P x ∧ Ind S' x) := by
    calc ex p (fun x => NS c j S x * NS c j S' x)
        ≤ ex p (fun x => NS c j S x * ind (Ind S') x) := ex_mono hp hp1.le fun x =>
          mul_le_mul_of_nonneg_left (NS_le c j S' x) (NS_nonneg _ _ _ _)
      _ = _ := by
          unfold NS; simp_rw [Finset.sum_mul, ind_mul_ind]; rw [ex_sum]; simp_rw [ex_sum, ex_ind]
  -- step 2: one triple
  have step2 : ∀ C ∈ powersetCard c (univ \ S), ∀ P ∈ powersetCard j (univ \ (S ∪ C)),
      pr p (fun x => Good S C P x ∧ Ind S' x) ≤ K0 * (q⁻¹ ^ k) ^ (C ∩ S').card := by
    intro C hC P hP
    obtain ⟨hSC, hCc⟩ := mem_range_C hC
    obtain ⟨hSP, hCP, hPc⟩ := mem_range_P hP
    refine (pr_good_ind_le hp hp1.le hSC hSP hCP).trans ?_
    rw [hS, hCc, hPc]
    have hA := card_A1 hSC hSP hS' (C := C) (P := P)
    rw [hS, hCc, hPc] at hA
    have e1 : q ^ (S ×ˢ S ∪ S' ×ˢ S' ∪ C ×ˢ (S ∪ P)).card ≤
        q ^ (S ×ˢ S ∪ S' ×ˢ S').card * q ^ (c * (k + j)) * (q⁻¹ ^ k) ^ (C ∩ S').card := by
      rw [← pow_add, ← pow_mul]; exact qpow_le hq0 hq1 (by linarith)
    have hV : n - (k + c + j) - (k - i) ≤ (univ \ (S ∪ C ∪ P ∪ S')).card := by
      rw [card_univ_sdiff]
      have h1 : (S ∪ C ∪ P ∪ S').card ≤ (S ∪ C ∪ P).card + (S' \ S).card := by
        calc (S ∪ C ∪ P ∪ S').card = (S ∪ C ∪ P ∪ (S' \ S)).card := by
              congr 1; ext v; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
          _ ≤ _ := Finset.card_union_le _ _
      have h2 : (S ∪ C ∪ P).card ≤ k + c + j := by
        calc _ ≤ (S ∪ C).card + P.card := Finset.card_union_le _ _
          _ ≤ S.card + C.card + P.card := by
              have := Finset.card_union_le S C; omega
          _ = _ := by rw [hS, hCc, hPc]
      have h3 : (S' \ S).card = k - i := by
        have := Finset.card_sdiff_add_card_inter S' S
        rw [Finset.inter_comm] at this; omega
      omega
    have e2 : e0 q k c j ^ (univ \ (S ∪ C ∪ P ∪ S')).card ≤
        e0 q k c j ^ (n - (k + c + j) - (k - i)) :=
      pow_le_pow_of_le_one (e0_nonneg hq0.le hq1 k c j) (e0_le_one hq0.le hq1 k c j) hV
    have he := e0_nonneg hq0.le hq1 k c j
    calc q ^ (S ×ˢ S ∪ S' ×ˢ S' ∪ C ×ˢ (S ∪ P)).card * e0 q k c j ^
          (univ \ (S ∪ C ∪ P ∪ S')).card
        ≤ (q ^ (S ×ˢ S ∪ S' ×ˢ S').card * q ^ (c * (k + j)) * (q⁻¹ ^ k) ^ (C ∩ S').card) *
            e0 q k c j ^ (n - (k + c + j) - (k - i)) :=
          mul_le_mul e1 e2 (by positivity) (by positivity)
      _ = K0 * (q⁻¹ ^ k) ^ (C ∩ S').card := by ring
  -- step 3: the sum over `C` by the elementary symmetric bound
  set z : Fin n → ℝ := fun v => if v ∈ S' then q⁻¹ ^ k else 1
  have hz : ∀ v, 0 ≤ z v := fun v => by simp only [z]; split_ifs <;> positivity
  have hprod : ∀ C : Finset (Fin n), ∏ v ∈ C, z v = (q⁻¹ ^ k) ^ (C ∩ S').card := by
    intro C
    simp only [z]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, mul_one,
      Finset.filter_mem_eq_inter]
  have hsumz : ∑ v ∈ univ \ S, z v ≤ ((n - k : ℕ) : ℝ) + (k - i : ℕ) * q⁻¹ ^ k := by
    simp only [z]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one,
      Finset.filter_mem_eq_inter]
    have h1 : ((univ \ S) ∩ S').card = k - i := by
      have := Finset.card_sdiff_add_card_inter S' S
      have e : (univ \ S) ∩ S' = S' \ S := by ext v; simp [and_comm]
      rw [e]; rw [Finset.inter_comm] at this; omega
    have h2 : ((univ \ S).filter (· ∉ S')).card ≤ n - k := by
      calc _ ≤ (univ \ S).card := Finset.card_filter_le _ _
        _ = n - k := by rw [card_univ_sdiff, hS]
    rw [h1]
    have : (((univ \ S).filter (· ∉ S')).card : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  have step3 : ∑ C ∈ powersetCard c (univ \ S), (q⁻¹ ^ k) ^ (C ∩ S').card ≤
      (((n - k : ℕ) : ℝ) + (k - i : ℕ) * q⁻¹ ^ k) ^ c / c.factorial := by
    simp_rw [← hprod]
    refine (esymm_le z hz _ c).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun v _ => hz v) hsumz c
  calc ex p (fun x => NS c j S x * NS c j S' x)
      ≤ ∑ C ∈ powersetCard c (univ \ S), ∑ P ∈ powersetCard j (univ \ (S ∪ C)),
          K0 * (q⁻¹ ^ k) ^ (C ∩ S').card :=
        step1.trans (Finset.sum_le_sum fun C hC => Finset.sum_le_sum fun P hP => step2 C hC P hP)
    _ = ∑ C ∈ powersetCard c (univ \ S), ((n - k - c).choose j : ℝ) *
          (K0 * (q⁻¹ ^ k) ^ (C ∩ S').card) := by
        refine Finset.sum_congr rfl fun C hC => ?_
        rw [Finset.sum_const, Finset.card_powersetCard, card_univ_sdiff2 (mem_range_C hC).1, hS,
          (mem_range_C hC).2, nsmul_eq_mul]
    _ = ((n - k - c).choose j : ℝ) * K0 * ∑ C ∈ powersetCard c (univ \ S),
          (q⁻¹ ^ k) ^ (C ∩ S').card := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun C _ => by ring
    _ ≤ ((n - k - c).choose j : ℝ) * K0 *
          ((((n - k : ℕ) : ℝ) + (k - i : ℕ) * q⁻¹ ^ k) ^ c / c.factorial) :=
        mul_le_mul_of_nonneg_left step3 (by positivity)
    _ = _ := by simp only [K0]; ring

end R1

/-! ## Pairs with few common points (the book's Lemma 48) -/

section fewCommon

variable {n : ℕ} {p : ℝ}

/-- The overlap of two triples: the nine intersections. -/
def ov (S C P S' C' P' : Finset (Fin n)) : ℕ :=
  (S ∩ S').card + (C ∩ S').card + (P ∩ S').card + (S ∩ C').card + (C ∩ C').card +
    (P ∩ C').card + (S ∩ P').card + (C ∩ P').card + (P ∩ P').card

/-- The arrows that the outside requirements of `v` look at, for both triples. -/
def KK (S C P S' C' P' : Finset (Fin n)) (v : Fin n) : Finset (Fin n × Fin n) :=
  {v} ×ˢ (S ∪ C ∪ P ∪ (S' ∪ C' ∪ P')) ∪ (C ∪ C') ×ˢ {v}

lemma H_sub_KK (S C P S' C' P' : Finset (Fin n)) (v : Fin n) (r : Fin 4) :
    H S C P v r ⊆ KK S C P S' C' P' v ∧ H S' C' P' v r ⊆ KK S C P S' C' P' v := by
  constructor <;> intro i hi <;> fin_cases r <;>
    simp only [H, KK, Finset.mem_union, Finset.mem_product, Finset.mem_singleton] at hi ⊢ <;>
    tauto

lemma dep_Eout_pair (S C P S' C' P' : Finset (Fin n)) (v : Fin n) :
    Modal.Random.DependsOn (fun x => Eout S C P v x ∧ Eout S' C' P' v x)
      ↑(KK S C P S' C' P' v) := by
  have h1 : ∀ (X Y Z : Finset (Fin n)), (∀ r, H X Y Z v r ⊆ KK S C P S' C' P' v) →
      Modal.Random.DependsOn (Eout X Y Z v) ↑(KK S C P S' C' P' v) := by
    intro X Y Z h
    have := DependsOn.forall_finset (univ : Finset (Fin 4))
      (fun r x => ∃ i ∈ H X Y Z v r, x i = true) (fun r => ↑(H X Y Z v r))
      fun r _ => dep_someTrue _
    refine fun x y hxy => ?_
    have := (this.mono (by
      intro i hi
      simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_univ, exists_true_left] at hi
      obtain ⟨r, hr⟩ := hi
      exact Finset.mem_coe.2 (h r hr))) x y hxy
    simpa [Eout] using this
  exact (h1 S C P fun r => (H_sub_KK S C P S' C' P' v r).1).and
    (h1 S' C' P' fun r => (H_sub_KK S C P S' C' P' v r).2) |>.mono (by simp)

lemma KK_disjoint {S C P S' C' P' : Finset (Fin n)} {v w : Fin n}
    (hv : v ∉ S ∪ C ∪ P ∪ (S' ∪ C' ∪ P')) (hw : w ∉ S ∪ C ∪ P ∪ (S' ∪ C' ∪ P'))
    (h : v ≠ w) : Disjoint (KK S C P S' C' P' v) (KK S C P S' C' P' w) := by
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  simp only [KK, Finset.mem_union, Finset.mem_product, Finset.mem_singleton] at h1 h2 hv hw
  rcases h1 with ⟨rfl, h1⟩ | ⟨h1, rfl⟩ <;> rcases h2 with ⟨rfl, h2⟩ | ⟨h2, rfl⟩
  · exact h rfl
  · tauto
  · tauto
  · exact h rfl

/-- The book's Step 1 for one outside point: `Pr(E_v ∧ E'_v) ≤ e₀² + ∑_{r,s} q^{|K_r ∪ K'_s|}`. -/
theorem pr_Eout_pair_le (hp : 0 ≤ p) (hp1 : p ≤ 1) {S C P S' C' P' : Finset (Fin n)}
    {k c j : ℕ} (hS : S.card = k) (hC : C.card = c) (hP : P.card = j) (hS' : S'.card = k)
    (hC' : C'.card = c) (hP' : P'.card = j) (hSC : Disjoint S C) (hSP : Disjoint S P)
    (hCP : Disjoint C P) (hSC' : Disjoint S' C') (hSP' : Disjoint S' P') (hCP' : Disjoint C' P')
    {v : Fin n} (hv : v ∉ S ∪ C ∪ P) (hv' : v ∉ S' ∪ C' ∪ P') :
    pr p (fun x => Eout S C P v x ∧ Eout S' C' P' v x) ≤
      e0 (1 - p) k c j ^ 2 +
        ∑ rs : Fin 4 × Fin 4, (1 - p) ^ (H S C P v rs.1 ∪ H S' C' P' v rs.2).card := by
  have e1 := pr_Eout (p := p) hSC hSP hCP hv
  have e2 := pr_Eout (p := p) hSC' hSP' hCP' hv'
  rw [hS, hC, hP] at e1
  rw [hS', hC', hP'] at e2
  have h3 := pr_and_add_or (p := p) (Eout S C P v) (Eout S' C' P' v)
  have h4 := pr_add_not (p := p) (fun x => Eout S C P v x ∨ Eout S' C' P' v x)
  have h5 : pr p (fun x => ¬ (Eout S C P v x ∨ Eout S' C' P' v x)) ≤
      ∑ rs : Fin 4 × Fin 4, (1 - p) ^ (H S C P v rs.1 ∪ H S' C' P' v rs.2).card := by
    calc pr p (fun x => ¬ (Eout S C P v x ∨ Eout S' C' P' v x))
        ≤ pr p (fun x => ∃ rs ∈ (univ : Finset (Fin 4 × Fin 4)),
            ∀ i ∈ H S C P v rs.1 ∪ H S' C' P' v rs.2, x i = false) := by
          refine pr_mono hp hp1 fun x hx => ?_
          simp only [Eout, not_or, not_forall, not_exists, not_and] at hx
          obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := hx
          refine ⟨(r, s), Finset.mem_univ _, fun i hi => ?_⟩
          rcases Finset.mem_union.1 hi with hi | hi
          · simpa using hr i hi
          · simpa using hs i hi
      _ ≤ ∑ rs ∈ (univ : Finset (Fin 4 × Fin 4)),
            pr p (fun x => ∀ i ∈ H S C P v rs.1 ∪ H S' C' P' v rs.2, x i = false) :=
          pr_exists_le hp hp1 _ _
      _ = _ := Finset.sum_congr rfl fun rs _ => pr_allFalse _
  have h6 : 2 * e0 (1 - p) k c j - 1 ≤ e0 (1 - p) k c j ^ 2 := by
    nlinarith [sq_nonneg (e0 (1 - p) k c j - 1)]
  have h7 : pr p (fun x => Eout S C P v x ∧ Eout S' C' P' v x) =
      2 * e0 (1 - p) k c j - 1 + pr p (fun x => ¬ (Eout S C P v x ∨ Eout S' C' P' v x)) := by
    linarith
  linarith

/-- The cards of the sets `K_r`. -/
lemma card_H {S C P : Finset (Fin n)} {k c j : ℕ} (hS : S.card = k) (hC : C.card = c)
    (hP : P.card = j) (v : Fin n) (r : Fin 4) :
    min k (min c j) ≤ (H S C P v r).card := by
  fin_cases r <;> simp only [H, card_single_prod, card_prod_single] <;> omega

/-- `|K_r ∩ K'_s| ≤ ov`. -/
lemma card_H_inter_le {S C P S' C' P' : Finset (Fin n)} {v : Fin n} (hv : v ∉ S ∪ C ∪ P)
    (hv' : v ∉ S' ∪ C' ∪ P') (r s : Fin 4) :
    (H S C P v r ∩ H S' C' P' v s).card ≤ ov S C P S' C' P' := by
  simp only [Finset.mem_union, not_or] at hv hv'
  have e1 : ∀ X : Finset (Fin n), v ∉ X → X ∩ {v} = ∅ := fun X h => by
    ext w; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
      not_and]; rintro hw rfl; exact h hw
  have e2 : ∀ X : Finset (Fin n), v ∉ X → {v} ∩ X = ∅ := fun X h => by
    rw [Finset.inter_comm]; exact e1 X h
  unfold ov
  fin_cases r <;> fin_cases s <;>
    simp only [H, Finset.product_inter_product, Finset.card_product, Finset.inter_self,
      Finset.card_singleton, one_mul, mul_one, e1 _ hv.1.1, e1 _ hv.1.2, e1 _ hv.2,
      e2 _ hv'.1.2, Finset.card_empty, mul_zero, zero_mul] <;> omega

/-- The two bounds for one failure pair: `q^{|K ∪ K'|} ≤ q^{s₀}` and
`q^{|K ∪ K'|} ≤ q^{2 s₀} q^{-ov}`. -/
lemma qpow_union_le {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {K K' : Finset (Fin n × Fin n)} {s0 o : ℕ}
    (hK : s0 ≤ K.card) (hK' : s0 ≤ K'.card) (ho : (K ∩ K').card ≤ o) :
    q ^ (K ∪ K').card ≤ q ^ s0 ∧ q ^ (K ∪ K').card ≤ q ^ (2 * s0) * q⁻¹ ^ o := by
  have h := Finset.card_union_add_card_inter K K'
  constructor
  · exact pow_le_pow_of_le_one hq0.le hq1 (hK.trans (Finset.card_le_card Finset.subset_union_left))
  · exact qpow_le hq0 hq1 (by omega)

/-- The absent arrows of a triple: inside `S`, and from `C` to `S ∪ P`. -/
def Aset (S C P : Finset (Fin n)) : Finset (Fin n × Fin n) := S ×ˢ S ∪ C ×ˢ (S ∪ P)

/-- **Step 1 of the book's Lemma 48**: keep the absent arrows of both triples and the
requirements of the points outside both. -/
theorem pr_pair_le (hp : 0 ≤ p) (hp1 : p ≤ 1) {S C P S' C' P' : Finset (Fin n)}
    {k c j : ℕ} (hS : S.card = k) (hC : C.card = c) (hP : P.card = j) (hS' : S'.card = k)
    (hC' : C'.card = c) (hP' : P'.card = j) (hSC : Disjoint S C) (hSP : Disjoint S P)
    (hCP : Disjoint C P) (hSC' : Disjoint S' C') (hSP' : Disjoint S' P') (hCP' : Disjoint C' P') :
    pr p (fun x => Good S C P x ∧ Good S' C' P' x) ≤
      (1 - p) ^ (Aset S C P ∪ Aset S' C' P').card *
        ∏ v ∈ univ \ (S ∪ C ∪ P ∪ (S' ∪ C' ∪ P')),
          (e0 (1 - p) k c j ^ 2 +
            ∑ rs : Fin 4 × Fin 4, (1 - p) ^ (H S C P v rs.1 ∪ H S' C' P' v rs.2).card) := by
  classical
  set V := univ \ (S ∪ C ∪ P ∪ (S' ∪ C' ∪ P'))
  have hV : ∀ v ∈ V, v ∉ S ∪ C ∪ P ∧ v ∉ S' ∪ C' ∪ P' := fun v hv => by
    simp only [V, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union] at hv ⊢; tauto
  have hV' : ∀ v ∈ V, v ∉ S ∪ C ∪ P ∪ (S' ∪ C' ∪ P') := fun v hv => by
    simp only [V, Finset.mem_sdiff] at hv; exact hv.2
  have hmono : pr p (fun x => Good S C P x ∧ Good S' C' P' x) ≤
      pr p (fun x => (∀ i ∈ Aset S C P ∪ Aset S' C' P', x i = false) ∧
        ∀ v ∈ V, Eout S C P v x ∧ Eout S' C' P' v x) := by
    refine pr_mono hp hp1 fun x ⟨hg, hg'⟩ => ⟨fun i hi => ?_, fun v hv =>
      ⟨good_out hSC hg (hV v hv).1, good_out hSC' hg' (hV v hv).2⟩⟩
    simp only [Aset, Finset.mem_union, Finset.mem_product] at hi
    rcases hi with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hg.1 _ h1 _ h2
    · exact hg.2.1 _ h1 _ (Finset.mem_union.2 h2)
    · exact hg'.1 _ h1 _ h2
    · exact hg'.2.1 _ h1 _ (Finset.mem_union.2 h2)
  refine hmono.trans ?_
  have hdep := DependsOn.forall_finset V (fun v x => Eout S C P v x ∧ Eout S' C' P' v x)
    (fun v => ↑(KK S C P S' C' P' v)) fun v _ => dep_Eout_pair S C P S' C' P' v
  rw [pr_and (dep_allF _) hdep, pr_allFalse, pr_forall_finset V
    (fun v x => Eout S C P v x ∧ Eout S' C' P' v x) (fun v => ↑(KK S C P S' C' P' v))
    (fun v _ => dep_Eout_pair S C P S' C' P' v)
    (fun v hv w hw h => Finset.disjoint_coe.2 (KK_disjoint (hV' v hv) (hV' w hw) h))]
  · refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun v _ => pr_nonneg hp hp1 _)
      fun v hv => pr_Eout_pair_le hp hp1 hS hC hP hS' hC' hP' hSC hSP hCP hSC' hSP' hCP'
        (hV v hv).1 (hV v hv).2) (pow_nonneg (by linarith) _)
  · refine Set.disjoint_iUnion₂_right.2 fun v hv => Finset.disjoint_coe.2 ?_
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ hi hi'
    have hv' := hV' v hv
    simp only [Aset, KK, Finset.mem_union, Finset.mem_product, Finset.mem_singleton] at hi hi' hv'
    rcases hi' with ⟨rfl, -⟩ | ⟨-, rfl⟩ <;> tauto

lemma card_Aset {S C P : Finset (Fin n)} (hSC : Disjoint S C) (hSP : Disjoint S P) :
    (Aset S C P).card = S.card ^ 2 + C.card * (S.card + P.card) := by
  unfold Aset
  rw [Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product,
    Finset.card_union_of_disjoint hSP, sq]
  exact Finset.disjoint_product.2 (Or.inl hSC)

/-- **The coinciding arrows** (the book's formula for `Λ`, as an upper bound). -/
lemma card_Aset_inter (S C P S' C' P' : Finset (Fin n)) :
    (Aset S C P ∩ Aset S' C' P').card ≤
      (S ∩ S').card ^ 2 + (S ∩ C').card * ((S ∩ S').card + (S ∩ P').card) +
        (C ∩ S').card * ((S ∩ S').card + (P ∩ S').card) +
        (C ∩ C').card * ((S ∩ S').card + (P ∩ S').card + (S ∩ P').card + (P ∩ P').card) := by
  unfold Aset
  rw [Finset.union_inter_distrib_right, Finset.inter_union_distrib_left,
    Finset.inter_union_distrib_left]
  simp only [Finset.product_inter_product]
  have u1 : ∀ X Y Z : Finset (Fin n), (X ∩ (Y ∪ Z)).card ≤ (X ∩ Y).card + (X ∩ Z).card :=
    fun X Y Z => by rw [Finset.inter_union_distrib_left]; exact Finset.card_union_le _ _
  have u2 : ∀ X Y Z : Finset (Fin n), ((Y ∪ Z) ∩ X).card ≤ (Y ∩ X).card + (Z ∩ X).card :=
    fun X Y Z => by rw [Finset.union_inter_distrib_right]; exact Finset.card_union_le _ _
  have u3 : ((S ∪ P) ∩ (S' ∪ P')).card ≤
      (S ∩ S').card + (P ∩ S').card + (S ∩ P').card + (P ∩ P').card := by
    calc _ ≤ ((S ∪ P) ∩ S').card + ((S ∪ P) ∩ P').card := u1 _ _ _
      _ ≤ _ := by have := u2 S' S P; have := u2 P' S P; omega
  calc _ ≤ ((S ∩ S') ×ˢ (S ∩ S')).card + ((S ∩ C') ×ˢ (S ∩ (S' ∪ P'))).card +
        (((C ∩ S') ×ˢ ((S ∪ P) ∩ S')).card + ((C ∩ C') ×ˢ ((S ∪ P) ∩ (S' ∪ P'))).card) :=
        (Finset.card_union_le _ _).trans (add_le_add (Finset.card_union_le _ _)
          (Finset.card_union_le _ _))
    _ ≤ _ := by
        simp only [Finset.card_product]
        have h1 := u1 S S' P'
        have h2 := u2 S' S P
        rw [sq]
        have := Nat.mul_le_mul_left (S ∩ C').card h1
        have := Nat.mul_le_mul_left (C ∩ S').card h2
        have := Nat.mul_le_mul_left (C ∩ C').card u3
        omega

/-- The linear bound for `Λ` (Step 4 of the book's Lemma 48). -/
lemma lam_le (i x1 x2 x3 x4 x5 x8 l1 M : ℕ) (hi : i ≤ l1) (h15 : x1 + x5 ≤ M)
    (h35 : x3 + x5 ≤ M) :
    i ^ 2 + x3 * (i + x4) + x1 * (i + x2) + x5 * (i + x2 + x4 + x8) ≤
      l1 * i + l1 * (x1 + x3 + x5) + M * (x2 + x4 + x8) := by
  have a1 : i * i ≤ l1 * i := Nat.mul_le_mul_right _ hi
  have a2 : i * (x1 + x3 + x5) ≤ l1 * (x1 + x3 + x5) := Nat.mul_le_mul_right _ hi
  have a3 : (x1 + x5) * x2 ≤ M * x2 := Nat.mul_le_mul_right _ h15
  have a4 : (x3 + x5) * x4 ≤ M * x4 := Nat.mul_le_mul_right _ h35
  have a5 : x5 * x8 ≤ M * x8 := Nat.mul_le_mul_right _ (by omega)
  rw [sq]; nlinarith

/-- The weights of the second triple's points by the region of the first triple they lie in. -/
noncomputable def Pi3 (S C P S' C' P' : Finset (Fin n)) (a b d y : ℝ) : ℝ :=
  (∏ v ∈ S', piece S C P a b d 1 v) * (∏ v ∈ C', piece S C P b b y 1 v) *
    ∏ v ∈ P', piece S C P d y d 1 v

lemma Pi3_eq {S C P : Finset (Fin n)} (hSC : Disjoint S C) (hSP : Disjoint S P)
    (hCP : Disjoint C P) (S' C' P' : Finset (Fin n)) (a b d y : ℝ) :
    Pi3 S C P S' C' P' a b d y =
      a ^ (S ∩ S').card * b ^ ((C ∩ S').card + (S ∩ C').card + (C ∩ C').card) *
        d ^ ((P ∩ S').card + (S ∩ P').card + (P ∩ P').card) *
        y ^ ((C ∩ P').card + (P ∩ C').card) := by
  unfold Pi3
  rw [prod_piece _ _ _ _ hSC hSP hCP, prod_piece _ _ _ _ hSC hSP hCP,
    prod_piece _ _ _ _ hSC hSP hCP]
  simp only [one_pow, mul_one, Finset.inter_comm S' S, Finset.inter_comm S' C,
    Finset.inter_comm S' P, Finset.inter_comm C' S, Finset.inter_comm C' C,
    Finset.inter_comm C' P, Finset.inter_comm P' S, Finset.inter_comm P' C,
    Finset.inter_comm P' P]
  ring

lemma prod_D_le {V : Finset (Fin n)} {e Ds : ℝ} {D : Fin n → ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hDs : 0 ≤ Ds) (hD0 : ∀ v ∈ V, 0 ≤ D v) (hD : ∀ v ∈ V, D v ≤ Ds) {m : ℕ} (hm : m ≤ V.card)
    (hVn : V.card ≤ n) :
    ∏ v ∈ V, (e ^ 2 + D v) ≤ e ^ (2 * m) * (1 + Ds / e ^ 2) ^ n := by
  have he2 : 0 < e ^ 2 := by positivity
  have h1 : ∏ v ∈ V, (e ^ 2 + D v) ≤ ∏ v ∈ V, (e ^ 2 + Ds) :=
    Finset.prod_le_prod₀ (fun v hv => by linarith [hD0 v hv]) fun v hv => by linarith [hD v hv]
  rw [Finset.prod_const] at h1
  have h2 : e ^ 2 + Ds = e ^ 2 * (1 + Ds / e ^ 2) := by field_simp
  rw [h2, mul_pow] at h1
  have h3 : (e ^ 2) ^ V.card ≤ e ^ (2 * m) := by
    rw [pow_mul]; exact pow_le_pow_of_le_one he2.le (by nlinarith) hm
  have h4 : (1 + Ds / e ^ 2) ^ V.card ≤ (1 + Ds / e ^ 2) ^ n :=
    pow_le_pow_right₀ (by have : 0 ≤ Ds / e ^ 2 := by positivity
                          linarith) hVn
  calc _ ≤ _ := h1
    _ ≤ e ^ (2 * m) * (1 + Ds / e ^ 2) ^ n :=
      mul_le_mul h3 h4 (by positivity) (by positivity)

/-- **The book's Lemma 48, Steps 1 and 4, for one pair**: for two triples whose first sets
meet in at most `ℓ₁` points, the probability that both are good is at most
`q^{2(k²+c(k+j))} e₀^{2(n-2t)}` times a sum of three terms, each a product of weights over the
points of the second triple (by the region of the first triple they lie in). The three terms are
the cases `a_C ≤ ℓ₂, ov ≤ ℓ₃`; `a_C ≤ ℓ₂, ov > ℓ₃`; `a_C > ℓ₂`. -/
theorem pr_pair_linear (hp : 0 < p) (hp1 : p < 1) {S C P S' C' P' : Finset (Fin n)}
    {k c j l1 l2 l3 : ℕ} {θ θ' : ℝ} (hθ : 1 ≤ θ) (hθ' : 1 ≤ θ')
    (he : 0 < e0 (1 - p) k c j)
    (hS : S.card = k) (hC : C.card = c) (hP : P.card = j) (hS' : S'.card = k)
    (hC' : C'.card = c) (hP' : P'.card = j) (hSC : Disjoint S C) (hSP : Disjoint S P)
    (hCP : Disjoint C P) (hSC' : Disjoint S' C') (hSP' : Disjoint S' P') (hCP' : Disjoint C' P')
    (hi : (S ∩ S').card ≤ l1) :
    pr p (fun x => Good S C P x ∧ Good S' C' P' x) ≤
      (1 - p) ^ (2 * (k ^ 2 + c * (k + j))) * e0 (1 - p) k c j ^ (2 * (n - 2 * (k + c + j))) *
        ((1 + 16 * (1 - p) ^ (2 * min k (min c j)) * (1 - p)⁻¹ ^ l3 / e0 (1 - p) k c j ^ 2) ^ n *
            Pi3 S C P S' C' P' ((1 - p)⁻¹ ^ l1) ((1 - p)⁻¹ ^ l1) ((1 - p)⁻¹ ^ l2) 1 +
          (θ' ^ l3)⁻¹ * (1 + 16 * (1 - p) ^ min k (min c j) / e0 (1 - p) k c j ^ 2) ^ n *
            Pi3 S C P S' C' P' ((1 - p)⁻¹ ^ l1 * θ') ((1 - p)⁻¹ ^ l1 * θ')
              ((1 - p)⁻¹ ^ l2 * θ') θ' +
          (θ ^ l2)⁻¹ * (1 + 16 * (1 - p) ^ min k (min c j) / e0 (1 - p) k c j ^ 2) ^ n *
            Pi3 S C P S' C' P' ((1 - p)⁻¹ ^ l1) ((1 - p)⁻¹ ^ l1 * θ) ((1 - p)⁻¹ ^ c) 1) := by
  classical
  set q := 1 - p with hqdef
  have hq0 : 0 < q := by linarith
  have hq1 : q ≤ 1 := by linarith
  set Z := q⁻¹ with hZdef
  have hZ1 : 1 ≤ Z := by rw [hZdef]; exact one_le_inv₀ hq0 |>.2 hq1
  have hZ0 : 0 < Z := by linarith
  set e := e0 q k c j with hedef
  have he1 : e ≤ 1 := e0_le_one hq0.le hq1 k c j
  set s0 := min k (min c j)
  set V := univ \ (S ∪ C ∪ P ∪ (S' ∪ C' ∪ P'))
  have step1 := pr_pair_le hp.le hp1.le hS hC hP hS' hC' hP' hSC hSP hCP hSC' hSP' hCP'
  set Λ := (Aset S C P ∩ Aset S' C' P').card with hΛdef
  set D : Fin n → ℝ := fun v => ∑ rs : Fin 4 × Fin 4,
    q ^ (H S C P v rs.1 ∪ H S' C' P' v rs.2).card
  have hA : q ^ (Aset S C P ∪ Aset S' C' P').card ≤ q ^ (2 * (k ^ 2 + c * (k + j))) * Z ^ Λ := by
    have h := Finset.card_union_add_card_inter (Aset S C P) (Aset S' C' P')
    rw [card_Aset hSC hSP, card_Aset hSC' hSP', hS, hC, hP, hS', hC', hP'] at h
    exact qpow_le hq0 hq1 (by rw [hΛdef]; omega)
  have hVmem : ∀ v ∈ V, v ∉ S ∪ C ∪ P ∧ v ∉ S' ∪ C' ∪ P' := fun v hv => by
    simp only [V, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union] at hv ⊢; tauto
  have hD0 : ∀ v ∈ V, 0 ≤ D v := fun v _ => Finset.sum_nonneg fun _ _ => by positivity
  have hDb : ∀ v ∈ V, D v ≤ 16 * q ^ s0 := by
    intro v hv
    calc D v ≤ ∑ _rs : Fin 4 × Fin 4, q ^ s0 := Finset.sum_le_sum fun rs _ =>
          (qpow_union_le hq0 hq1 (card_H hS hC hP v rs.1) (card_H hS' hC' hP' v rs.2)
            (card_H_inter_le (hVmem v hv).1 (hVmem v hv).2 rs.1 rs.2)).1
      _ = 16 * q ^ s0 := by simp
  have hDs : ∀ v ∈ V, D v ≤ 16 * q ^ (2 * s0) * Z ^ ov S C P S' C' P' := by
    intro v hv
    calc D v ≤ ∑ _rs : Fin 4 × Fin 4, q ^ (2 * s0) * Z ^ ov S C P S' C' P' :=
          Finset.sum_le_sum fun rs _ =>
          (qpow_union_le hq0 hq1 (card_H hS hC hP v rs.1) (card_H hS' hC' hP' v rs.2)
            (card_H_inter_le (hVmem v hv).1 (hVmem v hv).2 rs.1 rs.2)).2
      _ = 16 * q ^ (2 * s0) * Z ^ ov S C P S' C' P' := by simp; ring
  have hV1 : n - 2 * (k + c + j) ≤ V.card := by
    rw [card_univ_sdiff]
    have h1 := Finset.card_union_le (S ∪ C ∪ P) (S' ∪ C' ∪ P')
    have h2 : (S ∪ C ∪ P).card ≤ k + c + j := by
      have := Finset.card_union_le (S ∪ C) P; have := Finset.card_union_le S C; omega
    have h3 : (S' ∪ C' ∪ P').card ≤ k + c + j := by
      have := Finset.card_union_le (S' ∪ C') P'; have := Finset.card_union_le S' C'; omega
    omega
  have hV2 : V.card ≤ n := by rw [card_univ_sdiff]; omega
  -- the generic bound for a given `D*`
  have gen : ∀ Dst : ℝ, 0 ≤ Dst → (∀ v ∈ V, D v ≤ Dst) →
      pr p (fun x => Good S C P x ∧ Good S' C' P' x) ≤
        q ^ (2 * (k ^ 2 + c * (k + j))) * e ^ (2 * (n - 2 * (k + c + j))) *
          (Z ^ Λ * (1 + Dst / e ^ 2) ^ n) := by
    intro Dst hDst hD
    refine step1.trans ?_
    have hP := prod_D_le he he1 hDst hD0 hD hV1 hV2
    calc q ^ (Aset S C P ∪ Aset S' C' P').card * ∏ v ∈ V, (e ^ 2 + D v)
        ≤ (q ^ (2 * (k ^ 2 + c * (k + j))) * Z ^ Λ) *
            (e ^ (2 * (n - 2 * (k + c + j))) * (1 + Dst / e ^ 2) ^ n) :=
          mul_le_mul hA hP (Finset.prod_nonneg fun v hv => by
            have := hD0 v hv; positivity) (by positivity)
      _ = _ := by ring
  -- the overlaps
  set i := (S ∩ S').card
  set x1 := (C ∩ S').card
  set x2 := (P ∩ S').card
  set x3 := (S ∩ C').card
  set x4 := (S ∩ P').card
  set x5 := (C ∩ C').card
  set x6 := (C ∩ P').card
  set x7 := (P ∩ C').card
  set x8 := (P ∩ P').card
  have hov : ov S C P S' C' P' = i + x1 + x2 + x3 + x5 + x7 + x4 + x6 + x8 := rfl
  have hΛ : Λ ≤ i ^ 2 + x3 * (i + x4) + x1 * (i + x2) + x5 * (i + x2 + x4 + x8) :=
    card_Aset_inter S C P S' C' P'
  have h15 : x1 + x5 ≤ c := by
    rw [← hC, ← Finset.card_union_of_disjoint]
    · exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left
        Finset.inter_subset_left)
    · exact Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right hSC')
  have h35 : x3 + x5 ≤ c := by
    rw [← hC', ← Finset.card_union_of_disjoint]
    · exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right
        Finset.inter_subset_right)
    · exact Finset.disjoint_of_subset_left Finset.inter_subset_left
        (Finset.disjoint_of_subset_right Finset.inter_subset_left hSC)
  -- the three terms are nonnegative
  have hPi : ∀ a b d y : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ d → 0 ≤ y →
      0 ≤ Pi3 S C P S' C' P' a b d y := fun a b d y ha hb hd hy => by
    rw [Pi3_eq hSC hSP hCP]; positivity
  have hθ0 : 0 < θ := by linarith
  have hθ'0 : 0 < θ' := by linarith
  set TA := (1 + 16 * q ^ (2 * s0) * Z ^ l3 / e ^ 2) ^ n * Pi3 S C P S' C' P' (Z ^ l1) (Z ^ l1)
    (Z ^ l2) 1
  set TB := (θ' ^ l3)⁻¹ * (1 + 16 * q ^ s0 / e ^ 2) ^ n *
    Pi3 S C P S' C' P' (Z ^ l1 * θ') (Z ^ l1 * θ') (Z ^ l2 * θ') θ'
  set TC := (θ ^ l2)⁻¹ * (1 + 16 * q ^ s0 / e ^ 2) ^ n *
    Pi3 S C P S' C' P' (Z ^ l1) (Z ^ l1 * θ) (Z ^ c) 1
  have hTA : 0 ≤ TA := mul_nonneg (by positivity) (hPi _ _ _ _ (by positivity) (by positivity)
    (by positivity) (by norm_num))
  have hTB : 0 ≤ TB := mul_nonneg (by positivity) (hPi _ _ _ _ (by positivity) (by positivity)
    (by positivity) (by positivity))
  have hTC : 0 ≤ TC := mul_nonneg (by positivity) (hPi _ _ _ _ (by positivity) (by positivity)
    (by positivity) (by norm_num))
  have hK : 0 ≤ q ^ (2 * (k ^ 2 + c * (k + j))) * e ^ (2 * (n - 2 * (k + c + j))) := by
    positivity
  have hZpow : ∀ a b : ℕ, a ≤ b → Z ^ a ≤ Z ^ b := fun a b h => pow_le_pow_right₀ hZ1 h
  by_cases hC2 : x1 + x3 + x5 ≤ l2
  · have hL := lam_le i x1 x2 x3 x4 x5 x8 l1 l2 hi (by omega) (by omega)
    by_cases hO : ov S C P S' C' P' ≤ l3
    · -- case A
      refine (gen (16 * q ^ (2 * s0) * Z ^ l3) (by positivity) fun v hv => (hDs v hv).trans
        (mul_le_mul_of_nonneg_left (hZpow _ _ hO) (by positivity))).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hK
      refine le_trans ?_ (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl hTB) hTC)
      simp only [TA]
      rw [Pi3_eq hSC hSP hCP, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc Z ^ Λ ≤ Z ^ (l1 * i + l1 * (x1 + x3 + x5) + l2 * (x2 + x4 + x8)) :=
            hZpow _ _ (hΛ.trans hL)
        _ = _ := by ring
    · -- case B
      push Not at hO
      refine (gen _ (by positivity) hDb).trans (mul_le_mul_of_nonneg_left ?_ hK)
      refine le_trans ?_ (le_add_of_le_of_nonneg (le_add_of_nonneg_left hTA) hTC)
      simp only [TB]
      rw [Pi3_eq hSC hSP hCP]
      have hθov : θ' ^ l3 ≤ θ' ^ (i + (x1 + x3 + x5) + (x2 + x4 + x8) + (x6 + x7)) :=
        pow_le_pow_right₀ hθ' (by rw [hov] at hO; omega)
      have hZL : Z ^ Λ ≤ Z ^ (l1 * i + l1 * (x1 + x3 + x5) + l2 * (x2 + x4 + x8)) :=
        hZpow _ _ (hΛ.trans hL)
      have e1 : (Z ^ l1 * θ') ^ i * (Z ^ l1 * θ') ^ (x1 + x3 + x5) *
          (Z ^ l2 * θ') ^ (x2 + x4 + x8) * θ' ^ (x6 + x7) =
          Z ^ (l1 * i + l1 * (x1 + x3 + x5) + l2 * (x2 + x4 + x8)) *
            θ' ^ (i + (x1 + x3 + x5) + (x2 + x4 + x8) + (x6 + x7)) := by ring
      rw [e1]
      have hpos : 0 < θ' ^ l3 := by positivity
      rw [show (θ' ^ l3)⁻¹ * (1 + 16 * q ^ s0 / e ^ 2) ^ n *
          (Z ^ (l1 * i + l1 * (x1 + x3 + x5) + l2 * (x2 + x4 + x8)) *
            θ' ^ (i + (x1 + x3 + x5) + (x2 + x4 + x8) + (x6 + x7))) =
          (Z ^ (l1 * i + l1 * (x1 + x3 + x5) + l2 * (x2 + x4 + x8)) *
            (1 + 16 * q ^ s0 / e ^ 2) ^ n) *
            (θ' ^ (i + (x1 + x3 + x5) + (x2 + x4 + x8) + (x6 + x7)) / θ' ^ l3) by
        field_simp]
      have : 1 ≤ θ' ^ (i + (x1 + x3 + x5) + (x2 + x4 + x8) + (x6 + x7)) / θ' ^ l3 := by
        rw [le_div_iff₀ hpos, one_mul]; exact hθov
      calc Z ^ Λ * (1 + 16 * q ^ s0 / e ^ 2) ^ n
          ≤ Z ^ (l1 * i + l1 * (x1 + x3 + x5) + l2 * (x2 + x4 + x8)) *
              (1 + 16 * q ^ s0 / e ^ 2) ^ n :=
            mul_le_mul_of_nonneg_right hZL (by positivity)
        _ ≤ _ := le_mul_of_one_le_right (by positivity) this
  · -- case C
    push Not at hC2
    have hL := lam_le i x1 x2 x3 x4 x5 x8 l1 c hi h15 h35
    refine (gen _ (by positivity) hDb).trans (mul_le_mul_of_nonneg_left ?_ hK)
    refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg hTA hTB))
    simp only [TC]
    rw [Pi3_eq hSC hSP hCP]
    have hθC : θ ^ l2 ≤ θ ^ (x1 + x3 + x5) := pow_le_pow_right₀ hθ hC2.le
    have hZL : Z ^ Λ ≤ Z ^ (l1 * i + l1 * (x1 + x3 + x5) + c * (x2 + x4 + x8)) :=
      hZpow _ _ (hΛ.trans hL)
    have e1 : (Z ^ l1) ^ i * (Z ^ l1 * θ) ^ (x1 + x3 + x5) * (Z ^ c) ^ (x2 + x4 + x8) *
        (1 : ℝ) ^ (x6 + x7) =
        Z ^ (l1 * i + l1 * (x1 + x3 + x5) + c * (x2 + x4 + x8)) * θ ^ (x1 + x3 + x5) := by ring
    rw [e1]
    have hpos : 0 < θ ^ l2 := by positivity
    rw [show (θ ^ l2)⁻¹ * (1 + 16 * q ^ s0 / e ^ 2) ^ n *
        (Z ^ (l1 * i + l1 * (x1 + x3 + x5) + c * (x2 + x4 + x8)) * θ ^ (x1 + x3 + x5)) =
        (Z ^ (l1 * i + l1 * (x1 + x3 + x5) + c * (x2 + x4 + x8)) *
          (1 + 16 * q ^ s0 / e ^ 2) ^ n) * (θ ^ (x1 + x3 + x5) / θ ^ l2) by field_simp]
    have : 1 ≤ θ ^ (x1 + x3 + x5) / θ ^ l2 := by rw [le_div_iff₀ hpos, one_mul]; exact hθC
    calc Z ^ Λ * (1 + 16 * q ^ s0 / e ^ 2) ^ n
        ≤ Z ^ (l1 * i + l1 * (x1 + x3 + x5) + c * (x2 + x4 + x8)) *
            (1 + 16 * q ^ s0 / e ^ 2) ^ n :=
          mul_le_mul_of_nonneg_right hZL (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) this

end fewCommon

/-! ## Summing the pair bounds -/

section sums

variable {n : ℕ} {p : ℝ}

/-- `∑_v` of a region weight: `k a + c b + j d + (n - t)`. -/
noncomputable def wsum (n k c j : ℕ) (a b d : ℝ) : ℝ :=
  k * a + c * b + j * d + ((n - (k + c + j) : ℕ) : ℝ)

/-- The bound for the sum over all second triples of one weight product. -/
noncomputable def E3 (n k c j : ℕ) (a b d y : ℝ) : ℝ :=
  wsum n k c j a b d ^ k / k.factorial * (wsum n k c j b b y ^ c / c.factorial) *
    (wsum n k c j d y d ^ j / j.factorial)

lemma sum_piece_univ {S C P : Finset (Fin n)} {k c j : ℕ} (hS : S.card = k) (hC : C.card = c)
    (hP : P.card = j) (hSC : Disjoint S C) (hSP : Disjoint S P) (hCP : Disjoint C P)
    (a b d : ℝ) : ∑ v, piece S C P a b d 1 v = wsum n k c j a b d := by
  rw [sum_piece _ _ _ _ hSC hSP hCP, card_rest _ _ _ hSC hSP hCP]
  simp [hS, hC, hP, wsum, Fintype.card_fin]

lemma piece_nonneg {S C P : Finset (Fin n)} {a b d y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (hy : 0 ≤ y) (v : Fin n) : 0 ≤ piece S C P a b d y v := by
  unfold piece; split_ifs <;> assumption

/-- The sum over all second triples (not only the valid ones) of `Pi3`. -/
theorem sum_Pi3_le {S C P : Finset (Fin n)} {k c j : ℕ} (hS : S.card = k) (hC : C.card = c)
    (hP : P.card = j) (hSC : Disjoint S C) (hSP : Disjoint S P) (hCP : Disjoint C P)
    {a b d y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hy : 0 ≤ y) :
    ∑ S' ∈ powersetCard k (univ : Finset (Fin n)), ∑ C' ∈ powersetCard c (univ : Finset (Fin n)),
      ∑ P' ∈ powersetCard j (univ : Finset (Fin n)), Pi3 S C P S' C' P' a b d y ≤
        E3 n k c j a b d y := by
  have hsplit : ∑ S' ∈ powersetCard k (univ : Finset (Fin n)),
      ∑ C' ∈ powersetCard c (univ : Finset (Fin n)),
      ∑ P' ∈ powersetCard j (univ : Finset (Fin n)), Pi3 S C P S' C' P' a b d y =
      (∑ S' ∈ powersetCard k (univ : Finset (Fin n)), ∏ v ∈ S', piece S C P a b d 1 v) *
      (∑ C' ∈ powersetCard c (univ : Finset (Fin n)), ∏ v ∈ C', piece S C P b b y 1 v) *
      (∑ P' ∈ powersetCard j (univ : Finset (Fin n)), ∏ v ∈ P', piece S C P d y d 1 v) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S' _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun C' _ => ?_
    rw [Finset.mul_sum]; rfl
  rw [hsplit]
  unfold E3
  have h1 := esymm_le (piece S C P a b d 1) (piece_nonneg ha hb hd zero_le_one) univ k
  have h2 := esymm_le (piece S C P b b y 1) (piece_nonneg hb hb hy zero_le_one) univ c
  have h3 := esymm_le (piece S C P d y d 1) (piece_nonneg hd hy hd zero_le_one) univ j
  rw [sum_piece_univ hS hC hP hSC hSP hCP] at h1 h2 h3
  have n1 : 0 ≤ ∑ S' ∈ powersetCard k (univ : Finset (Fin n)), ∏ v ∈ S', piece S C P a b d 1 v :=
    Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun v _ =>
      piece_nonneg ha hb hd zero_le_one v
  have n2 : 0 ≤ ∑ C' ∈ powersetCard c (univ : Finset (Fin n)), ∏ v ∈ C', piece S C P b b y 1 v :=
    Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun v _ =>
      piece_nonneg hb hb hy zero_le_one v
  have n3 : 0 ≤ ∑ P' ∈ powersetCard j (univ : Finset (Fin n)), ∏ v ∈ P', piece S C P d y d 1 v :=
    Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun v _ =>
      piece_nonneg hd hy hd zero_le_one v
  exact mul_le_mul (mul_le_mul h1 h2 n2 (n1.trans h1)) h3 n3
    (mul_nonneg (n1.trans h1) (n2.trans h2))

lemma ex_NS_mul (c j : ℕ) (S S' : Finset (Fin n)) :
    ex p (fun x => NS c j S x * NS c j S' x) =
      ∑ C ∈ powersetCard c (univ \ S), ∑ P ∈ powersetCard j (univ \ (S ∪ C)),
        ∑ C' ∈ powersetCard c (univ \ S'), ∑ P' ∈ powersetCard j (univ \ (S' ∪ C')),
          pr p (fun x => Good S C P x ∧ Good S' C' P' x) := by
  have h : (fun x => NS c j S x * NS c j S' x) = fun x =>
      ∑ C ∈ powersetCard c (univ \ S), ∑ P ∈ powersetCard j (univ \ (S ∪ C)),
        ∑ C' ∈ powersetCard c (univ \ S'), ∑ P' ∈ powersetCard j (univ \ (S' ∪ C')),
          ind (fun x => Good S C P x ∧ Good S' C' P' x) x := by
    funext x
    simp only [NS]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum, ind_mul_ind]
  rw [h, ex_sum]; simp_rw [ex_sum, ex_ind]

/-- The R3 term: `K (Γ_A E_A + Γ_B E_B + Γ_C E_C)`. -/
noncomputable def T3 (p : ℝ) (n k c j l1 l2 l3 : ℕ) (θ θ' : ℝ) : ℝ :=
  (1 - p) ^ (2 * (k ^ 2 + c * (k + j))) * e0 (1 - p) k c j ^ (2 * (n - 2 * (k + c + j))) *
    ((1 + 16 * (1 - p) ^ (2 * min k (min c j)) * (1 - p)⁻¹ ^ l3 / e0 (1 - p) k c j ^ 2) ^ n *
        E3 n k c j ((1 - p)⁻¹ ^ l1) ((1 - p)⁻¹ ^ l1) ((1 - p)⁻¹ ^ l2) 1 +
      (θ' ^ l3)⁻¹ * (1 + 16 * (1 - p) ^ min k (min c j) / e0 (1 - p) k c j ^ 2) ^ n *
        E3 n k c j ((1 - p)⁻¹ ^ l1 * θ') ((1 - p)⁻¹ ^ l1 * θ') ((1 - p)⁻¹ ^ l2 * θ') θ' +
      (θ ^ l2)⁻¹ * (1 + 16 * (1 - p) ^ min k (min c j) / e0 (1 - p) k c j ^ 2) ^ n *
        E3 n k c j ((1 - p)⁻¹ ^ l1) ((1 - p)⁻¹ ^ l1 * θ) ((1 - p)⁻¹ ^ c) 1)

/-- **The pairs with few common points**, summed (the book's Lemma 48 with Step 2). -/
theorem sum_R3_le (hp : 0 < p) (hp1 : p < 1) {k c j l1 l2 l3 : ℕ} {θ θ' : ℝ} (hθ : 1 ≤ θ)
    (hθ' : 1 ≤ θ') (he : 0 < e0 (1 - p) k c j) {S : Finset (Fin n)} (hS : S.card = k) :
    ∑ S' ∈ (powersetCard k (univ : Finset (Fin n))).filter (fun S' => (S ∩ S').card ≤ l1),
      ex p (fun x => NS c j S x * NS c j S' x) ≤
        ((n - k).choose c * (n - k - c).choose j : ℝ) * T3 p n k c j l1 l2 l3 θ θ' := by
  classical
  set q := 1 - p
  set Z := q⁻¹
  have hq0 : 0 < q := by simp only [q]; linarith
  have hZ0 : 0 ≤ Z := by positivity
  set F := (powersetCard k (univ : Finset (Fin n))).filter (fun S' => (S ∩ S').card ≤ l1)
  set K := q ^ (2 * (k ^ 2 + c * (k + j))) * e0 q k c j ^ (2 * (n - 2 * (k + c + j)))
  set GA := (1 + 16 * q ^ (2 * min k (min c j)) * Z ^ l3 / e0 q k c j ^ 2) ^ n
  set GB := (θ' ^ l3)⁻¹ * (1 + 16 * q ^ min k (min c j) / e0 q k c j ^ 2) ^ n
  set GC := (θ ^ l2)⁻¹ * (1 + 16 * q ^ min k (min c j) / e0 q k c j ^ 2) ^ n
  have hK : 0 ≤ K := by positivity
  have hGA : 0 ≤ GA := by positivity
  have hGB : 0 ≤ GB := by have : 0 < θ' := by linarith
                          positivity
  have hGC : 0 ≤ GC := by have : 0 < θ := by linarith
                          positivity
  -- the weights of the three terms
  let X : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → ℝ → ℝ → ℝ → ℝ → ℝ :=
    fun C P S' a b d y => ∑ C' ∈ powersetCard c (univ \ S'),
      ∑ P' ∈ powersetCard j (univ \ (S' ∪ C')), Pi3 S C P S' C' P' a b d y
  have step : ∀ S' ∈ F, ex p (fun x => NS c j S x * NS c j S' x) ≤
      ∑ C ∈ powersetCard c (univ \ S), ∑ P ∈ powersetCard j (univ \ (S ∪ C)),
        K * (GA * X C P S' (Z ^ l1) (Z ^ l1) (Z ^ l2) 1 +
          GB * X C P S' (Z ^ l1 * θ') (Z ^ l1 * θ') (Z ^ l2 * θ') θ' +
          GC * X C P S' (Z ^ l1) (Z ^ l1 * θ) (Z ^ c) 1) := by
    intro S' hS'
    obtain ⟨hS'1, hi⟩ := Finset.mem_filter.1 hS'
    have hS'k := (Finset.mem_powersetCard.1 hS'1).2
    rw [ex_NS_mul]
    refine Finset.sum_le_sum fun C hC => Finset.sum_le_sum fun P hP => ?_
    obtain ⟨hSC, hCc⟩ := mem_range_C hC
    obtain ⟨hSP, hCP, hPc⟩ := mem_range_P hP
    simp only [X, Finset.mul_sum, Finset.sum_add_distrib.symm]
    refine Finset.sum_le_sum fun C' hC' => Finset.sum_le_sum fun P' hP' => ?_
    obtain ⟨hSC', hCc'⟩ := mem_range_C hC'
    obtain ⟨hSP', hCP', hPc'⟩ := mem_range_P hP'
    have := pr_pair_linear hp hp1 hθ hθ' he hS hCc hPc hS'k hCc' hPc' hSC hSP hCP hSC' hSP'
      hCP' hi (l2 := l2) (l3 := l3)
    refine this.trans (le_of_eq ?_)
    simp only [K, GA, GB, GC, q, Z]
  have hX : ∀ C P a b d y, (C ∈ powersetCard c (univ \ S)) →
      (P ∈ powersetCard j (univ \ (S ∪ C))) → 0 ≤ a → 0 ≤ b → 0 ≤ d → 0 ≤ y →
      ∑ S' ∈ F, X C P S' a b d y ≤ E3 n k c j a b d y := by
    intro C P a b d y hC hP ha hb hd hy
    obtain ⟨hSC, hCc⟩ := mem_range_C hC
    obtain ⟨hSP, hCP, hPc⟩ := mem_range_P hP
    have hnn : ∀ S' C' P' : Finset (Fin n), 0 ≤ Pi3 S C P S' C' P' a b d y := fun S' C' P' => by
      rw [Pi3_eq hSC hSP hCP]; positivity
    refine le_trans ?_ (sum_Pi3_le hS hCc hPc hSC hSP hCP ha hb hd hy)
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun S' _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hnn _ _ _)
      |>.trans' (Finset.sum_le_sum fun S' _ => ?_)
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.powersetCard_mono (Finset.subset_univ _))
      (fun C' _ _ => Finset.sum_nonneg fun _ _ => hnn _ _ _) |>.trans' (Finset.sum_le_sum
        fun C' _ => ?_)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.powersetCard_mono (Finset.subset_univ _))
      (fun P' _ _ => hnn _ _ _)
  calc ∑ S' ∈ F, ex p (fun x => NS c j S x * NS c j S' x)
      ≤ ∑ S' ∈ F, ∑ C ∈ powersetCard c (univ \ S), ∑ P ∈ powersetCard j (univ \ (S ∪ C)),
          K * (GA * X C P S' (Z ^ l1) (Z ^ l1) (Z ^ l2) 1 +
            GB * X C P S' (Z ^ l1 * θ') (Z ^ l1 * θ') (Z ^ l2 * θ') θ' +
            GC * X C P S' (Z ^ l1) (Z ^ l1 * θ) (Z ^ c) 1) := Finset.sum_le_sum step
    _ = ∑ C ∈ powersetCard c (univ \ S), ∑ P ∈ powersetCard j (univ \ (S ∪ C)),
          K * (GA * ∑ S' ∈ F, X C P S' (Z ^ l1) (Z ^ l1) (Z ^ l2) 1 +
            GB * ∑ S' ∈ F, X C P S' (Z ^ l1 * θ') (Z ^ l1 * θ') (Z ^ l2 * θ') θ' +
            GC * ∑ S' ∈ F, X C P S' (Z ^ l1) (Z ^ l1 * θ) (Z ^ c) 1) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun C _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun P _ => ?_
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ ∑ C ∈ powersetCard c (univ \ S), ∑ P ∈ powersetCard j (univ \ (S ∪ C)),
          T3 p n k c j l1 l2 l3 θ θ' := by
        refine Finset.sum_le_sum fun C hC => Finset.sum_le_sum fun P hP => ?_
        have hθ0 : 0 ≤ θ := by linarith
        have hθ'0 : 0 ≤ θ' := by linarith
        unfold T3
        refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) hK
        · exact mul_le_mul_of_nonneg_left (hX C P _ _ _ _ hC hP (by positivity) (by positivity)
            (by positivity) zero_le_one) hGA
        · exact mul_le_mul_of_nonneg_left (hX C P _ _ _ _ hC hP (by positivity) (by positivity)
            (by positivity) hθ'0) hGB
        · exact mul_le_mul_of_nonneg_left (hX C P _ _ _ _ hC hP (by positivity) (by positivity)
            (by positivity) zero_le_one) hGC
    _ = _ := by
        rw [Finset.sum_congr rfl fun C hC => by
          rw [Finset.sum_const, Finset.card_powersetCard, card_univ_sdiff2 (mem_range_C hC).1,
            hS, (mem_range_C hC).2]]
        rw [Finset.sum_const, Finset.card_powersetCard, card_univ_sdiff, hS]
        simp only [nsmul_eq_mul]; ring

end sums

/-! ## The second moment -/

section second

variable {n : ℕ} {p : ℝ}

/-- The book's Lemma 49 bound for `k`-sets meeting in `m` points. -/
noncomputable def B1 (p : ℝ) (n k c j m : ℕ) : ℝ :=
  (1 - p) ^ (2 * k ^ 2 - m ^ 2) * (1 - p) ^ (c * (k + j)) *
    e0 (1 - p) k c j ^ (n - (k + c + j) - (k - m)) * (n - k - c).choose j *
      (((n - k : ℕ) : ℝ) + (k - m : ℕ) * (1 - p)⁻¹ ^ k) ^ c / c.factorial

/-- The bound for one second set `S'` meeting `S` in `m > ℓ₁` points. -/
noncomputable def Fm (p : ℝ) (n k c j m : ℕ) : ℝ :=
  if m = k then ((n - k).choose c * (n - k - c).choose j : ℝ) * piG (1 - p) n k c j
  else min (B1 p n k c j m) ((1 - p) ^ (2 * k ^ 2 - m ^ 2))

/-- **The bound for `E[W²]`.** -/
noncomputable def EW2 (p : ℝ) (n k c j l1 l2 l3 : ℕ) (θ θ' : ℝ) : ℝ :=
  n.choose k * (((n - k).choose c * (n - k - c).choose j : ℝ) * T3 p n k c j l1 l2 l3 θ θ' +
    ∑ m ∈ (Finset.range (k + 1)).filter (fun m => l1 < m),
      (k.choose m * (n - k).choose (k - m) : ℝ) * Fm p n k c j m)

lemma piG_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n k c j : ℕ) : 0 ≤ piG q n k c j := by
  have a := pow_le_one₀ hq0 hq1 (n := k)
  have b := pow_le_one₀ hq0 hq1 (n := c)
  have d := pow_le_one₀ hq0 hq1 (n := j)
  have a' := pow_nonneg hq0 k
  have b' := pow_nonneg hq0 c
  have d' := pow_nonneg hq0 j
  unfold piG reqVal
  have h1 : 0 ≤ 1 - q ^ k := by linarith
  have h2 : 0 ≤ 1 - q ^ c := by linarith
  have h3 : 0 ≤ 1 - q ^ j := by linarith
  positivity

theorem ex_W_sq_le (hp : 0 < p) (hp1 : p < 1) {k c j l1 l2 l3 : ℕ} {θ θ' : ℝ} (hθ : 1 ≤ θ)
    (hθ' : 1 ≤ θ') (he : 0 < e0 (1 - p) k c j) :
    ex p (fun x => Wc (n := n) k c j x ^ 2) ≤ EW2 p n k c j l1 l2 l3 θ θ' := by
  classical
  have hq0 : 0 ≤ 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  rw [ex_W_sq]
  set R := (Finset.range (k + 1)).filter (fun m => l1 < m)
  have hFm : ∀ m, 0 ≤ Fm p n k c j m := fun m => by
    unfold Fm B1
    have := e0_nonneg hq0 hq1 k c j
    have := piG_nonneg hq0 hq1 n k c j
    split_ifs
    · positivity
    · exact le_min (by positivity) (by positivity)
  have perS : ∀ S ∈ powersetCard k (univ : Finset (Fin n)),
      ∑ S' ∈ powersetCard k (univ : Finset (Fin n)), ex p (fun x => NS c j S x * NS c j S' x) ≤
        ((n - k).choose c * (n - k - c).choose j : ℝ) * T3 p n k c j l1 l2 l3 θ θ' +
          ∑ m ∈ R, (k.choose m * (n - k).choose (k - m) : ℝ) * Fm p n k c j m := by
    intro S hS
    have hSk := (Finset.mem_powersetCard.1 hS).2
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun S' => (S ∩ S').card ≤ l1)]
    refine add_le_add (sum_R3_le hp hp1 hθ hθ' he hSk) ?_
    set G := (powersetCard k (univ : Finset (Fin n))).filter (fun S' => ¬ (S ∩ S').card ≤ l1)
    have hmaps : ∀ S' ∈ G, (S ∩ S').card ∈ R := fun S' hS' => by
      simp only [G, Finset.mem_filter, not_le] at hS'
      simp only [R, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (hSk ▸ Finset.card_le_card Finset.inter_subset_left), hS'.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun m hm => ?_
    have hmk : m ≤ k := by
      simp only [R, Finset.mem_filter, Finset.mem_range] at hm; omega
    have hbound : ∀ S' ∈ G.filter (fun S' => (S ∩ S').card = m),
        ex p (fun x => NS c j S x * NS c j S' x) ≤ Fm p n k c j m := by
      intro S' hS'
      simp only [G, Finset.mem_filter, Finset.mem_powersetCard] at hS'
      obtain ⟨⟨⟨-, hS'k⟩, -⟩, hm'⟩ := hS'
      unfold Fm
      split_ifs with hmk'
      · -- `S' = S`
        have hsub : S ⊆ S' := by
          have h1 : S ∩ S' = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
            (by rw [hm', hmk', hSk])
          rw [← h1]; exact Finset.inter_subset_right
        have hSS : S = S' := Finset.eq_of_subset_of_card_le hsub (by rw [hS'k, hSk])
        subst hSS
        exact (ex_pair_diag hp.le hp1.le c j S).trans (le_of_eq (ex_NS c j S hSk))
      · refine le_min ?_ ?_
        · have := ex_pair_R1 (c := c) (j := j) hp.le hp1 hSk hS'k
          rw [hm'] at this
          have hc := card_sq_union S S'
          rw [hSk, hS'k, hm'] at hc
          rw [show (S ×ˢ S ∪ S' ×ˢ S').card = 2 * k ^ 2 - m ^ 2 by omega] at this
          refine this.trans (le_of_eq ?_)
          unfold B1; ring
        · have := ex_pair_ind hp.le hp1.le c j S S'
          have hc := card_sq_union S S'
          rw [hSk, hS'k, hm'] at hc
          rwa [show (S ×ˢ S ∪ S' ×ˢ S').card = 2 * k ^ 2 - m ^ 2 by omega] at this
    calc ∑ S' ∈ G.filter (fun S' => (S ∩ S').card = m), ex p (fun x => NS c j S x * NS c j S' x)
        ≤ ∑ S' ∈ G.filter (fun S' => (S ∩ S').card = m), Fm p n k c j m :=
          Finset.sum_le_sum hbound
      _ = (G.filter (fun S' => (S ∩ S').card = m)).card * Fm p n k c j m := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k.choose m * (n - k).choose (k - m) : ℝ) * Fm p n k c j m := by
          refine mul_le_mul_of_nonneg_right ?_ (hFm m)
          have h1 : (G.filter (fun S' => (S ∩ S').card = m)).card ≤
              ((powersetCard k (univ : Finset (Fin n))).filter
                fun S' => (S ∩ S').card = m).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
          exact_mod_cast h1.trans (card_meet_le S hSk)
  calc ∑ S ∈ powersetCard k (univ : Finset (Fin n)), ∑ S' ∈ powersetCard k (univ : Finset (Fin n)),
        ex p (fun x => NS c j S x * NS c j S' x)
      ≤ ∑ S ∈ powersetCard k (univ : Finset (Fin n)),
          (((n - k).choose c * (n - k - c).choose j : ℝ) * T3 p n k c j l1 l2 l3 θ θ' +
            ∑ m ∈ R, (k.choose m * (n - k).choose (k - m) : ℝ) * Fm p n k c j m) :=
        Finset.sum_le_sum perS
    _ = _ := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; rfl

end second

/-! ## Frame 215 and the partition (Lemma 29) -/

section frame

/-- Frame `215`: three non-central points; among `y₁, y₂, y₃` (here `some 0, some 1, some 2`) all
arrows are present except `y₂ → y₁`, `y₂ → y₃` and the loop at `y₃`. -/
abbrev frame215 : Option (Fin 3) → Option (Fin 3) → Prop := s017codeFrame 3 215

lemma frame215_none_left (b : Option (Fin 3)) : frame215 none b := by
  cases b <;> rfl

lemma frame215_none_right (a : Option (Fin 3)) : frame215 a none := by
  cases a <;> rfl

/-- The absent arrows of frame 215 are exactly `y₂ ↛ y₁`, `y₂ ↛ y₃`, `y₃ ↛ y₃`. -/
lemma frame215_some (a b : Fin 3) :
    frame215 (some a) (some b) ↔ ¬ ((a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 2)) := by
  fin_cases a <;> fin_cases b <;> decide

variable {n : ℕ}

/-- Every point has a successor outside every `t`-set. -/
def Deg (t : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ u, ∀ T ∈ powersetCard t (univ : Finset (Fin n)), ∃ v ∉ T, x (u, v) = true

/-- The map of the partition `(A, P, C, S)` onto frame 215. -/
def toF (S C P : Finset (Fin n)) (v : Fin n) : Option (Fin 3) :=
  if v ∈ S then some 2 else if v ∈ C then some 1 else if v ∈ P then some 0 else none

/-- **Lemma 29(2)**, for a good triple: if moreover every point has a successor outside
`S ∪ C ∪ P` and some point is outside, then `(A, P, C, S)` is a 215-partition. -/
theorem mapsOnto_of_good {S C P : Finset (Fin n)} {x : Fin n × Fin n → Bool}
    (hSC : Disjoint S C) (hSP : Disjoint S P) (hCP : Disjoint C P) (hS : S.Nonempty)
    (hC : C.Nonempty) (hP : P.Nonempty) (hA : ∃ v, v ∉ S ∪ C ∪ P)
    (hg : Good S C P x) (hd : ∀ u, ∃ v ∉ S ∪ C ∪ P, x (u, v) = true) :
    MapsOnto (rel (fun u v => x (u, v))) frame215 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hg
  have fS : ∀ v ∈ S, toF S C P v = some 2 := fun v hv => by simp [toF, hv]
  have fC : ∀ v ∈ C, toF S C P v = some 1 := fun v hv => by
    simp [toF, hv, Finset.disjoint_right.1 hSC hv]
  have fP : ∀ v ∈ P, toF S C P v = some 0 := fun v hv => by
    simp [toF, hv, Finset.disjoint_right.1 hSP hv, Finset.disjoint_right.1 hCP hv]
  have fA : ∀ v, v ∉ S ∪ C ∪ P → toF S C P v = none := fun v hv => by
    simp only [Finset.mem_union, not_or] at hv
    simp [toF, hv.1.1, hv.1.2, hv.2]
  refine ⟨toF S C P, ?_, ⟨?_, ?_⟩⟩
  · rintro (_ | a)
    · obtain ⟨v, hv⟩ := hA; exact ⟨v, fA v hv⟩
    · fin_cases a
      · obtain ⟨v, hv⟩ := hP; exact ⟨v, fP v hv⟩
      · obtain ⟨v, hv⟩ := hC; exact ⟨v, fC v hv⟩
      · obtain ⟨v, hv⟩ := hS; exact ⟨v, fS v hv⟩
  · intro u v huv
    simp only [rel] at huv
    by_cases hu : u ∈ S
    · rw [fS u hu]
      by_cases hv : v ∈ S
      · rw [h0 u hu v hv] at huv; exact absurd huv Bool.false_ne_true
      by_cases hvC : v ∈ C
      · rw [fC v hvC]; decide
      by_cases hvP : v ∈ P
      · rw [fP v hvP]; decide
      · rw [fA v (by simp [hv, hvC, hvP])]; exact frame215_none_right _
    by_cases huC : u ∈ C
    · rw [fC u huC]
      by_cases hv : v ∈ S
      · rw [h1 u huC v (Finset.mem_union_left _ hv)] at huv; exact absurd huv Bool.false_ne_true
      by_cases hvC : v ∈ C
      · rw [fC v hvC]; decide
      by_cases hvP : v ∈ P
      · rw [h1 u huC v (Finset.mem_union_right _ hvP)] at huv
        exact absurd huv Bool.false_ne_true
      · rw [fA v (by simp [hv, hvC, hvP])]; exact frame215_none_right _
    have hrest : toF S C P u = some 0 ∨ toF S C P u = none := by
      by_cases huP : u ∈ P
      · exact Or.inl (fP u huP)
      · exact Or.inr (fA u (by simp [hu, huC, huP]))
    by_cases hv : v ∈ S
    · rw [fS v hv]; rcases hrest with h | h <;> rw [h] <;> decide
    by_cases hvC : v ∈ C
    · rw [fC v hvC]; rcases hrest with h | h <;> rw [h] <;> decide
    by_cases hvP : v ∈ P
    · rw [fP v hvP]; rcases hrest with h | h <;> rw [h] <;> decide
    · rw [fA v (by simp [hv, hvC, hvP])]; exact frame215_none_right _
  · intro u t ht
    rcases t with _ | b
    · obtain ⟨v, hv, hx⟩ := hd u; exact ⟨v, hx, fA v hv⟩
    · fin_cases b
      · -- `t = y₁`: `u ∉ C`
        have huC : u ∉ C := by
          intro huC; rw [fC u huC] at ht; exact absurd ht (by decide)
        obtain ⟨v, hv, hx⟩ := h5 u huC; exact ⟨v, hx, fP v hv⟩
      · obtain ⟨v, hv, hx⟩ := h3 u; exact ⟨v, hx, fC v hv⟩
      · -- `t = y₃`: `u ∉ S ∪ C`
        have huS : u ∉ S := by
          intro huS; rw [fS u huS] at ht; exact absurd ht (by decide)
        have huC : u ∉ C := by
          intro huC; rw [fC u huC] at ht; exact absurd ht (by decide)
        obtain ⟨v, hv, hx⟩ := h2 u huS huC; exact ⟨v, hx, fS v hv⟩

end frame

/-! ## The reduction: `Pr(no 215-partition) ≤ E[W²]/E[W]² - 1 + n C(n,t) q^{n-t}` -/

section reduction

variable {n : ℕ} {p : ℝ}

lemma pr_not_deg_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (t : ℕ) :
    pr p (fun x : Fin n × Fin n → Bool => ¬ Deg t x) ≤
      n * n.choose t * (1 - p) ^ (n - t) := by
  classical
  calc pr p (fun x : Fin n × Fin n → Bool => ¬ Deg t x)
      ≤ pr p (fun x => ∃ uT ∈ (univ : Finset (Fin n)) ×ˢ powersetCard t (univ : Finset (Fin n)),
          ∀ i ∈ {uT.1} ×ˢ (univ \ uT.2), x i = false) := by
        refine pr_mono hp hp1 fun x hx => ?_
        simp only [Deg, not_forall, not_exists, not_and] at hx
        obtain ⟨u, T, hT, hno⟩ := hx
        refine ⟨(u, T), Finset.mem_product.2 ⟨Finset.mem_univ _, hT⟩, fun i hi => ?_⟩
        obtain ⟨h1, h2⟩ := Finset.mem_product.1 hi
        rw [Finset.mem_singleton] at h1
        have h2' : i.2 ∉ T := (Finset.mem_sdiff.1 h2).2
        have := hno i.2 h2'
        rw [show i = (u, i.2) from Prod.ext h1 rfl]
        simpa using this
    _ ≤ ∑ uT ∈ (univ : Finset (Fin n)) ×ˢ powersetCard t (univ : Finset (Fin n)),
          pr p (fun x : Fin n × Fin n → Bool => ∀ i ∈ {uT.1} ×ˢ (univ \ uT.2), x i = false) :=
        pr_exists_le hp hp1 _ _
    _ = ∑ _uT ∈ (univ : Finset (Fin n)) ×ˢ powersetCard t (univ : Finset (Fin n)),
          (1 - p) ^ (n - t) := by
        refine Finset.sum_congr rfl fun uT huT => ?_
        rw [pr_allFalse, card_single_prod, card_univ_sdiff,
          (Finset.mem_powersetCard.1 (Finset.mem_product.1 huT).2).2]
    _ = _ := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

lemma one_sub_qpow_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {m : ℕ} (hm : 1 ≤ m) :
    0 < 1 - q ^ m := by
  have := pow_lt_one₀ hq0.le hq1 (by omega : m ≠ 0); linarith

lemma e0_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k c j : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c)
    (hj : 1 ≤ j) : 0 < e0 q k c j := by
  unfold e0
  have := one_sub_qpow_pos hq0 hq1 hk
  have := one_sub_qpow_pos hq0 hq1 hc
  have := one_sub_qpow_pos hq0 hq1 hj
  positivity

lemma piG_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) {k c j : ℕ} (hk : 1 ≤ k)
    (hc : 1 ≤ c) (hj : 1 ≤ j) : 0 < piG q n k c j := by
  unfold piG reqVal
  have := one_sub_qpow_pos hq0 hq1 hk
  have := one_sub_qpow_pos hq0 hq1 hc
  have := one_sub_qpow_pos hq0 hq1 hj
  positivity

/-- The expected number of good triples is positive. -/
lemma ex_W_pos (hp : 0 < p) (hp1 : p < 1) {k c j : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c) (hj : 1 ≤ j)
    (ht : k + c + j ≤ n) :
    0 < (n.choose k * (n - k).choose c * (n - k - c).choose j : ℝ) * piG (1 - p) n k c j := by
  have h1 : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have h2 : 0 < ((n - k).choose c : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have h3 : 0 < ((n - k - c).choose j : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have := piG_pos (by linarith : (0 : ℝ) < 1 - p) (by linarith) n hk hc hj
  positivity

/-- **The reduction.** For any sizes `k, c, j ≥ 1` with `k + c + j < n` and any parameters
`ℓ₁, ℓ₂, ℓ₃`, `θ, θ' ≥ 1`, the probability that `𝒢_n` has no 215-partition is at most
`E[W²]/E[W]² - 1 + n C(n,t) q^{n-t}`, with `E[W²]` bounded by `EW2`. -/
theorem prob_not_maps_le (hp : 0 < p) (hp1 : p < 1) {k c j l1 l2 l3 : ℕ} {θ θ' : ℝ}
    (hθ : 1 ≤ θ) (hθ' : 1 ≤ θ') (hk : 1 ≤ k) (hc : 1 ≤ c) (hj : 1 ≤ j) (ht : k + c + j < n) :
    1 - prob p (fun E : Config n => MapsOnto (rel E) frame215) ≤
      EW2 p n k c j l1 l2 l3 θ θ' /
          ((n.choose k * (n - k).choose c * (n - k - c).choose j : ℝ) *
            piG (1 - p) n k c j) ^ 2 - 1 +
        n * n.choose (k + c + j) * (1 - p) ^ (n - (k + c + j)) := by
  classical
  have hq0 : (0 : ℝ) < 1 - p := by linarith
  have he : 0 < e0 (1 - p) k c j := e0_pos hq0 (by linarith) hk hc hj
  have hEW := ex_W_pos hp hp1 hk hc hj ht.le
  rw [← ex_W (n := n) (p := p) k c j] at hEW ⊢
  have hnot : 1 - prob p (fun E : Config n => MapsOnto (rel E) frame215) =
      prob p (fun E : Config n => ¬ MapsOnto (rel E) frame215) := by
    have := prob_add_not (p := p) (fun E : Config n => MapsOnto (rel E) frame215); linarith
  rw [hnot, prob_eq_pr]
  have hsub : ∀ x : Fin n × Fin n → Bool, ¬ MapsOnto (rel (fun u v => x (u, v))) frame215 →
      Wc k c j x = 0 ∨ ¬ Deg (k + c + j) x := by
    intro x hx
    by_contra hcon
    push Not at hcon
    obtain ⟨hW, hD⟩ := hcon
    -- a good triple exists
    have : ∃ S ∈ powersetCard k (univ : Finset (Fin n)), ∃ C ∈ powersetCard c (univ \ S),
        ∃ P ∈ powersetCard j (univ \ (S ∪ C)), Good S C P x := by
      by_contra hno
      push Not at hno
      exact hW (Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun C hC =>
        Finset.sum_eq_zero fun P hP => by simp [ind, hno S hS C hC P hP])
    obtain ⟨S, hS, C, hC, P, hP, hg⟩ := this
    obtain ⟨hSC, hCc⟩ := mem_range_C hC
    obtain ⟨hSP, hCP, hPc⟩ := mem_range_P hP
    have hSk := (Finset.mem_powersetCard.1 hS).2
    have hU : (S ∪ C ∪ P).card = k + c + j := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hSP, hCP⟩),
        Finset.card_union_of_disjoint hSC, hSk, hCc, hPc]
    apply hx
    refine mapsOnto_of_good hSC hSP hCP (Finset.card_pos.1 (by omega))
      (Finset.card_pos.1 (by omega)) (Finset.card_pos.1 (by omega)) ?_ hg
      fun u => hD u _ (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hU⟩)
    by_contra hall
    push Not at hall
    have : (univ : Finset (Fin n)) ⊆ S ∪ C ∪ P := fun v _ => hall v
    have := Finset.card_le_card this
    rw [Finset.card_univ, Fintype.card_fin] at this; omega
  calc pr p (fun x : Fin n × Fin n → Bool => ¬ MapsOnto (rel (fun u v => x (u, v))) frame215)
      ≤ pr p (fun x => Wc k c j x = 0 ∨ ¬ Deg (k + c + j) x) := pr_mono hp.le hp1.le hsub
    _ ≤ pr p (fun x => Wc k c j x = 0) + pr p (fun x => ¬ Deg (k + c + j) x) :=
        pr_or_le hp.le hp1.le _ _
    _ ≤ (ex p (fun x => Wc k c j x ^ 2) / ex p (Wc k c j) ^ 2 - 1) +
          n * n.choose (k + c + j) * (1 - p) ^ (n - (k + c + j)) :=
        add_le_add (pr_eq_zero_le hp.le hp1.le _ hEW) (pr_not_deg_le hp.le hp1.le _)
    _ ≤ _ := by
        have h2 := ex_W_sq_le (n := n) (l1 := l1) (l2 := l2) (l3 := l3) hp hp1 hθ hθ' he
        have hpos : 0 < ex p (Wc (n := n) k c j) ^ 2 := by positivity
        have := div_le_div_of_nonneg_right h2 hpos.le
        linarith

end reduction

/-! ## Presence from the analytic limit -/

section presence

open Filter Topology

/-- The bound of the reduction, for sizes and parameters given as functions of `n`. -/
noncomputable def bound (p : ℝ) (k c j l1 l2 l3 : ℕ → ℕ) (θ θ' : ℕ → ℝ) (n : ℕ) : ℝ :=
  EW2 p n (k n) (c n) (j n) (l1 n) (l2 n) (l3 n) (θ n) (θ' n) /
      ((n.choose (k n) * (n - k n).choose (c n) * (n - k n - c n).choose (j n) : ℝ) *
        piG (1 - p) n (k n) (c n) (j n)) ^ 2 - 1 +
    n * n.choose (k n + c n + j n) * (1 - p) ^ (n - (k n + c n + j n))

/-- **Theorem 45 from the analytic limit**, for any `0 < p < 1` and any choice of the sizes and
parameters: if the bound tends to `0`, frame 215 is present. -/
theorem present_of_bound {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (k c j l1 l2 l3 : ℕ → ℕ)
    (θ θ' : ℕ → ℝ)
    (hpar : ∀ᶠ n in atTop, 1 ≤ k n ∧ 1 ≤ c n ∧ 1 ≤ j n ∧ k n + c n + j n < n ∧
      1 ≤ θ n ∧ 1 ≤ θ' n)
    (hlim : Tendsto (bound p k c j l1 l2 l3 θ θ') atTop (𝓝 0)) :
    Present p frame215 := by
  unfold Present
  have hle : ∀ᶠ n in atTop, 1 - bound p k c j l1 l2 l3 θ θ' n ≤
      prob p (fun E : Config n => MapsOnto (rel E) frame215) := by
    filter_upwards [hpar] with n hn
    obtain ⟨hk, hc, hj, ht, hθ, hθ'⟩ := hn
    have := prob_not_maps_le (n := n) (l1 := l1 n) (l2 := l2 n) (l3 := l3 n) hp hp1 hθ hθ' hk hc
      hj ht
    unfold bound; linarith
  have hge : ∀ n, prob p (fun E : Config n => MapsOnto (rel E) frame215) ≤ 1 :=
    fun n => prob_le_one hp.le hp1.le _
  have hlim1 : Tendsto (fun n => 1 - bound p k c j l1 l2 l3 θ θ' n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim1 tendsto_const_nhds hle
    (Eventually.of_forall hge)

end presence


/-! # Part II: the analysis at `p = 1/2` -/

section analysis

open Real Filter Topology



/-! ## Generic analytic tools -/

/-- `E3 ≤ C(n,k) C(n-k,c) C(n-k-c,j) e^{t² M/(n-t)}` when all weights are in `[0, M]`. -/
lemma E3_le {n k c j : ℕ} (ht : k + c + j < n) {a b d y M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (hy : 0 ≤ y) (haM : a ≤ M) (hbM : b ≤ M) (hdM : d ≤ M) (hyM : y ≤ M) :
    E3 n k c j a b d y ≤ (n.choose k * (n - k).choose c * (n - k - c).choose j : ℝ) *
      Real.exp ((k + c + j : ℕ) ^ 2 * M / ((n - (k + c + j) : ℕ) : ℝ)) := by
  set m : ℝ := ((n - (k + c + j) : ℕ) : ℝ) with hmdef
  have hm : 0 < m := by rw [hmdef]; exact_mod_cast Nat.sub_pos_of_lt ht
  have hM : 0 ≤ M := ha.trans haM
  have hm1 : m ≤ ((n + 1 - k : ℕ) : ℝ) := by rw [hmdef]; exact_mod_cast (by omega)
  have hm2 : m ≤ ((n - k + 1 - c : ℕ) : ℝ) := by rw [hmdef]; exact_mod_cast (by omega)
  have hm3 : m ≤ ((n - k - c + 1 - j : ℕ) : ℝ) := by rw [hmdef]; exact_mod_cast (by omega)
  have ht' : ((k + c + j : ℕ) : ℝ) = k + c + j := by push_cast; ring
  -- the three sums
  have w1 : wsum n k c j a b d ≤ m + (k + c + j) * M := by
    unfold wsum; rw [← hmdef]; nlinarith
  have w2 : wsum n k c j b b y ≤ m + (k + c + j) * M := by
    unfold wsum; rw [← hmdef]; nlinarith
  have w3 : wsum n k c j d y d ≤ m + (k + c + j) * M := by
    unfold wsum; rw [← hmdef]; nlinarith
  have g1 : m ≤ wsum n k c j a b d := by
    unfold wsum; rw [← hmdef]; have : (0 : ℝ) ≤ k * a + c * b + j * d := by positivity
    linarith
  have g2 : m ≤ wsum n k c j b b y := by
    unfold wsum; rw [← hmdef]; have : (0 : ℝ) ≤ k * b + c * b + j * y := by positivity
    linarith
  have g3 : m ≤ wsum n k c j d y d := by
    unfold wsum; rw [← hmdef]; have : (0 : ℝ) ≤ k * d + c * y + j * d := by positivity
    linarith
  have f1 := pow_div_fact_le n k hm hm1 g1
  have f2 := pow_div_fact_le (n - k) c hm hm2 g2
  have f3 := pow_div_fact_le (n - k - c) j hm hm3 g3
  have e1 : Real.exp (k * (wsum n k c j a b d - m) / m) ≤ Real.exp (k * ((k + c + j) * M) / m) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by nlinarith) hm.le)
  have e2 : Real.exp (c * (wsum n k c j b b y - m) / m) ≤ Real.exp (c * ((k + c + j) * M) / m) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by nlinarith) hm.le)
  have e3 : Real.exp (j * (wsum n k c j d y d - m) / m) ≤ Real.exp (j * ((k + c + j) * M) / m) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by nlinarith) hm.le)
  have c1 : (0 : ℝ) ≤ n.choose k := by positivity
  have c2 : (0 : ℝ) ≤ (n - k).choose c := by positivity
  have c3 : (0 : ℝ) ≤ (n - k - c).choose j := by positivity
  unfold E3
  calc wsum n k c j a b d ^ k / k.factorial * (wsum n k c j b b y ^ c / c.factorial) *
        (wsum n k c j d y d ^ j / j.factorial)
      ≤ (n.choose k * Real.exp (k * ((k + c + j) * M) / m)) *
          ((n - k).choose c * Real.exp (c * ((k + c + j) * M) / m)) *
          ((n - k - c).choose j * Real.exp (j * ((k + c + j) * M) / m)) := by
        apply mul_le_mul (mul_le_mul (f1.trans (mul_le_mul_of_nonneg_left e1 c1))
          (f2.trans (mul_le_mul_of_nonneg_left e2 c2))
          (div_nonneg (pow_nonneg (hm.le.trans g2) _) (by positivity)) (by positivity))
          (f3.trans (mul_le_mul_of_nonneg_left e3 c3))
          (div_nonneg (pow_nonneg (hm.le.trans g3) _) (by positivity)) (by positivity)
    _ = _ := by
        rw [ht']
        have : Real.exp (k * ((k + c + j) * M) / m) * Real.exp (c * ((k + c + j) * M) / m) *
            Real.exp (j * ((k + c + j) * M) / m) = Real.exp ((k + c + j) ^ 2 * M / m) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp
        rw [← this]; ring

/-- The requirements of the points of `S ∪ C ∪ P` (the book's `ι`). -/
noncomputable def iota (q : ℝ) (k c j : ℕ) : ℝ :=
  (1 - q ^ c) ^ k * (1 - q ^ j) ^ k * (1 - q ^ c) ^ c * ((1 - q ^ k) * (1 - q ^ c) * (1 - q ^ j)) ^
      j

lemma piG_eq (q : ℝ) (n k c j : ℕ) :
    piG q n k c j = q ^ (k ^ 2 + c * (k + j)) * iota q k c j * e0 q k c j ^ (n - (k + c + j)) := by
  unfold piG reqVal iota e0
  simp only
  generalize 1 - q ^ k = K
  generalize 1 - q ^ c = A
  generalize 1 - q ^ j = B
  ring

/-- `T3 e₀^{2t} ι² = π² (Γ_A E_A + Γ_B E_B + Γ_C E_C)`. -/
lemma T3_mul (p : ℝ) {n k c j : ℕ} (l1 l2 l3 : ℕ) (θ θ' : ℝ) (hnt : 2 * (k + c + j) ≤ n) :
    T3 p n k c j l1 l2 l3 θ θ' * (e0 (1 - p) k c j ^ (2 * (k + c + j)) * iota (1 - p) k c j ^ 2) =
      piG (1 - p) n k c j ^ 2 *
        ((1 + 16 * (1 - p) ^ (2 * min k (min c j)) * (1 - p)⁻¹ ^ l3 / e0 (1 - p) k c j ^ 2) ^ n *
            E3 n k c j ((1 - p)⁻¹ ^ l1) ((1 - p)⁻¹ ^ l1) ((1 - p)⁻¹ ^ l2) 1 +
          (θ' ^ l3)⁻¹ * (1 + 16 * (1 - p) ^ min k (min c j) / e0 (1 - p) k c j ^ 2) ^ n *
            E3 n k c j ((1 - p)⁻¹ ^ l1 * θ') ((1 - p)⁻¹ ^ l1 * θ') ((1 - p)⁻¹ ^ l2 * θ') θ' +
          (θ ^ l2)⁻¹ * (1 + 16 * (1 - p) ^ min k (min c j) / e0 (1 - p) k c j ^ 2) ^ n *
            E3 n k c j ((1 - p)⁻¹ ^ l1) ((1 - p)⁻¹ ^ l1 * θ) ((1 - p)⁻¹ ^ c) 1) := by
  rw [piG_eq]
  unfold T3
  have h : 2 * (n - 2 * (k + c + j)) + 2 * (k + c + j) = 2 * (n - (k + c + j)) := by omega
  have e : e0 (1 - p) k c j ^ (2 * (n - 2 * (k + c + j))) * e0 (1 - p) k c j ^ (2 * (k + c + j)) =
      (e0 (1 - p) k c j ^ (n - (k + c + j))) ^ 2 := by
    rw [← pow_add, h, ← pow_mul, mul_comm]
  have e2 : (1 - p) ^ (2 * (k ^ 2 + c * (k + j))) = ((1 - p) ^ (k ^ 2 + c * (k + j))) ^ 2 := by
    rw [← pow_mul, mul_comm]
  rw [e2]
  linear_combination (((1 - p) ^ (k ^ 2 + c * (k + j))) ^ 2 * iota (1 - p) k c j ^ 2 *
    ((1 + 16 * (1 - p) ^ (2 * min k (min c j)) * (1 - p)⁻¹ ^ l3 / e0 (1 - p) k c j ^ 2) ^ n *
            E3 n k c j ((1 - p)⁻¹ ^ l1) ((1 - p)⁻¹ ^ l1) ((1 - p)⁻¹ ^ l2) 1 +
          (θ' ^ l3)⁻¹ * (1 + 16 * (1 - p) ^ min k (min c j) / e0 (1 - p) k c j ^ 2) ^ n *
            E3 n k c j ((1 - p)⁻¹ ^ l1 * θ') ((1 - p)⁻¹ ^ l1 * θ') ((1 - p)⁻¹ ^ l2 * θ') θ' +
          (θ ^ l2)⁻¹ * (1 + 16 * (1 - p) ^ min k (min c j) / e0 (1 - p) k c j ^ 2) ^ n *
            E3 n k c j ((1 - p)⁻¹ ^ l1) ((1 - p)⁻¹ ^ l1 * θ) ((1 - p)⁻¹ ^ c) 1)) * e

/-! ## The analysis at `p = 1/2` for given sizes -/

/-- The facts about the sizes and parameters that the analysis uses. -/
structure Facts (n k c j l1 l2 l3 : ℕ) (L : ℝ) : Prop where
  hL : 16 ≤ L
  hn : (n : ℝ) = (2 : ℝ) ^ L
  hk : 1 ≤ k
  hkc : k ≤ c
  hkj : k ≤ j
  ht : ((k + c + j : ℕ) : ℝ) ≤ 3 * L + 3
  hnt : 2 * (k + c + j) ≤ n
  ak : (1 / 2 : ℝ) ^ k ≤ 3 * L / n
  ac : (1 / 2 : ℝ) ^ c ≤ 3 * L / n
  aj : (1 / 2 : ℝ) ^ j ≤ 3 * L / n
  c2 : (2 : ℝ) ^ c ≤ 3 * n / L
  l12 : l1 ≤ l2
  l1le : (l1 : ℝ) ≤ L / 3
  l1ge : L / 3 - 1 ≤ l1
  l2le : (l2 : ℝ) ≤ L / 2
  l2ge : L / 2 - 1 ≤ l2
  l3le : (l3 : ℝ) ≤ L / 4
  l3ge : L / 4 - 1 ≤ l3
  l1c : (2 : ℝ) ^ (2 * l1) ≤ 3 * n / L
  eps : 24 * L ≤ n
  hkL : (k : ℝ) ≤ L
  k2 : (2 : ℝ) ^ k ≤ n / L
  hc1 : (c : ℝ) ≤ L + 1
  big : 2 * (3 * L + 3) ^ 2 ≤ n
  hsmall : hR3 L ≤ 1 / 2
  kge : L / 2 ≤ k

lemma two_pow_nat_le {m : ℕ} {x : ℝ} (h : (m : ℝ) ≤ x) : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ x := by
  rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

lemma two_pow_nat_ge {m : ℕ} {x : ℝ} (h : x ≤ (m : ℝ)) : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ m := by
  rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

section facts

variable {n k c j l1 l2 l3 : ℕ} {L : ℝ} (F : Facts n k c j l1 l2 l3 L)
include F

lemma Facts.npos : (0 : ℝ) < n := by rw [F.hn]; positivity

lemma Facts.L1 : 1 ≤ L := by linarith [F.hL]

lemma Facts.eps0 : 3 * L / n ≤ 1 / 8 := by
  have := F.npos; rw [div_le_iff₀ this]; linarith [F.eps]

lemma Facts.div_n (x : ℝ) : (2 : ℝ) ^ x / n = (2 : ℝ) ^ (x - L) := by
  rw [F.hn, Real.rpow_sub (by norm_num)]

lemma Facts.min_eq : min k (min c j) = k := by
  have := F.hkc; have := F.hkj; omega

lemma Facts.one_sub_ge : (1 - 3 * L / n ≤ 1 - (1 / 2 : ℝ) ^ k) ∧
    (1 - 3 * L / n ≤ 1 - (1 / 2 : ℝ) ^ c) ∧ (1 - 3 * L / n ≤ 1 - (1 / 2 : ℝ) ^ j) ∧
    0 ≤ 1 - 3 * L / n := by
  have := F.ak; have := F.ac; have := F.aj; have := F.eps0
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma Facts.e0_ge : (1 - 3 * L / n) ^ 4 ≤ e0 (1 / 2) k c j := by
  obtain ⟨h1, h2, h3, h0⟩ := F.one_sub_ge
  unfold e0
  have e : (1 - 3 * L / n) ^ 4 = (1 - 3 * L / n) * (1 - 3 * L / n) ^ 2 * (1 - 3 * L / n) := by
    ring
  rw [e]
  exact mul_le_mul (mul_le_mul h1 (pow_le_pow_left₀ h0 h2 2) (by positivity) (h0.trans h1)) h3
    h0 (mul_nonneg (h0.trans h1) (sq_nonneg _))

lemma Facts.e0_half : 1 / 2 ≤ e0 (1 / 2) k c j := by
  have h0 := F.eps0
  have h1 := one_sub_pow_ge (x := 3 * L / n) (by linarith) 4
  have := F.e0_ge
  push_cast at h1
  linarith

lemma Facts.e0_pos : 0 < e0 (1 / 2) k c j := by linarith [F.e0_half]

omit F in
lemma Facts.e0_le : e0 (1 / 2) k c j ≤ 1 := e0_le_one (by norm_num) (by norm_num) k c j

/-- `e₀^{2t} ι² ≥ 1 - h(L)`. -/
lemma Facts.e0_iota_ge : 1 - hR3 L ≤
    e0 (1 / 2) k c j ^ (2 * (k + c + j)) * iota (1 / 2) k c j ^ 2 := by
  have h0 := F.eps0
  have hε : 0 ≤ 3 * L / n := by have := F.npos; have := F.L1; positivity
  set ε := 3 * L / n
  have hb : 0 ≤ 1 - ε := by linarith
  have hb1 : 1 - ε ≤ 1 := by linarith
  have hι : (1 - ε) ^ (2 * k + c + 3 * j) ≤ iota (1 / 2) k c j := by
    obtain ⟨h1, h2, h3, -⟩ := F.one_sub_ge
    unfold iota
    have e : (1 - ε) ^ (2 * k + c + 3 * j) =
        (1 - ε) ^ k * (1 - ε) ^ k * (1 - ε) ^ c * ((1 - ε) * (1 - ε) * (1 - ε)) ^ j := by
      rw [show 2 * k + c + 3 * j = k + k + c + 3 * j by ring, pow_add, pow_add, pow_add,
        show (1 - ε) * (1 - ε) * (1 - ε) = (1 - ε) ^ 3 by ring, ← pow_mul]
    rw [e]
    have g1 := pow_le_pow_left₀ hb h1 k
    have g2 := pow_le_pow_left₀ hb h2 k
    have g2' := pow_le_pow_left₀ hb h2 c
    have g3 := pow_le_pow_left₀ hb h3 k
    have p3 : (1 - ε) * (1 - ε) * (1 - ε) ≤
        (1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2) ^ c) * (1 - (1 / 2) ^ j) :=
      mul_le_mul (mul_le_mul h1 h2 hb (hb.trans h1)) h3 hb
        (mul_nonneg (hb.trans h1) (hb.trans h2))
    have n1 := hb.trans h1
    have n2 := hb.trans h2
    have n3 := hb.trans h3
    have g4 := pow_le_pow_left₀ (by positivity) p3 j
    exact mul_le_mul (mul_le_mul (mul_le_mul g2 g3 (pow_nonneg hb _) (pow_nonneg n2 _)) g2'
      (pow_nonneg hb _) (mul_nonneg (pow_nonneg n2 _) (pow_nonneg n3 _))) g4
      (pow_nonneg (by positivity) _)
      (mul_nonneg (mul_nonneg (pow_nonneg n2 _) (pow_nonneg n3 _)) (pow_nonneg n2 _))
  have h1 : (1 - ε) ^ (14 * (k + c + j)) ≤
      e0 (1 / 2) k c j ^ (2 * (k + c + j)) * iota (1 / 2) k c j ^ 2 := by
    have hE := F.e0_ge
    have hE0 : 0 ≤ (1 - ε) ^ 4 := pow_nonneg hb 4
    calc (1 - ε) ^ (14 * (k + c + j))
        ≤ (1 - ε) ^ (4 * (2 * (k + c + j)) + 2 * (2 * k + c + 3 * j)) :=
          pow_le_pow_of_le_one hb hb1 (by omega)
      _ = ((1 - ε) ^ 4) ^ (2 * (k + c + j)) * ((1 - ε) ^ (2 * k + c + 3 * j)) ^ 2 := by
          rw [pow_add, pow_mul (1 - ε) 4, pow_mul' (1 - ε) 2]
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ hE0 hE _) (pow_le_pow_left₀ (pow_nonneg hb _) hι 2)
          (by positivity) (pow_nonneg (hE0.trans hE) _)
  have h2 := one_sub_pow_ge (x := ε) (by linarith) (14 * (k + c + j))
  have h3 : ((14 * (k + c + j) : ℕ) : ℝ) * ε ≤ hR3 L := by
    unfold hR3
    have hεe : ε = 3 * L * (2 : ℝ) ^ (-L) := by
      simp only [ε]; rw [F.hn, Real.rpow_neg (by norm_num)]; ring
    rw [← hεe]
    have := F.ht
    push_cast at this ⊢
    have : 0 ≤ ε := hε
    nlinarith
  linarith

lemma Facts.nt_ge : (n : ℝ) / 2 ≤ ((n - (k + c + j) : ℕ) : ℝ) := by
  have := F.hnt
  have h : (n : ℝ) ≤ 2 * ((n - (k + c + j) : ℕ) : ℝ) := by
    have : n ≤ 2 * (n - (k + c + j)) := by omega
    exact_mod_cast this
  linarith

lemma Facts.t_sq : ((k + c + j : ℕ) : ℝ) ^ 2 ≤ (3 * L + 3) ^ 2 :=
  pow_le_pow_left₀ (by positivity) F.ht 2

/-- `t² M/(n-t) ≤ 2 (3L+3)² M / n`. -/
lemma Facts.t_sq_div {M : ℝ} (hM : 0 ≤ M) :
    ((k + c + j : ℕ) : ℝ) ^ 2 * M / ((n - (k + c + j) : ℕ) : ℝ) ≤ 2 * (3 * L + 3) ^ 2 * M / n := by
  have hn := F.npos
  have h1 := F.nt_ge
  have h2 : 0 < ((n - (k + c + j) : ℕ) : ℝ) := by linarith
  rw [div_le_div_iff₀ h2 hn]
  have := F.t_sq
  have h3 : 0 ≤ ((k + c + j : ℕ) : ℝ) ^ 2 * M := by positivity
  nlinarith [mul_le_mul_of_nonneg_right this hM]

/-- `(1 + 16 q^k / e₀²)^n ≤ e^{192 L}` (the `D_b` factor). -/
lemma Facts.Gb : (1 + 16 * (1 / 2 : ℝ) ^ min k (min c j) / e0 (1 / 2) k c j ^ 2) ^ n ≤
    Real.exp (192 * L) := by
  rw [F.min_eq]
  have he := F.e0_half
  have hn := F.npos
  have hx : 0 ≤ 16 * (1 / 2 : ℝ) ^ k / e0 (1 / 2) k c j ^ 2 := by positivity
  refine (one_add_pow_le_exp hx n).trans (Real.exp_le_exp.2 ?_)
  have h1 : 16 * (1 / 2 : ℝ) ^ k / e0 (1 / 2) k c j ^ 2 ≤ 16 * (3 * L / n) * 4 := by
    rw [div_le_iff₀ (by positivity)]
    have := F.ak
    have h4 : 1 ≤ 4 * e0 (1 / 2) k c j ^ 2 := by nlinarith
    have h5 : 0 ≤ 16 * (3 * L / n) := by have := F.L1; positivity
    nlinarith
  calc (n : ℝ) * (16 * (1 / 2 : ℝ) ^ k / e0 (1 / 2) k c j ^ 2) ≤ n * (16 * (3 * L / n) * 4) :=
        mul_le_mul_of_nonneg_left h1 hn.le
    _ = 192 * L := by field_simp; ring

/-- The term `A`. -/
lemma Facts.SA :
    (1 + 16 * (1 / 2 : ℝ) ^ (2 * min k (min c j)) * 2 ^ l3 / e0 (1 / 2) k c j ^ 2) ^ n *
        E3 n k c j (2 ^ l1) (2 ^ l1) (2 ^ l2) 1 ≤
      (n.choose k * (n - k).choose c * (n - k - c).choose j : ℝ) *
        (Real.exp (576 * L ^ 2 * (2 : ℝ) ^ (-(3 / 4 * L))) *
          Real.exp (2 * (3 * L + 3) ^ 2 * (2 : ℝ) ^ (-(1 / 2 * L)))) := by
  rw [F.min_eq]
  have he := F.e0_half
  have hn := F.npos
  have hL := F.L1
  have ht : k + c + j < n := by have := F.hnt; have := F.hk; omega
  have hl12 : (2 : ℝ) ^ l1 ≤ 2 ^ l2 := pow_le_pow_right₀ (by norm_num) F.l12
  have hE := E3_le ht (a := 2 ^ l1) (b := 2 ^ l1) (d := 2 ^ l2) (y := 1) (M := 2 ^ l2)
    (by positivity) (by positivity) (by positivity) zero_le_one hl12 hl12 le_rfl
    (one_le_pow₀ (by norm_num))
  have hx : 0 ≤ 16 * (1 / 2 : ℝ) ^ (2 * k) * 2 ^ l3 / e0 (1 / 2) k c j ^ 2 := by positivity
  have hΓ : (1 + 16 * (1 / 2 : ℝ) ^ (2 * k) * 2 ^ l3 / e0 (1 / 2) k c j ^ 2) ^ n ≤
      Real.exp (576 * L ^ 2 * (2 : ℝ) ^ (-(3 / 4 * L))) := by
    refine (one_add_pow_le_exp hx n).trans (Real.exp_le_exp.2 ?_)
    have h3 : (2 : ℝ) ^ l3 ≤ 2 ^ (L / 4) := two_pow_nat_le F.l3le
    have hk2 : (1 / 2 : ℝ) ^ (2 * k) ≤ (3 * L / n) ^ 2 := by
      rw [pow_mul']; exact pow_le_pow_left₀ (by positivity) F.ak 2
    have h4 : 1 ≤ 4 * e0 (1 / 2) k c j ^ 2 := by nlinarith
    have h1 : 16 * (1 / 2 : ℝ) ^ (2 * k) * 2 ^ l3 / e0 (1 / 2) k c j ^ 2 ≤
        16 * (3 * L / n) ^ 2 * 2 ^ (L / 4) * 4 := by
      rw [div_le_iff₀ (by positivity)]
      have : 16 * (1 / 2 : ℝ) ^ (2 * k) * 2 ^ l3 ≤ 16 * (3 * L / n) ^ 2 * 2 ^ (L / 4) := by
        gcongr
      have h5 : 0 ≤ 16 * (3 * L / n) ^ 2 * (2 : ℝ) ^ (L / 4) := by positivity
      nlinarith
    calc (n : ℝ) * (16 * (1 / 2 : ℝ) ^ (2 * k) * 2 ^ l3 / e0 (1 / 2) k c j ^ 2)
        ≤ n * (16 * (3 * L / n) ^ 2 * 2 ^ (L / 4) * 4) := mul_le_mul_of_nonneg_left h1 hn.le
      _ = 576 * L ^ 2 * ((2 : ℝ) ^ (L / 4) / n) := by field_simp; ring
      _ = _ := by rw [F.div_n]; congr 2; ring
  have hE' : Real.exp (((k + c + j : ℕ) : ℝ) ^ 2 * 2 ^ l2 / ((n - (k + c + j) : ℕ) : ℝ)) ≤
      Real.exp (2 * (3 * L + 3) ^ 2 * (2 : ℝ) ^ (-(1 / 2 * L))) := by
    refine Real.exp_le_exp.2 ((F.t_sq_div (by positivity)).trans ?_)
    have h2 : (2 : ℝ) ^ l2 ≤ 2 ^ (L / 2) := two_pow_nat_le F.l2le
    calc 2 * (3 * L + 3) ^ 2 * (2 : ℝ) ^ l2 / n ≤ 2 * (3 * L + 3) ^ 2 * ((2 : ℝ) ^ (L / 2) / n) :=
        by
          rw [mul_div_assoc]; gcongr
      _ = _ := by rw [F.div_n]; congr 2; ring
  have hCN : (0 : ℝ) ≤ n.choose k * (n - k).choose c * (n - k - c).choose j := by positivity
  calc _ ≤ Real.exp (576 * L ^ 2 * (2 : ℝ) ^ (-(3 / 4 * L))) *
        ((n.choose k * (n - k).choose c * (n - k - c).choose j : ℝ) *
          Real.exp (((k + c + j : ℕ) : ℝ) ^ 2 * 2 ^ l2 / ((n - (k + c + j) : ℕ) : ℝ))) :=
        mul_le_mul hΓ hE (by unfold E3 wsum; positivity) (by positivity)
    _ ≤ Real.exp (576 * L ^ 2 * (2 : ℝ) ^ (-(3 / 4 * L))) *
        ((n.choose k * (n - k).choose c * (n - k - c).choose j : ℝ) *
          Real.exp (2 * (3 * L + 3) ^ 2 * (2 : ℝ) ^ (-(1 / 2 * L)))) := by gcongr
    _ = _ := by ring

omit F in
lemma inv_two_pow_le {m : ℕ} {x : ℝ} (h : x ≤ m) : ((2 : ℝ) ^ m)⁻¹ ≤ (2 : ℝ) ^ (-x) := by
  rw [Real.rpow_neg (by norm_num)]
  exact inv_anti₀ (by positivity) (two_pow_nat_ge h)

/-- The term `B`. -/
lemma Facts.SB :
    (((2 : ℝ) ^ l3) ^ l3)⁻¹ *
        (1 + 16 * (1 / 2 : ℝ) ^ min k (min c j) / e0 (1 / 2) k c j ^ 2) ^ n *
        E3 n k c j (2 ^ l1 * 2 ^ l3) (2 ^ l1 * 2 ^ l3) (2 ^ l2 * 2 ^ l3) (2 ^ l3) ≤
      (n.choose k * (n - k).choose c * (n - k - c).choose j : ℝ) *
        ((2 : ℝ) ^ (-(L / 4 - 1) ^ 2) * Real.exp (192 * L) *
          Real.exp (2 * (3 * L + 3) ^ 2 * (2 : ℝ) ^ (-(1 / 4 * L)))) := by
  have hn := F.npos
  have hL := F.L1
  have ht : k + c + j < n := by have := F.hnt; have := F.hk; omega
  have hl12 : (2 : ℝ) ^ l1 ≤ 2 ^ l2 := pow_le_pow_right₀ (by norm_num) F.l12
  have h2l2 : (1 : ℝ) ≤ 2 ^ l2 := one_le_pow₀ (by norm_num)
  have h3 : (0 : ℝ) < 2 ^ l3 := by positivity
  have hE := E3_le ht (a := 2 ^ l1 * 2 ^ l3) (b := 2 ^ l1 * 2 ^ l3) (d := 2 ^ l2 * 2 ^ l3)
    (y := 2 ^ l3) (M := 2 ^ l2 * 2 ^ l3) (by positivity) (by positivity) (by positivity)
    (by positivity) (by gcongr) (by gcongr) le_rfl (le_mul_of_one_le_left h3.le h2l2)
  have hpow : ((2 : ℝ) ^ l3) ^ l3 = 2 ^ (l3 * l3) := by rw [← pow_mul]
  have hinv : (((2 : ℝ) ^ l3) ^ l3)⁻¹ ≤ (2 : ℝ) ^ (-(L / 4 - 1) ^ 2) := by
    rw [hpow]
    refine inv_two_pow_le ?_
    have := F.l3ge
    push_cast
    have h0 : 0 ≤ L / 4 - 1 := by linarith [F.hL]
    nlinarith
  have hE' : Real.exp (((k + c + j : ℕ) : ℝ) ^ 2 * (2 ^ l2 * 2 ^ l3) /
      ((n - (k + c + j) : ℕ) : ℝ)) ≤ Real.exp (2 * (3 * L + 3) ^ 2 * (2 : ℝ) ^ (-(1 / 4 * L))) := by
    refine Real.exp_le_exp.2 ((F.t_sq_div (by positivity)).trans ?_)
    have h2 : (2 : ℝ) ^ l2 * 2 ^ l3 ≤ 2 ^ (L / 2) * 2 ^ (L / 4) :=
      mul_le_mul (two_pow_nat_le F.l2le) (two_pow_nat_le F.l3le) (by positivity) (by positivity)
    calc 2 * (3 * L + 3) ^ 2 * ((2 : ℝ) ^ l2 * 2 ^ l3) / n ≤
          2 * (3 * L + 3) ^ 2 * ((2 : ℝ) ^ (L / 2) * 2 ^ (L / 4) / n) := by
          rw [mul_div_assoc]; gcongr
      _ = _ := by
          rw [← Real.rpow_add (by norm_num), F.div_n]; congr 2; ring
  have hCN : (0 : ℝ) ≤ n.choose k * (n - k).choose c * (n - k - c).choose j := by positivity
  calc _ ≤ (2 : ℝ) ^ (-(L / 4 - 1) ^ 2) * Real.exp (192 * L) *
        ((n.choose k * (n - k).choose c * (n - k - c).choose j : ℝ) *
          Real.exp (((k + c + j : ℕ) : ℝ) ^ 2 * (2 ^ l2 * 2 ^ l3) /
            ((n - (k + c + j) : ℕ) : ℝ))) :=
        mul_le_mul (mul_le_mul hinv F.Gb (by positivity) (by positivity)) hE
          (by unfold E3 wsum; positivity) (by positivity)
    _ ≤ (2 : ℝ) ^ (-(L / 4 - 1) ^ 2) * Real.exp (192 * L) *
        ((n.choose k * (n - k).choose c * (n - k - c).choose j : ℝ) *
          Real.exp (2 * (3 * L + 3) ^ 2 * (2 : ℝ) ^ (-(1 / 4 * L)))) := by gcongr
    _ = _ := by ring

/-- The term `C`. -/
lemma Facts.SC :
    (((2 : ℝ) ^ l1) ^ l2)⁻¹ *
        (1 + 16 * (1 / 2 : ℝ) ^ min k (min c j) / e0 (1 / 2) k c j ^ 2) ^ n *
        E3 n k c j (2 ^ l1) (2 ^ l1 * 2 ^ l1) (2 ^ c) 1 ≤
      (n.choose k * (n - k).choose c * (n - k - c).choose j : ℝ) *
        ((2 : ℝ) ^ (-((L / 3 - 1) * (L / 2 - 1))) * Real.exp (408 * L)) := by
  have hn := F.npos
  have hL := F.L1
  have ht : k + c + j < n := by have := F.hnt; have := F.hk; omega
  have hM1 : (1 : ℝ) ≤ 3 * n / L := by
    rw [le_div_iff₀ (by linarith)]; linarith [F.eps]
  have h11 : (2 : ℝ) ^ l1 * 2 ^ l1 ≤ 3 * n / L := by rw [← pow_add, ← two_mul]; exact F.l1c
  have h1 : (2 : ℝ) ^ l1 ≤ 3 * n / L :=
    le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))) h11
  have hE := E3_le ht (a := 2 ^ l1) (b := 2 ^ l1 * 2 ^ l1) (d := 2 ^ c) (y := 1)
    (M := 3 * n / L) (by positivity) (by positivity) (by positivity) zero_le_one h1 h11 F.c2 hM1
  have hpow : ((2 : ℝ) ^ l1) ^ l2 = 2 ^ (l1 * l2) := by rw [← pow_mul]
  have hinv : (((2 : ℝ) ^ l1) ^ l2)⁻¹ ≤ (2 : ℝ) ^ (-((L / 3 - 1) * (L / 2 - 1))) := by
    rw [hpow]
    refine inv_two_pow_le ?_
    have := F.l1ge; have := F.l2ge
    push_cast
    have h0 : 0 ≤ L / 3 - 1 := by linarith [F.hL]
    have h0' : 0 ≤ L / 2 - 1 := by linarith [F.hL]
    exact mul_le_mul (by linarith) (by linarith) h0' (by positivity)
  have hE' : Real.exp (((k + c + j : ℕ) : ℝ) ^ 2 * (3 * n / L) /
      ((n - (k + c + j) : ℕ) : ℝ)) ≤ Real.exp (216 * L) := by
    refine Real.exp_le_exp.2 ((F.t_sq_div (by positivity)).trans ?_)
    have e : 2 * (3 * L + 3) ^ 2 * (3 * n / L) / n = 6 * (3 * L + 3) ^ 2 / L := by
      field_simp; ring
    rw [e, div_le_iff₀ (by linarith)]
    nlinarith
  calc _ ≤ (2 : ℝ) ^ (-((L / 3 - 1) * (L / 2 - 1))) * Real.exp (192 * L) *
        ((n.choose k * (n - k).choose c * (n - k - c).choose j : ℝ) *
          Real.exp (((k + c + j : ℕ) : ℝ) ^ 2 * (3 * n / L) / ((n - (k + c + j) : ℕ) : ℝ))) :=
        mul_le_mul (mul_le_mul hinv F.Gb (by positivity) (by positivity)) hE
          (by unfold E3 wsum; positivity) (by positivity)
    _ ≤ (2 : ℝ) ^ (-((L / 3 - 1) * (L / 2 - 1))) * Real.exp (192 * L) *
        ((n.choose k * (n - k).choose c * (n - k - c).choose j : ℝ) * Real.exp (216 * L)) := by
        gcongr
    _ = _ := by
        rw [show (408 : ℝ) * L = 192 * L + 216 * L by ring, Real.exp_add]; ring

/-- **The R3 term at `p = 1/2`**: `T₃ (1 - h(L)) ≤ C(n,k) N π² g(L)`. -/
lemma Facts.T3_le :
    T3 (1 / 2) n k c j l1 l2 l3 (2 ^ l1) (2 ^ l3) * (1 - hR3 L) ≤
      (n.choose k * (n - k).choose c * (n - k - c).choose j : ℝ) *
        piG (1 - 1 / 2) n k c j ^ 2 * gR3 L := by
  have hT0 : 0 ≤ T3 (1 / 2) n k c j l1 l2 l3 (2 ^ l1) (2 ^ l3) := by
    unfold T3 E3 wsum; have := F.e0_pos; norm_num; positivity
  have h1 := F.e0_iota_ge
  have hm := T3_mul (1 / 2) (n := n) (k := k) (c := c) (j := j) l1 l2 l3 (2 ^ l1) (2 ^ l3) F.hnt
  have hZ : ((1 : ℝ) - 1 / 2)⁻¹ = 2 := by norm_num
  have hq : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hZ] at hm
  simp only [hq] at hm h1 ⊢
  have hS := add_le_add (add_le_add F.SA F.SB) F.SC
  calc T3 (1 / 2) n k c j l1 l2 l3 (2 ^ l1) (2 ^ l3) * (1 - hR3 L)
      ≤ T3 (1 / 2) n k c j l1 l2 l3 (2 ^ l1) (2 ^ l3) *
          (e0 (1 / 2) k c j ^ (2 * (k + c + j)) * iota (1 / 2) k c j ^ 2) :=
        mul_le_mul_of_nonneg_left h1 hT0
    _ = _ := hm
    _ ≤ piG (1 / 2) n k c j ^ 2 * ((n.choose k * (n - k).choose c * (n - k - c).choose j : ℝ) *
          gR3 L) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        refine hS.trans (le_of_eq ?_)
        unfold gR3; ring
    _ = _ := by ring

lemma Facts.iota_half : 1 / 2 ≤ iota (1 / 2) k c j := by
  have h1 := F.e0_iota_ge
  have h2 := F.hsmall
  have he0 : e0 (1 / 2) k c j ^ (2 * (k + c + j)) ≤ 1 :=
    pow_le_one₀ F.e0_pos.le (e0_le_one (by norm_num) (by norm_num) k c j)
  have hι0 : 0 ≤ iota (1 / 2) k c j := by
    obtain ⟨h1, h2, h3, h0⟩ := F.one_sub_ge
    unfold iota
    have := h0.trans h1; have := h0.trans h2; have := h0.trans h3
    positivity
  have : 1 / 4 ≤ iota (1 / 2) k c j ^ 2 := by
    have := mul_le_mul_of_nonneg_right he0 (sq_nonneg (iota (1 / 2) k c j))
    linarith
  nlinarith

/-- `x^k/k! ≤ e^x`, used for `C(n,k) 2^{-k²} ≤ e^U ≤ e^{3L}`. -/
lemma Facts.V_le : (n.choose k : ℝ) * (1 / 2) ^ (k ^ 2) ≤ Real.exp (3 * L) := by
  have hn := F.npos
  have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k n
  have h2 : (1 / 2 : ℝ) ^ (k ^ 2) = ((1 / 2) ^ k) ^ k := by rw [← pow_mul, sq]
  have h3 : (n : ℝ) * (1 / 2) ^ k ≤ 3 * L := by
    have := F.ak; rw [le_div_iff₀ hn] at this; linarith
  calc (n.choose k : ℝ) * (1 / 2) ^ (k ^ 2) ≤ (n : ℝ) ^ k / k.factorial * ((1 / 2) ^ k) ^ k := by
        rw [h2]; gcongr
    _ = ((n : ℝ) * (1 / 2) ^ k) ^ k / k.factorial := by rw [mul_pow]; ring
    _ ≤ (3 * L) ^ k / k.factorial := by gcongr
    _ ≤ Real.exp (3 * L) := Real.pow_div_factorial_le_exp (3 * L) (by linarith [F.L1]) k

/-- `cnt(m) 2^{-(k²-m²)} ≤ (k n 2^{-2k} 2^d)^d` with `d = k - m`. -/
lemma Facts.X_le {d : ℕ} (hd : d ≤ k) :
    (k.choose (k - d) * (n - k).choose (k - (k - d)) : ℝ) * (1 / 2) ^ (k ^ 2 - (k - d) ^ 2) ≤
      ((L + 1) * (9 * L ^ 2 / n) * 2 ^ d) ^ d := by
  have hn := F.npos
  have e1 : k - (k - d) = d := by omega
  have e2 : k ^ 2 - (k - d) ^ 2 = 2 * k * d - d * d := by
    zify [hd, Nat.pow_le_pow_left (Nat.sub_le k d) 2, (by nlinarith : d * d ≤ 2 * k * d)]
    ring
  rw [e1, Nat.choose_symm hd, e2]
  have hc1 : (k.choose d : ℝ) ≤ (k : ℝ) ^ d := by exact_mod_cast Nat.choose_le_pow k d
  have hc2 : ((n - k).choose d : ℝ) ≤ (n : ℝ) ^ d := by
    have : (n - k).choose d ≤ n ^ d :=
      (Nat.choose_le_pow (n - k) d).trans (Nat.pow_le_pow_left (Nat.sub_le n k) d)
    exact_mod_cast this
  have hq : (1 / 2 : ℝ) ^ (2 * k * d - d * d) = ((1 / 2) ^ k) ^ (2 * d) * 2 ^ (d * d) := by
    have h : 2 * k * d - d * d + d * d = k * (2 * d) := by
      have : d * d ≤ 2 * k * d := by nlinarith
      rw [Nat.sub_add_cancel this]; ring
    have : (1 / 2 : ℝ) ^ (2 * k * d - d * d) * (1 / 2) ^ (d * d) = ((1 / 2) ^ k) ^ (2 * d) := by
      rw [← pow_add, h, pow_mul]
    have h3 : (1 / 2 : ℝ) ^ (d * d) * 2 ^ (d * d) = 1 := by rw [← mul_pow]; norm_num
    rw [← this, mul_assoc ((1 / 2 : ℝ) ^ (2 * k * d - d * d)), h3, mul_one]
  rw [hq]
  have hak : (1 / 2 : ℝ) ^ k ≤ 3 * L / n := F.ak
  have hk : (k : ℝ) ≤ L + 1 := by linarith [F.hkL]
  calc (k.choose d : ℝ) * ((n - k).choose d) * (((1 / 2) ^ k) ^ (2 * d) * 2 ^ (d * d))
      ≤ (k : ℝ) ^ d * (n : ℝ) ^ d * (((3 * L / n)) ^ (2 * d) * 2 ^ (d * d)) := by
        gcongr
    _ = ((k : ℝ) * (n * (3 * L / n) ^ 2) * 2 ^ d) ^ d := by
        rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm d d]; ring
    _ ≤ ((L + 1) * (9 * L ^ 2 / n) * 2 ^ d) ^ d := by
        have e : (n : ℝ) * (3 * L / n) ^ 2 = 9 * L ^ 2 / n := by field_simp; ring
        rw [e]; gcongr

/-- The expected number of good triples. -/
noncomputable def EWv (n k c j : ℕ) : ℝ :=
  (n.choose k * (n - k).choose c * (n - k - c).choose j : ℝ) * piG (1 / 2) n k c j

lemma Facts.inv_n : 1 / (n : ℝ) = (2 : ℝ) ^ (-L) := by
  rw [F.hn, Real.rpow_neg (by norm_num), one_div]

/-- **The book's Lemma 49 range**: for `d = k - m ∈ [1, ℓ₃]`. -/
lemma Facts.R1_term {d : ℕ} (hd : d ≤ l3) :
    (n.choose k : ℝ) * (k.choose (k - d) * (n - k).choose (k - (k - d))) *
        B1 (1 / 2) n k c j (k - d) ≤ EWv n k c j * (2 * Real.exp 1 * gam L ^ d) := by
  have hn := F.npos
  have hL := F.L1
  have hdL : (d : ℝ) ≤ L / 4 := (Nat.cast_le.2 hd).trans F.l3le
  have hdk : d ≤ k := by
    have := F.kge
    exact_mod_cast (by linarith : (d : ℝ) ≤ k)
  have hkd : k - (k - d) = d := by omega
  have ht : k + c + j < n := by have := F.hnt; have := F.hk; omega
  set m0 : ℝ := ((n - (k + c + j) : ℕ) : ℝ) with hm0
  have hm0n := F.nt_ge
  have hm0p : 0 < m0 := by linarith
  -- the factor `W_c`
  set w : ℝ := ((n - k : ℕ) : ℝ) + (d : ℝ) * 2 ^ k with hw
  have hwm : w - m0 = (c + j : ℝ) + d * 2 ^ k := by
    rw [hw, hm0]
    have : n - k = (n - (k + c + j)) + (c + j) := by omega
    rw [this]; push_cast; ring
  have hWc : w ^ c / c.factorial ≤ (n - k).choose c * Real.exp (1 + 4 * d) := by
    have h1 := pow_div_fact_le (n - k) c hm0p
      (by rw [hm0]; exact_mod_cast (by omega : n - (k + c + j) ≤ n - k + 1 - c))
      (show m0 ≤ w by rw [← sub_nonneg, hwm]; positivity)
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
    rw [hwm, div_le_iff₀ hm0p]
    have hc := F.hc1
    have hk2 := F.k2
    have hbig := F.big
    have hct : ((c + j : ℕ) : ℝ) ≤ 3 * L + 3 := by
      have := F.ht; push_cast at this ⊢; linarith
    have e1 : (c : ℝ) * (c + j) ≤ (3 * L + 3) ^ 2 := by
      have : (c : ℝ) ≤ 3 * L + 3 := by push_cast at hct; linarith
      push_cast at hct; nlinarith
    have e2 : (c : ℝ) * (d * 2 ^ k) ≤ (L + 1) * d * (n / L) := by
      have : (0 : ℝ) ≤ d := by positivity
      calc (c : ℝ) * (d * 2 ^ k) ≤ (L + 1) * (d * (n / L)) := by gcongr
        _ = _ := by ring
    have e3 : (L + 1) * d * (n / L) ≤ 2 * d * n := by
      rw [show (L + 1) * d * (n / L) = d * n * ((L + 1) / L) by ring]
      have : (L + 1) / L ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      have : (0 : ℝ) ≤ d * n := by positivity
      nlinarith
    have e4 : (3 * L + 3) ^ 2 ≤ m0 := by linarith
    have e5 : 2 * d * n ≤ 4 * d * m0 := by
      have : (0 : ℝ) ≤ d := by positivity
      nlinarith
    nlinarith
  -- the factor `X`
  have hX := F.X_le hdk
  -- the pieces of `π`
  have hι := F.iota_half
  have he := F.e0_half
  have he0 := F.e0_pos
  have hed : (1 / 2 : ℝ) ^ d ≤ e0 (1 / 2) k c j ^ d := pow_le_pow_left₀ (by norm_num) he d
  have hpow : (2 : ℝ) ^ d ≤ 2 ^ (L / 4) := two_pow_nat_le hdL
  -- unfold
  have hq : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hZ : ((1 : ℝ) - 1 / 2)⁻¹ = 2 := by norm_num
  unfold B1 EWv
  rw [hZ, hq, hkd, piG_eq]
  have hexp1 : (1 / 2 : ℝ) ^ (2 * k ^ 2 - (k - d) ^ 2) =
      (1 / 2) ^ (k ^ 2) * (1 / 2) ^ (k ^ 2 - (k - d) ^ 2) := by
    have : (k - d) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left (Nat.sub_le k d) 2
    rw [← pow_add]; congr 1; omega
  have hdn : d ≤ n - (k + c + j) := by have := F.hnt; omega
  have hexp2 : e0 (1 / 2) k c j ^ (n - (k + c + j)) =
      e0 (1 / 2) k c j ^ (n - (k + c + j) - d) * e0 (1 / 2) k c j ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hdn]
  rw [hexp1, hexp2, pow_add]
  rw [hkd] at hX
  set X := (k.choose (k - d) * (n - k).choose d : ℝ) * (1 / 2) ^ (k ^ 2 - (k - d) ^ 2) with hXdef
  have hX0 : 0 ≤ X := by positivity
  have hW0 : 0 ≤ w ^ c / c.factorial := by
    have : 0 ≤ w := by rw [hw]; positivity
    positivity
  have key : X * (w ^ c / c.factorial) ≤
      (n - k).choose c * (iota (1 / 2) k c j * e0 (1 / 2) k c j ^ d *
        (2 * Real.exp 1 * gam L ^ d)) := by
    have hg : ((L + 1) * (9 * L ^ 2 / n) * 2 ^ d) ^ d * Real.exp (1 + 4 * d) ≤
        iota (1 / 2) k c j * e0 (1 / 2) k c j ^ d * (2 * Real.exp 1 * gam L ^ d) := by
      have e1 : Real.exp (1 + 4 * d) = Real.exp 1 * (Real.exp 4) ^ d := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]; ring_nf
      have e2 : (1 / 2 : ℝ) * (1 / 2) ^ d * (2 * Real.exp 1 * gam L ^ d) =
          Real.exp 1 * (Real.exp 4 * ((L + 1) * (9 * L ^ 2 * (2 : ℝ) ^ (-L)) *
            (2 : ℝ) ^ (L / 4))) ^ d := by
        unfold gam
        set G := (L + 1) * (9 * L ^ 2 * (2 : ℝ) ^ (-L)) * (2 : ℝ) ^ (L / 4)
        have h2 : (1 / 2 : ℝ) ^ d * 2 ^ d = 1 := by rw [← mul_pow]; norm_num
        rw [mul_pow, mul_pow (2 : ℝ), mul_pow (Real.exp 4)]
        linear_combination (Real.exp 1 * (Real.exp 4 ^ d * G ^ d)) * h2
      have e3 : ((L + 1) * (9 * L ^ 2 / n) * 2 ^ d) ^ d * (Real.exp 1 * (Real.exp 4) ^ d) ≤
          Real.exp 1 * (Real.exp 4 * ((L + 1) * (9 * L ^ 2 * (2 : ℝ) ^ (-L)) *
            (2 : ℝ) ^ (L / 4))) ^ d := by
        rw [show 9 * L ^ 2 / (n : ℝ) = 9 * L ^ 2 * (2 : ℝ) ^ (-L) by
          rw [← F.inv_n]; ring]
        rw [mul_comm, mul_assoc, ← mul_pow]
        gcongr
      have e4 : (1 / 2 : ℝ) * (1 / 2) ^ d * (2 * Real.exp 1 * gam L ^ d) ≤
          iota (1 / 2) k c j * e0 (1 / 2) k c j ^ d * (2 * Real.exp 1 * gam L ^ d) := by
        have : 0 ≤ 2 * Real.exp 1 * gam L ^ d := by unfold gam; positivity
        gcongr
      rw [e1]; linarith
    calc X * (w ^ c / c.factorial) ≤ ((L + 1) * (9 * L ^ 2 / n) * 2 ^ d) ^ d *
          ((n - k).choose c * Real.exp (1 + 4 * d)) := mul_le_mul hX hWc hW0 (by positivity)
      _ = (n - k).choose c * (((L + 1) * (9 * L ^ 2 / n) * 2 ^ d) ^ d * Real.exp (1 + 4 * d)) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg (by positivity)
  have hA : (0 : ℝ) ≤ n.choose k * ((n - k - c).choose j) * (1 / 2) ^ (k ^ 2) *
      (1 / 2) ^ (c * (k + j)) * e0 (1 / 2) k c j ^ (n - (k + c + j) - d) := by positivity
  calc _ = (n.choose k * ((n - k - c).choose j) * (1 / 2) ^ (k ^ 2) *
          (1 / 2) ^ (c * (k + j)) * e0 (1 / 2) k c j ^ (n - (k + c + j) - d)) *
          (X * (w ^ c / c.factorial)) := by rw [hXdef, hw]; ring
    _ ≤ (n.choose k * ((n - k - c).choose j) * (1 / 2) ^ (k ^ 2) *
          (1 / 2) ^ (c * (k + j)) * e0 (1 / 2) k c j ^ (n - (k + c + j) - d)) *
          ((n - k).choose c * (iota (1 / 2) k c j * e0 (1 / 2) k c j ^ d *
            (2 * Real.exp 1 * gam L ^ d))) := mul_le_mul_of_nonneg_left key hA
    _ = _ := by ring

/-- The middle range, by `B_i ≤ 1`: for `d = k - m` with `m > ℓ₁`. -/
lemma Facts.R2_term {d : ℕ} (hdk : d ≤ k) (hd : l1 < k - d) :
    (n.choose k : ℝ) * (k.choose (k - d) * (n - k).choose (k - (k - d))) *
        (1 / 2 : ℝ) ^ (2 * k ^ 2 - (k - d) ^ 2) ≤ Real.exp (3 * L) * bet L ^ d := by
  have hn := F.npos
  have hL := F.L1
  have hX := F.X_le hdk
  have hexp1 : (1 / 2 : ℝ) ^ (2 * k ^ 2 - (k - d) ^ 2) =
      (1 / 2) ^ (k ^ 2) * (1 / 2) ^ (k ^ 2 - (k - d) ^ 2) := by
    have : (k - d) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left (Nat.sub_le k d) 2
    rw [← pow_add]; congr 1; omega
  have hd2 : (d : ℝ) ≤ 2 * L / 3 + 1 := by
    have h1 : d + l1 < k := by omega
    have h2 : ((d + l1 : ℕ) : ℝ) < k := by exact_mod_cast h1
    push_cast at h2
    have := F.l1ge; have := F.hkL
    linarith
  have hb : ((L + 1) * (9 * L ^ 2 / n) * 2 ^ d) ^ d ≤ bet L ^ d := by
    unfold bet
    rw [show 9 * L ^ 2 / (n : ℝ) = 9 * L ^ 2 * (2 : ℝ) ^ (-L) by rw [← F.inv_n]; ring]
    gcongr
    exact two_pow_nat_le hd2
  have hV := F.V_le
  calc (n.choose k : ℝ) * (k.choose (k - d) * (n - k).choose (k - (k - d))) *
        (1 / 2 : ℝ) ^ (2 * k ^ 2 - (k - d) ^ 2)
      = ((n.choose k : ℝ) * (1 / 2) ^ (k ^ 2)) *
        ((k.choose (k - d) * (n - k).choose (k - (k - d)) : ℝ) *
          (1 / 2) ^ (k ^ 2 - (k - d) ^ 2)) := by rw [hexp1]; ring
    _ ≤ Real.exp (3 * L) * bet L ^ d :=
        mul_le_mul hV (hX.trans hb) (by positivity) (by positivity)

/-- **The pairs with `|S ∩ S'| > ℓ₁`, summed.** -/
lemma Facts.R12_le (hg : gam L ≤ 1) (hb : bet L ≤ 1) :
    (n.choose k : ℝ) * ∑ m ∈ (Finset.range (k + 1)).filter (fun m => l1 < m),
      (k.choose m * (n - k).choose (k - m) : ℝ) * Fm (1 / 2) n k c j m ≤
    EWv n k c j * (1 + (k + 1) * (2 * Real.exp 1 * gam L)) +
      (k + 1) * (Real.exp (3 * L) * bet L ^ l3) := by
  have hq : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hEW0 : 0 ≤ EWv n k c j := by
    unfold EWv; have := piG_nonneg (q := 1 / 2) (by norm_num) (by norm_num) n k c j; positivity
  have hg0 : 0 ≤ gam L := by unfold gam; have := F.L1; positivity
  have hb0 : 0 ≤ bet L := by unfold bet; have := F.L1; positivity
  set R := (Finset.range (k + 1)).filter (fun m => l1 < m)
  have hterm : ∀ m ∈ R, (n.choose k : ℝ) * ((k.choose m * (n - k).choose (k - m) : ℝ) *
      Fm (1 / 2) n k c j m) ≤ (if m = k then EWv n k c j else 0) +
        (EWv n k c j * (2 * Real.exp 1 * gam L) + Real.exp (3 * L) * bet L ^ l3) := by
    intro m hm
    simp only [R, Finset.mem_filter, Finset.mem_range] at hm
    have hmk : m ≤ k := by omega
    unfold Fm
    by_cases hmk' : m = k
    · subst hmk'
      simp only [ite_true, Nat.choose_self, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one,
        one_mul, hq]
      have : (n.choose m : ℝ) * (((n - m).choose c * (n - m - c).choose j : ℝ) *
          piG (1 / 2) n m c j) = EWv n m c j := by unfold EWv; ring
      rw [this]
      have : 0 ≤ EWv n m c j * (2 * Real.exp 1 * gam L) + Real.exp (3 * L) * bet L ^ l3 := by
        positivity
      linarith
    · simp only [hmk', ite_false, zero_add]
      obtain ⟨d, rfl⟩ : ∃ d, m = k - d := ⟨k - m, by omega⟩
      have hd1 : 1 ≤ d := by omega
      have hdk : d ≤ k := by omega
      by_cases hdl : d ≤ l3
      · -- Lemma 49
        have h1 := F.R1_term hdl
        have h2 : (n.choose k : ℝ) * ((k.choose (k - d) * (n - k).choose (k - (k - d)) : ℝ) *
            min (B1 (1 / 2) n k c j (k - d)) ((1 - 1 / 2) ^ (2 * k ^ 2 - (k - d) ^ 2))) ≤
            (n.choose k : ℝ) * (k.choose (k - d) * (n - k).choose (k - (k - d))) *
              B1 (1 / 2) n k c j (k - d) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        have h3 : gam L ^ d ≤ gam L := by
          calc gam L ^ d ≤ gam L ^ 1 := pow_le_pow_of_le_one hg0 hg hd1
            _ = gam L := pow_one _
        have h4 : EWv n k c j * (2 * Real.exp 1 * gam L ^ d) ≤
            EWv n k c j * (2 * Real.exp 1 * gam L) := by gcongr
        have : 0 ≤ Real.exp (3 * L) * bet L ^ l3 := by positivity
        linarith
      · -- `B_i ≤ 1`
        push Not at hdl
        have h1 := F.R2_term (d := d) hdk (by omega)
        have h2 : (n.choose k : ℝ) * ((k.choose (k - d) * (n - k).choose (k - (k - d)) : ℝ) *
            min (B1 (1 / 2) n k c j (k - d)) ((1 - 1 / 2) ^ (2 * k ^ 2 - (k - d) ^ 2))) ≤
            (n.choose k : ℝ) * (k.choose (k - d) * (n - k).choose (k - (k - d))) *
              (1 / 2 : ℝ) ^ (2 * k ^ 2 - (k - d) ^ 2) := by
          rw [← mul_assoc, hq]
          exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        have h3 : bet L ^ d ≤ bet L ^ l3 := pow_le_pow_of_le_one hb0 hb hdl.le
        have h4 : Real.exp (3 * L) * bet L ^ d ≤ Real.exp (3 * L) * bet L ^ l3 := by gcongr
        have : 0 ≤ EWv n k c j * (2 * Real.exp 1 * gam L) := by positivity
        linarith
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const]
  have hR : R.card ≤ k + 1 := by
    calc R.card ≤ (Finset.range (k + 1)).card := Finset.card_filter_le _ _
      _ = k + 1 := Finset.card_range _
  have h1 : ∑ m ∈ R, (if m = k then EWv n k c j else 0) ≤ EWv n k c j := by
    rw [Finset.sum_ite_eq']
    split_ifs <;> linarith
  have h2 : (R.card : ℝ) ≤ k + 1 := by exact_mod_cast hR
  have h3 : 0 ≤ EWv n k c j * (2 * Real.exp 1 * gam L) + Real.exp (3 * L) * bet L ^ l3 := by
    positivity
  calc ∑ m ∈ R, (if m = k then EWv n k c j else 0) +
        R.card • (EWv n k c j * (2 * Real.exp 1 * gam L) + Real.exp (3 * L) * bet L ^ l3)
      ≤ EWv n k c j + (k + 1) *
          (EWv n k c j * (2 * Real.exp 1 * gam L) + Real.exp (3 * L) * bet L ^ l3) := by
        rw [nsmul_eq_mul]; gcongr
    _ = _ := by ring

lemma Facts.deg_le :
    (n : ℝ) * n.choose (k + c + j) * (1 - 1 / 2) ^ (n - (k + c + j)) ≤ degB L := by
  have hn := F.npos
  have ht := F.ht
  have hnt := F.hnt
  set t := k + c + j
  have h1 : (n.choose t : ℝ) ≤ (n : ℝ) ^ t := by exact_mod_cast Nat.choose_le_pow n t
  have h2 : (n : ℝ) * n.choose t ≤ (n : ℝ) ^ ((t : ℝ) + 1) := by
    rw [Real.rpow_add hn, Real.rpow_one, Real.rpow_natCast, mul_comm]
    exact mul_le_mul_of_nonneg_right h1 hn.le
  have h3 : ((1 : ℝ) - 1 / 2) ^ (n - t) = (2 : ℝ) ^ ((t : ℝ) - n) := by
    rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, inv_pow, ← Real.rpow_natCast,
      ← Real.rpow_neg (by norm_num), Nat.cast_sub (by omega)]
    ring_nf
  rw [h3]
  have h4 : (n : ℝ) ^ ((t : ℝ) + 1) = (2 : ℝ) ^ (L * ((t : ℝ) + 1)) := by
    rw [F.hn, ← Real.rpow_mul (by norm_num)]
  calc (n : ℝ) * n.choose t * (2 : ℝ) ^ ((t : ℝ) - n)
      ≤ (2 : ℝ) ^ (L * ((t : ℝ) + 1)) * (2 : ℝ) ^ ((t : ℝ) - n) := by
        rw [← h4]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (2 : ℝ) ^ (L * ((t : ℝ) + 1) + ((t : ℝ) - n)) := by rw [Real.rpow_add (by norm_num)]
    _ ≤ degB L := by
        unfold degB
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [← F.hn]
        have hL := F.L1
        have : (t : ℝ) ≤ 3 * L + 3 := ht
        nlinarith

/-- **The bound at `p = 1/2`** in terms of `g, h, γ, β` and `E W`. -/
lemma Facts.bound_le (hg : gam L ≤ 1) (hb : bet L ≤ 1) (hEW : 0 < EWv n k c j) :
    EW2 (1 / 2) n k c j l1 l2 l3 (2 ^ l1) (2 ^ l3) /
        ((n.choose k * (n - k).choose c * (n - k - c).choose j : ℝ) *
          piG (1 - 1 / 2) n k c j) ^ 2 - 1 +
      n * n.choose (k + c + j) * (1 - 1 / 2) ^ (n - (k + c + j)) ≤
    gR3 L / (1 - hR3 L) - 1 + (1 + (L + 2) * (2 * Real.exp 1 * gam L)) / EWv n k c j +
      (L + 2) * (Real.exp (3 * L) * bet L ^ l3) / EWv n k c j ^ 2 + degB L := by
  have hq : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hdeg := F.deg_le
  have hT := F.T3_le
  have hR := F.R12_le hg hb
  rw [hq] at hT hdeg ⊢
  have hh : 0 < 1 - hR3 L := by linarith [F.hsmall]
  have hk : (k : ℝ) + 1 ≤ L + 2 := by linarith [F.hkL]
  set CN := (n.choose k * (n - k).choose c * (n - k - c).choose j : ℝ) with hCN
  set pv := piG (1 / 2) n k c j
  have hEWe : EWv n k c j = CN * pv := rfl
  have hCNpv : 0 < CN * pv := hEWe ▸ hEW
  have hg0 : 0 ≤ gam L := by unfold gam; have := F.L1; positivity
  have hb0 : 0 ≤ bet L := by unfold bet; have := F.L1; positivity
  have hpv : 0 < pv := piG_pos (by norm_num) (by norm_num) n F.hk (F.hk.trans F.hkc)
    (F.hk.trans F.hkj)
  have hCN0 : 0 < CN := by
    have := hCNpv; rw [mul_comm] at this; exact pos_of_mul_pos_right this hpv.le
  -- split `EW2`
  set Sm := ∑ m ∈ (Finset.range (k + 1)).filter (fun m => l1 < m),
    (k.choose m * (n - k).choose (k - m) : ℝ) * Fm (1 / 2) n k c j m
  have hsplit : EW2 (1 / 2) n k c j l1 l2 l3 (2 ^ l1) (2 ^ l3) / (CN * pv) ^ 2 =
      T3 (1 / 2) n k c j l1 l2 l3 (2 ^ l1) (2 ^ l3) / (CN * pv ^ 2) +
      (n.choose k : ℝ) * Sm / (CN * pv) ^ 2 := by
    have e : EW2 (1 / 2) n k c j l1 l2 l3 (2 ^ l1) (2 ^ l3) =
        CN * T3 (1 / 2) n k c j l1 l2 l3 (2 ^ l1) (2 ^ l3) + (n.choose k : ℝ) * Sm := by
      unfold EW2; rw [hCN]; ring
    rw [e, add_div]
    congr 1
    field_simp
  rw [hsplit]
  have e1 : T3 (1 / 2) n k c j l1 l2 l3 (2 ^ l1) (2 ^ l3) / (CN * pv ^ 2) ≤ gR3 L / (1 - hR3 L) :=
      by
    rw [div_le_div_iff₀ (by positivity) hh]
    calc T3 (1 / 2) n k c j l1 l2 l3 (2 ^ l1) (2 ^ l3) * (1 - hR3 L) ≤ CN * pv ^ 2 * gR3 L := hT
      _ = gR3 L * (CN * pv ^ 2) := by ring
  have e2 : (n.choose k : ℝ) * Sm / (CN * pv) ^ 2 ≤
      (1 + (L + 2) * (2 * Real.exp 1 * gam L)) / EWv n k c j +
        (L + 2) * (Real.exp (3 * L) * bet L ^ l3) / EWv n k c j ^ 2 := by
    rw [← hEWe, div_le_iff₀ (by positivity)]
    calc _ ≤ EWv n k c j * (1 + (k + 1) * (2 * Real.exp 1 * gam L)) +
          (k + 1) * (Real.exp (3 * L) * bet L ^ l3) := hR
      _ ≤ EWv n k c j * (1 + (L + 2) * (2 * Real.exp 1 * gam L)) +
          (L + 2) * (Real.exp (3 * L) * bet L ^ l3) := by gcongr
      _ = _ := by field_simp
  linarith

end facts

/-! ## The book's sizes at `p = 1/2` -/

/-- `L = log₂ n`. -/
noncomputable def LL (n : ℕ) : ℝ := Real.logb 2 n

/-- `k`: the smallest integer with `n 2^{-k} ≤ 2√2 L`, i.e. `⌈L - log₂ L - 3/2⌉`. -/
noncomputable def kk (n : ℕ) : ℕ := ⌈LL n - Real.logb 2 (LL n) - 3 / 2⌉₊

/-- `c`: the smallest integer with `n 2^{-c} ≤ L/√2`, i.e. `⌈L - log₂ L + 1/2⌉`. -/
noncomputable def cc (n : ℕ) : ℕ := ⌈LL n - Real.logb 2 (LL n) + 1 / 2⌉₊

/-- `j = ⌈L⌉`. -/
noncomputable def jj (n : ℕ) : ℕ := ⌈LL n⌉₊

/-- The thresholds `ℓ₁ = ⌊L/3⌋`, `ℓ₂ = ⌊L/2⌋`, `ℓ₃ = ⌊L/4⌋`. -/
noncomputable def ll1 (n : ℕ) : ℕ := ⌊LL n / 3⌋₊
noncomputable def ll2 (n : ℕ) : ℕ := ⌊LL n / 2⌋₊
noncomputable def ll3 (n : ℕ) : ℕ := ⌊LL n / 4⌋₊

lemma tendsto_LL : Tendsto LL atTop atTop :=
  (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

lemma two_rpow_three_halves : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 3 := by
  have h0 : 0 ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) := by positivity
  have h1 : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  nlinarith

lemma half_pow_eq (m : ℕ) : (1 / 2 : ℝ) ^ m = (2 : ℝ) ^ (-(m : ℝ)) := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]

/-- The real-variable facts, eventually. -/
lemma ev_real : ∀ᶠ L : ℝ in atTop, 16 ≤ L ∧ Real.logb 2 L ≤ L / 8 ∧ 24 * L ≤ (2 : ℝ) ^ L ∧
    2 * (3 * L + 3) ^ 2 ≤ (2 : ℝ) ^ L ∧ L ≤ (2 : ℝ) ^ (L / 3) ∧ hR3 L ≤ 1 / 2 := by
  have hlog : ∀ᶠ L : ℝ in atTop, Real.log L ≤ Real.log 2 / 8 * L := by
    have := Real.isLittleO_log_id_atTop.def (c := Real.log 2 / 8) (by positivity)
    filter_upwards [this, eventually_ge_atTop (1 : ℝ)] with L hL hL1
    simp only [Real.norm_eq_abs, id] at hL
    rw [abs_of_nonneg (Real.log_nonneg hL1), abs_of_nonneg (by linarith)] at hL
    exact hL
  have e3 := ev_pow_le 1 (b := 1) (C := 1 / 24) one_pos (by norm_num)
  have e4a := ev_pow_le 2 (b := 1) (C := 1 / 100) one_pos (by norm_num)
  have e4b := ev_pow_le 1 (b := 1) (C := 1 / 100) one_pos (by norm_num)
  have e4c := ev_pow_le 0 (b := 1) (C := 1 / 100) one_pos (by norm_num)
  have e5 := ev_pow_le 1 (b := 1 / 3) (C := 1) (by norm_num) one_pos
  have e6 := tendsto_hR3.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hlog, e3, e4a, e4b, e4c, e5, e6, eventually_ge_atTop (16 : ℝ)] with
    L hl h3 h4a h4b h4c h5 h6 h16
  simp only [one_mul, pow_one, pow_zero] at h3 h4a h4b h4c h5
  refine ⟨h16, ?_, by linarith, by nlinarith, by
    rw [show L / 3 = 1 / 3 * L by ring]; linarith, h6⟩
  rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
  linarith

/-- **The book's sizes satisfy the facts**, for all large `n`. -/
theorem facts_eventually : ∀ᶠ n : ℕ in atTop,
    Facts n (kk n) (cc n) (jj n) (ll1 n) (ll2 n) (ll3 n) (LL n) := by
  filter_upwards [tendsto_LL.eventually ev_real, eventually_ge_atTop 1] with n hn hn1
  obtain ⟨h16, hy8, h24, hbig, hcube, hsm⟩ := hn
  set L := LL n with hLdef
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnL : (n : ℝ) = (2 : ℝ) ^ L := by
    rw [hLdef, LL, Real.rpow_logb (by norm_num) (by norm_num) hnpos]
  have hLpos : 0 < L := by linarith
  set y := Real.logb 2 L with hydef
  have h2y : (2 : ℝ) ^ y = L := Real.rpow_logb (by norm_num) (by norm_num) hLpos
  have hy1 : 1 ≤ y := by
    rw [hydef, Real.le_logb_iff_rpow_le (by norm_num) hLpos]; norm_num; linarith
  -- shifted powers of two
  have shift : ∀ z : ℝ, (2 : ℝ) ^ (L - y + z) = n * 2 ^ z / L := by
    intro z
    rw [Real.rpow_add (by norm_num), Real.rpow_sub (by norm_num), ← hnL, h2y]; ring
  have shiftn : ∀ z : ℝ, (2 : ℝ) ^ (-(L - y + z)) = L * 2 ^ (-z) / n := by
    intro z
    rw [Real.rpow_neg (by norm_num), shift, Real.rpow_neg (by norm_num)]
    field_simp
  set x := L - y - 3 / 2 with hxdef
  have hx0 : 0 < x := by linarith
  have hk : x ≤ kk n ∧ (kk n : ℝ) < x + 1 := ⟨Nat.le_ceil _, Nat.ceil_lt_add_one hx0.le⟩
  have hc : x + 2 ≤ cc n ∧ (cc n : ℝ) < x + 3 := by
    have e : L - y + 1 / 2 = x + 2 := by rw [hxdef]; ring
    have h1 := Nat.le_ceil (L - y + 1 / 2)
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ L - y + 1 / 2 by linarith)
    unfold cc; rw [← hLdef, ← hydef]
    constructor <;> linarith
  have hj : L ≤ jj n ∧ (jj n : ℝ) < L + 1 := ⟨Nat.le_ceil _, Nat.ceil_lt_add_one hLpos.le⟩
  have hl : ∀ r : ℝ, 0 < r → (⌊L / r⌋₊ : ℝ) ≤ L / r ∧ L / r - 1 ≤ ⌊L / r⌋₊ := fun r hr =>
    ⟨Nat.floor_le (by positivity), by linarith [Nat.lt_floor_add_one (L / r)]⟩
  obtain ⟨hl1a, hl1b⟩ := hl 3 (by norm_num)
  obtain ⟨hl2a, hl2b⟩ := hl 2 (by norm_num)
  obtain ⟨hl3a, hl3b⟩ := hl 4 (by norm_num)
  have hkk : kk n = ⌈x⌉₊ := rfl
  have hk1 : 1 ≤ kk n := by rw [hkk]; exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hx0).ne'
  have ht : ((kk n + cc n + jj n : ℕ) : ℝ) ≤ 3 * L + 3 := by
    push_cast; linarith [hk.2, hc.2, hj.2]
  refine
    { hL := h16
      hn := hnL
      hk := hk1
      hkc := by exact_mod_cast (show (kk n : ℝ) ≤ cc n by linarith [hk.2, hc.1]).trans' le_rfl
      hkj := by
        rw [hkk]; exact Nat.ceil_le.2 (by linarith [hj.1])
      ht := ht
      hnt := by
        have : (2 * (kk n + cc n + jj n) : ℝ) ≤ n := by
          rw [hnL]; nlinarith
        exact_mod_cast this
      ak := by
        rw [half_pow_eq]
        calc (2 : ℝ) ^ (-(kk n : ℝ)) ≤ 2 ^ (-(L - y + (-(3 / 2)))) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hk.1])
          _ = L * 2 ^ (3 / 2 : ℝ) / n := by rw [shiftn]; norm_num
          _ ≤ 3 * L / n := by
              apply div_le_div_of_nonneg_right _ hnpos.le
              nlinarith [two_rpow_three_halves]
      ac := by
        rw [half_pow_eq]
        calc (2 : ℝ) ^ (-(cc n : ℝ)) ≤ 2 ^ (-(L - y + 1 / 2)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hc.1])
          _ = L * 2 ^ (-(1 / 2 : ℝ)) / n := by rw [shiftn]
          _ ≤ 3 * L / n := by
              apply div_le_div_of_nonneg_right _ hnpos.le
              have : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
                Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
              nlinarith
      aj := by
        rw [half_pow_eq]
        calc (2 : ℝ) ^ (-(jj n : ℝ)) ≤ 2 ^ (-L) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hj.1])
          _ = 1 / n := by rw [Real.rpow_neg (by norm_num), ← hnL, one_div]
          _ ≤ 3 * L / n := by gcongr; linarith
      c2 := by
        calc (2 : ℝ) ^ (cc n) ≤ 2 ^ (L - y + 3 / 2) := two_pow_nat_le (by linarith [hc.2])
          _ = n * 2 ^ (3 / 2 : ℝ) / L := shift _
          _ ≤ 3 * n / L := by
              apply div_le_div_of_nonneg_right _ hLpos.le
              nlinarith [two_rpow_three_halves]
      l12 := Nat.floor_le_floor (by linarith)
      l1le := hl1a
      l1ge := hl1b
      l2le := hl2a
      l2ge := hl2b
      l3le := hl3a
      l3ge := hl3b
      l1c := by
        calc (2 : ℝ) ^ (2 * ll1 n) ≤ 2 ^ (2 * L / 3) := two_pow_nat_le (by
              push_cast; unfold ll1; rw [← hLdef]; linarith)
          _ ≤ 3 * n / L := by
              rw [le_div_iff₀ hLpos, hnL]
              have : (2 : ℝ) ^ L = 2 ^ (2 * L / 3) * 2 ^ (L / 3) := by
                rw [← Real.rpow_add (by norm_num)]; ring_nf
              rw [this]
              have : 0 < (2 : ℝ) ^ (2 * L / 3) := by positivity
              nlinarith
      eps := by rw [hnL]; exact h24
      hkL := by linarith [hk.2]
      k2 := by
        calc (2 : ℝ) ^ (kk n) ≤ 2 ^ (L - y + (-(1 / 2))) := two_pow_nat_le (by linarith [hk.2])
          _ = n * 2 ^ (-(1 / 2 : ℝ)) / L := shift _
          _ ≤ n / L := by
              apply div_le_div_of_nonneg_right _ hLpos.le
              have : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
                Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
              nlinarith
      hc1 := by linarith [hc.2]
      big := by rw [hnL]; exact hbig
      hsmall := hsm
      kge := by linarith [hk.1] }

/-! ## Theorem 45 -/

/-- Presence from an eventual upper bound that tends to `0`. -/
theorem present_of_bound_le {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (k c j l1 l2 l3 : ℕ → ℕ)
    (θ θ' : ℕ → ℝ) (r : ℕ → ℝ)
    (hpar : ∀ᶠ n in atTop, 1 ≤ k n ∧ 1 ≤ c n ∧ 1 ≤ j n ∧ k n + c n + j n < n ∧
      1 ≤ θ n ∧ 1 ≤ θ' n)
    (hle : ∀ᶠ n in atTop, bound p k c j l1 l2 l3 θ θ' n ≤ r n)
    (hr : Tendsto r atTop (𝓝 0)) : Present p frame215 := by
  unfold Present
  have hle' : ∀ᶠ n in atTop, 1 - r n ≤
      prob p (fun E : Config n => MapsOnto (rel E) frame215) := by
    filter_upwards [hpar, hle] with n hn hb
    obtain ⟨hk, hc, hj, ht, hθ, hθ'⟩ := hn
    have := prob_not_maps_le (n := n) (l1 := l1 n) (l2 := l2 n) (l3 := l3 n) hp hp1 hθ hθ' hk hc
      hj ht
    unfold bound at hb; linarith
  have hlim1 : Tendsto (fun n => 1 - r n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim1 tendsto_const_nhds hle'
    (Eventually.of_forall fun n => prob_le_one hp.le hp1.le _)

/-- The numerator of the middle range tends to `0`. -/
lemma ev_mid_le : ∀ᶠ n : ℕ in atTop,
    0 ≤ (LL n + 2) * (Real.exp (3 * LL n) * bet (LL n) ^ ll3 n) ∧
    (LL n + 2) * (Real.exp (3 * LL n) * bet (LL n) ^ ll3 n) ≤
      Real.exp ((4 + Real.log 2 / 6) * LL n + 1 - Real.log 2 / 24 * LL n ^ 2) := by
  filter_upwards [facts_eventually, tendsto_LL.eventually ev_bet_le] with n F hb
  set L := LL n
  have hL := F.L1
  have hb0 : 0 ≤ bet L := by unfold bet; positivity
  have hl3 := F.l3ge
  refine ⟨by positivity, ?_⟩
  have h1 : bet L ^ ll3 n ≤ ((2 : ℝ) ^ (-(L / 6))) ^ ll3 n := pow_le_pow_left₀ hb0 hb _
  have h2 : ((2 : ℝ) ^ (-(L / 6))) ^ ll3 n ≤ (2 : ℝ) ^ (-(L / 6) * (L / 4 - 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : 0 ≤ L / 6 := by positivity
    nlinarith
  have h3 : L + 2 ≤ Real.exp (L + 1) := by linarith [Real.add_one_le_exp (L + 1)]
  calc (L + 2) * (Real.exp (3 * L) * bet L ^ ll3 n)
      ≤ Real.exp (L + 1) * (Real.exp (3 * L) * (2 : ℝ) ^ (-(L / 6) * (L / 4 - 1))) := by
        gcongr; exact h1.trans h2
    _ = _ := by
        rw [two_rpow_eq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- **Theorem 45, from Lemma 46.** At `p = 1/2` with the book's sizes
`k = ⌈L - log₂ L - 3/2⌉`, `c = ⌈L - log₂ L + 1/2⌉`, `j = ⌈L⌉` (`L = log₂ n`): if the expected
number of good sets tends to infinity (the book's Lemma 46), frame 215 is present. -/
theorem S045_of_lemma46
    (h46 : Tendsto (fun n => EWv n (kk n) (cc n) (jj n)) atTop atTop) :
    Present (1 / 2) frame215 := by
  set r : ℕ → ℝ := fun n => gR3 (LL n) / (1 - hR3 (LL n)) - 1 +
    (1 + (LL n + 2) * (2 * Real.exp 1 * gam (LL n))) / EWv n (kk n) (cc n) (jj n) +
    (LL n + 2) * (Real.exp (3 * LL n) * bet (LL n) ^ ll3 n) / EWv n (kk n) (cc n) (jj n) ^ 2 +
    degB (LL n) with hrdef
  refine present_of_bound_le (by norm_num) (by norm_num) kk cc jj ll1 ll2 ll3
    (fun n => (2 : ℝ) ^ ll1 n) (fun n => (2 : ℝ) ^ ll3 n) r ?_ ?_ ?_
  · filter_upwards [facts_eventually] with n F
    exact ⟨F.hk, F.hk.trans F.hkc, F.hk.trans F.hkj, by have := F.hnt; have := F.hk; omega,
      one_le_pow₀ (by norm_num), one_le_pow₀ (by norm_num)⟩
  · have hg := (tendsto_gam.comp tendsto_LL).eventually (ge_mem_nhds one_pos)
    have hb := tendsto_LL.eventually (ev_bet_le.and (eventually_ge_atTop 0))
    have hE := h46.eventually (eventually_gt_atTop 0)
    filter_upwards [facts_eventually, hg, hb, hE] with n F hgn hbn hEn
    have hb1 : bet (LL n) ≤ 1 := hbn.1.trans
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith [hbn.2]))
    have := F.bound_le hgn hb1 hEn
    unfold bound
    simpa [hrdef] using this
  · have hA : Tendsto (fun n => gR3 (LL n) / (1 - hR3 (LL n))) atTop (𝓝 1) := by
      have := (tendsto_gR3.comp tendsto_LL).div
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_hR3.comp tendsto_LL)) (by norm_num)
      rw [sub_zero, div_one] at this
      exact this
    have hinv : Tendsto (fun n => (EWv n (kk n) (cc n) (jj n))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp h46
    have hinv2 : Tendsto (fun n => (EWv n (kk n) (cc n) (jj n) ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (h46.atTop_mul_atTop₀ h46 |>.congr fun n => by ring)
    have hB : Tendsto (fun n => (1 + (LL n + 2) * (2 * Real.exp 1 * gam (LL n))) /
        EWv n (kk n) (cc n) (jj n)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => 1 + (LL n + 2) * (2 * Real.exp 1 * gam (LL n))) atTop
          (𝓝 1) := by
        have := ((tendsto_L_gam.comp tendsto_LL).const_mul (2 * Real.exp 1)).const_add 1
        simp only [mul_zero, add_zero] at this
        exact this.congr fun n => by simp only [Function.comp]; ring
      have := h1.mul hinv
      rw [mul_zero] at this
      exact this.congr fun n => by rw [div_eq_mul_inv]
    have hC : Tendsto (fun n => (LL n + 2) * (Real.exp (3 * LL n) * bet (LL n) ^ ll3 n) /
        EWv n (kk n) (cc n) (jj n) ^ 2) atTop (𝓝 0) := by
      have hq := (tendsto_exp_quad (4 + Real.log 2 / 6) 1
        (by positivity : (0 : ℝ) < Real.log 2 / 24)).comp tendsto_LL
      have h1 : Tendsto (fun n => (LL n + 2) * (Real.exp (3 * LL n) * bet (LL n) ^ ll3 n))
          atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq
          (ev_mid_le.mono fun n h => h.1) (ev_mid_le.mono fun n h => h.2)
      have := h1.mul hinv2
      rw [mul_zero] at this
      exact this.congr fun n => by rw [div_eq_mul_inv]
    have hD : Tendsto (fun n => degB (LL n)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n => (2 : ℝ) ^ (-(LL n))) atTop (𝓝 0) := by
        have := (tendsto_pow_two_rpow 0 one_pos).comp tendsto_LL
        exact this.congr fun n => by simp
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
        (Eventually.of_forall fun n => by unfold degB; positivity)
        (tendsto_LL.eventually ev_degB_le)
    have := (((hA.sub_const 1).add hB).add hC).add hD
    simp only [sub_self, add_zero] at this
    exact this

/-! ## Lemma 46 -/

/-- The extra facts used for Lemma 46. -/
structure Facts46 (n k c j : ℕ) (L : ℝ) : Prop where
  hc : c = k + 2
  U1 : √2 * L ≤ n * (1 / 2 : ℝ) ^ k
  U2 : n * (1 / 2 : ℝ) ^ k ≤ 2 * √2 * L
  kx : L - Real.logb 2 L - 3 / 2 ≤ k
  jL : (j : ℝ) ≤ L + 1
  jL' : L ≤ j
  y0 : 0 ≤ Real.logb 2 L
  y8 : Real.logb 2 L ≤ L / 8
  sq : 72 * L ^ 2 ≤ n

section l46

variable {n k c j l1 l2 l3 : ℕ} {L : ℝ} (F : Facts n k c j l1 l2 l3 L) (G : Facts46 n k c j L)
include F G

/-- Step A: `E W ≥ (1/4) e^{-5} (kcj)^{-1} (eU/k)^k (eU/c)^c (eU/(4j))^j e^{-3U/2}`. -/
lemma EW_ge_P :
    (1 / 4) * Real.exp (-5) / (k * c * j) * (Real.exp 1 * (n * (1 / 2 : ℝ) ^ k) / k) ^ k *
      (Real.exp 1 * (n * (1 / 2 : ℝ) ^ k) / c) ^ c *
      (Real.exp 1 * (n * (1 / 2 : ℝ) ^ k) / (4 * j)) ^ j *
      Real.exp (-(3 / 2 * (n * (1 / 2 : ℝ) ^ k))) ≤ EWv n k c j := by
  have hn := F.npos
  have hL := F.L1
  have hk1 := F.hk
  have hc1 : 1 ≤ c := F.hk.trans F.hkc
  have hj1 : 1 ≤ j := F.hk.trans F.hkj
  have ht : k + c + j < n := by have := F.hnt; omega
  set q : ℝ := 1 / 2 with hq
  set U : ℝ := n * q ^ k with hU
  have hU0 : 0 < U := by positivity
  set m : ℝ := ((n - (k + c + j) : ℕ) : ℝ) with hm
  have hm0 : 0 < m := by rw [hm]; exact_mod_cast Nat.sub_pos_of_lt ht
  have hmn : m ≤ n := by rw [hm]; exact_mod_cast Nat.sub_le _ _
  -- binomials
  have b1 : m ^ k / k.factorial ≤ n.choose k := by
    rw [div_le_iff₀ (by positivity)]
    have := Nat.pow_sub_le_descFactorial n k
    rw [Nat.descFactorial_eq_factorial_mul_choose] at this
    calc m ^ k ≤ ((n + 1 - k : ℕ) : ℝ) ^ k :=
          pow_le_pow_left₀ hm0.le (by rw [hm]; exact_mod_cast (by omega)) k
      _ ≤ _ := by rw [mul_comm]; exact_mod_cast this
  have b2 : m ^ c / c.factorial ≤ (n - k).choose c := by
    rw [div_le_iff₀ (by positivity)]
    have := Nat.pow_sub_le_descFactorial (n - k) c
    rw [Nat.descFactorial_eq_factorial_mul_choose] at this
    calc m ^ c ≤ ((n - k + 1 - c : ℕ) : ℝ) ^ c :=
          pow_le_pow_left₀ hm0.le (by rw [hm]; exact_mod_cast (by omega)) c
      _ ≤ _ := by rw [mul_comm]; exact_mod_cast this
  have b3 : m ^ j / j.factorial ≤ (n - k - c).choose j := by
    rw [div_le_iff₀ (by positivity)]
    have := Nat.pow_sub_le_descFactorial (n - k - c) j
    rw [Nat.descFactorial_eq_factorial_mul_choose] at this
    calc m ^ j ≤ ((n - k - c + 1 - j : ℕ) : ℝ) ^ j :=
          pow_le_pow_left₀ hm0.le (by rw [hm]; exact_mod_cast (by omega)) j
      _ ≤ _ := by rw [mul_comm]; exact_mod_cast this
  -- `(m/n)^t ≥ 1/2`
  have hmt : (1 / 2 : ℝ) ≤ (m / n) ^ (k + c + j) := by
    have h1 : m / n = 1 - ((k + c + j : ℕ) : ℝ) / n := by
      rw [hm, Nat.cast_sub ht.le]; field_simp
    have h2 := one_sub_pow_ge (x := ((k + c + j : ℕ) : ℝ) / n)
      (by rw [div_le_one hn]; exact_mod_cast ht.le) (k + c + j)
    rw [h1]
    have h3 : ((k + c + j : ℕ) : ℝ) * (((k + c + j : ℕ) : ℝ) / n) ≤ 1 / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hn]
      have := F.ht; have := F.big
      have h4 : ((k + c + j : ℕ) : ℝ) * ((k + c + j : ℕ) : ℝ) ≤ (3 * L + 3) ^ 2 := by
        rw [← sq]; exact pow_le_pow_left₀ (by positivity) F.ht 2
      linarith
    linarith
  -- `q^c = q^k/4`
  have hqc : q ^ c = q ^ k / 4 := by rw [G.hc, pow_add]; norm_num; ring
  -- the `π` part
  have hpi := piG_eq q n k c j
  have hι := F.iota_half
  -- `e₀^{n-t} ≥ e^{-3U/2 - 2}`
  have he0 : Real.exp (-(3 / 2 * U) - 2) ≤ e0 q k c j ^ (n - (k + c + j)) := by
    have hea : q ^ k = U / n := by rw [hU]; field_simp
    have hd : q ^ j ≤ q ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) F.hkj
    have hb : q ^ c ≤ q ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) F.hkc
    have hdn : q ^ j ≤ 1 / n := by
      have := F.aj
      rw [hq, half_pow_eq]
      calc (2 : ℝ) ^ (-(j : ℝ)) ≤ 2 ^ (-L) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [G.jL'])
        _ = 1 / n := by rw [Real.rpow_neg (by norm_num), ← F.hn, one_div]
    have ha : q ^ k ≤ 3 * L / n := F.ak
    have ha8 : q ^ k ≤ 1 / 8 := ha.trans F.eps0
    have hpos : ∀ z : ℕ, 0 ≤ q ^ z := fun z => by positivity
    have l1 := log_one_sub_ge (x := q ^ k) (by linarith)
    have l2 := log_one_sub_ge (x := q ^ c) (by linarith)
    have l3 := log_one_sub_ge (x := q ^ j) (by linarith)
    have he0pos : 0 < e0 q k c j := F.e0_pos
    have hlog : Real.log (e0 q k c j) = Real.log (1 - q ^ k) + 2 * Real.log (1 - q ^ c) +
        Real.log (1 - q ^ j) := by
      unfold e0
      have a1 : 0 < 1 - q ^ k := by linarith
      have a2 : 0 < 1 - q ^ c := by linarith
      have a3 : 0 < 1 - q ^ j := by linarith
      rw [Real.log_mul (by positivity) a3.ne', Real.log_mul a1.ne' (by positivity),
        Real.log_pow]; push_cast; ring
    have hsq : (n : ℝ) * (q ^ k) ^ 2 ≤ 1 / 8 := by
      have h1 : (n : ℝ) * (q ^ k) ^ 2 ≤ n * (3 * L / n) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hpos k) ha 2) hn.le
      have h2 : (n : ℝ) * (3 * L / n) ^ 2 = 9 * L ^ 2 / n := by field_simp; norm_num
      have h3 : 9 * L ^ 2 / (n : ℝ) ≤ 1 / 8 := by
        rw [div_le_iff₀ hn]; linarith [G.sq]
      linarith
    have hnlog : -(3 / 2 * U) - 2 ≤ n * Real.log (e0 q k c j) := by
      rw [hlog]
      have hU' : (n : ℝ) * q ^ k = U := rfl
      have hc' : (n : ℝ) * q ^ c = U / 4 := by rw [hqc, ← hU']; ring
      have hj' : (n : ℝ) * q ^ j ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hdn hn.le; rwa [mul_one_div_cancel hn.ne'] at this
      have s1 : (n : ℝ) * (q ^ c) ^ 2 ≤ n * (q ^ k) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hpos c) hb 2) hn.le
      have s2 : (n : ℝ) * (q ^ j) ^ 2 ≤ n * (q ^ k) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hpos j) hd 2) hn.le
      nlinarith
    calc Real.exp (-(3 / 2 * U) - 2) ≤ Real.exp (n * Real.log (e0 q k c j)) :=
          Real.exp_le_exp.2 hnlog
      _ = e0 q k c j ^ n := by
          rw [← Real.log_pow, Real.exp_log (by positivity)]
      _ ≤ e0 q k c j ^ (n - (k + c + j)) :=
          pow_le_pow_of_le_one he0pos.le (e0_le_one (by rw [hq]; norm_num) (by rw [hq]; norm_num) k
              c j)
            (Nat.sub_le _ _)
  -- factorials
  have f1 := fact_le k hk1
  have f2 := fact_le c hc1
  have f3 := fact_le j hj1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hfac : (1 : ℝ) / (Real.exp 3 * (k * c * j) * ((k / Real.exp 1) ^ k * (c / Real.exp 1) ^ c *
      (j / Real.exp 1) ^ j)) ≤ 1 / (k.factorial * c.factorial * j.factorial) := by
    apply one_div_le_one_div_of_le (by positivity)
    calc (k.factorial : ℝ) * c.factorial * j.factorial ≤
        (Real.exp 1 * k * (k / Real.exp 1) ^ k) * (Real.exp 1 * c * (c / Real.exp 1) ^ c) *
          (Real.exp 1 * j * (j / Real.exp 1) ^ j) := by gcongr
      _ = _ := by
          rw [show Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 by
            rw [← Real.exp_add, ← Real.exp_add]; norm_num]
          ring
  -- assemble
  unfold EWv
  rw [hpi]
  have hpow : q ^ (k ^ 2 + c * (k + j)) = (q ^ k) ^ k * (q ^ k) ^ c * (q ^ c) ^ j := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  rw [hpow, hqc]
  have hmU : m * q ^ k = U * (m / n) := by rw [hU]; field_simp
  have key : (1 / 2 : ℝ) * (U ^ k * U ^ c * (U / 4) ^ j) / (k.factorial * c.factorial *
      j.factorial) ≤ n.choose k * (n - k).choose c * (n - k - c).choose j *
        ((q ^ k) ^ k * (q ^ k) ^ c * (q ^ k / 4) ^ j) := by
    have e1 : (n.choose k : ℝ) * (q ^ k) ^ k ≥ (m * q ^ k) ^ k / k.factorial := by
      rw [mul_pow, mul_div_right_comm]; exact mul_le_mul_of_nonneg_right b1 (by positivity)
    have e2 : ((n - k).choose c : ℝ) * (q ^ k) ^ c ≥ (m * q ^ k) ^ c / c.factorial := by
      rw [mul_pow, mul_div_right_comm]; exact mul_le_mul_of_nonneg_right b2 (by positivity)
    have e3 : ((n - k - c).choose j : ℝ) * (q ^ k / 4) ^ j ≥ (m * q ^ k / 4) ^ j / j.factorial := by
      rw [mul_div_assoc, mul_pow, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right b3 (by positivity)
    have e4 : (m * q ^ k) ^ k / k.factorial * ((m * q ^ k) ^ c / c.factorial) *
        ((m * q ^ k / 4) ^ j / j.factorial) =
        (m / n) ^ (k + c + j) * (U ^ k * U ^ c * (U / 4) ^ j) /
          (k.factorial * c.factorial * j.factorial) := by
      rw [hmU]; field_simp; ring
    calc (1 / 2 : ℝ) * (U ^ k * U ^ c * (U / 4) ^ j) / (k.factorial * c.factorial * j.factorial)
        ≤ (m / n) ^ (k + c + j) * (U ^ k * U ^ c * (U / 4) ^ j) /
          (k.factorial * c.factorial * j.factorial) := by gcongr
      _ = (m * q ^ k) ^ k / k.factorial * ((m * q ^ k) ^ c / c.factorial) *
          ((m * q ^ k / 4) ^ j / j.factorial) := e4.symm
      _ ≤ (n.choose k * (q ^ k) ^ k) * ((n - k).choose c * (q ^ k) ^ c) *
          ((n - k - c).choose j * (q ^ k / 4) ^ j) := by
          apply mul_le_mul (mul_le_mul e1 e2 (by positivity) (by positivity)) e3 (by positivity)
            (by positivity)
      _ = _ := by ring
  calc (1 / 4) * Real.exp (-5) / (k * c * j) * (Real.exp 1 * U / k) ^ k *
        (Real.exp 1 * U / c) ^ c * (Real.exp 1 * U / (4 * j)) ^ j * Real.exp (-(3 / 2 * U))
      = ((1 / 2 : ℝ) * (U ^ k * U ^ c * (U / 4) ^ j) *
          (1 / (Real.exp 3 * (k * c * j) * ((k / Real.exp 1) ^ k * (c / Real.exp 1) ^ c *
            (j / Real.exp 1) ^ j)))) * ((1 / 2) * Real.exp (-(3 / 2 * U) - 2)) := by
        have h1 : (Real.exp 1 * U / k) ^ k = U ^ k / (k / Real.exp 1) ^ k := by
          simp only [div_pow, mul_pow]; field_simp
        have h2 : (Real.exp 1 * U / c) ^ c = U ^ c / (c / Real.exp 1) ^ c := by
          simp only [div_pow, mul_pow]; field_simp
        have h3 : (Real.exp 1 * U / (4 * j)) ^ j = (U / 4) ^ j / (j / Real.exp 1) ^ j := by
          simp only [div_pow, mul_pow]; field_simp
        rw [h1, h2, h3, show Real.exp (-5) = Real.exp (-3) * Real.exp (-2) by
          rw [← Real.exp_add]; norm_num, Real.exp_sub, Real.exp_neg, Real.exp_neg]
        have hK : (k / Real.exp 1) ^ k ≠ 0 := by positivity
        have hC : (c / Real.exp 1) ^ c ≠ 0 := by positivity
        have hJ : (j / Real.exp 1) ^ j ≠ 0 := by positivity
        have he3 : Real.exp 3 ≠ 0 := by positivity
        generalize (k / Real.exp 1) ^ k = K at hK ⊢
        generalize (c / Real.exp 1) ^ c = C' at hC ⊢
        generalize (j / Real.exp 1) ^ j = J' at hJ ⊢
        field_simp
        norm_num
    _ ≤ ((1 / 2 : ℝ) * (U ^ k * U ^ c * (U / 4) ^ j) *
          (1 / (k.factorial * c.factorial * j.factorial))) *
          (iota q k c j * e0 q k c j ^ (n - (k + c + j))) := by
        have hA : 0 ≤ (1 / 2 : ℝ) * (U ^ k * U ^ c * (U / 4) ^ j) := by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left hfac hA)
          (mul_le_mul hι he0 (by positivity) (by linarith)) (by positivity)
          (mul_nonneg hA (by positivity))
    _ ≤ (n.choose k * (n - k).choose c * (n - k - c).choose j *
          ((q ^ k) ^ k * (q ^ k) ^ c * (q ^ k / 4) ^ j)) *
          (iota q k c j * e0 q k c j ^ (n - (k + c + j))) := by
        have hX : 0 ≤ iota q k c j * e0 q k c j ^ (n - (k + c + j)) := by
          have := F.e0_pos; have : (0 : ℝ) ≤ iota q k c j := by linarith
          positivity
        exact mul_le_mul_of_nonneg_right (by rw [mul_one_div]; exact key) hX
    _ = _ := by ring


/-- Step B: the exponent. `E W ≥ e^{0.49 L - 12 log(L+1) - 20}`. -/
lemma EW_ge_exp : Real.exp (0.49 * L - 12 * Real.log (L + 1) - 20) ≤ EWv n k c j := by
  refine le_trans ?_ (EW_ge_P F G)
  have hn := F.npos
  have hL := F.L1
  have hL16 := F.hL
  have hk0 : (0 : ℝ) < k := by exact_mod_cast F.hk
  have hc0 : (0 : ℝ) < c := by exact_mod_cast F.hk.trans F.hkc
  have hj0 : (0 : ℝ) < j := by exact_mod_cast F.hk.trans F.hkj
  set U : ℝ := n * (1 / 2 : ℝ) ^ k with hU
  have hs2 : (0 : ℝ) < √2 := by positivity
  have hU0 : 0 < U := by have := G.U1; positivity
  set γ := U / L with hγ
  have hγ1 : √2 ≤ γ := by rw [hγ, le_div_iff₀ (by linarith)]; exact G.U1
  have hγ2 : γ ≤ 2 * √2 := by rw [hγ, div_le_iff₀ (by linarith)]; linarith [G.U2]
  have hsq : √2 ≤ 1.41422 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsq' : 1.41421 ≤ √2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hlo := Real.log_two_gt_d9
  have hhi := Real.log_two_lt_d9
  have hγpos : 0 < γ := by linarith
  have hlogγ1 : Real.log 2 / 2 ≤ Real.log γ := by
    rw [← Real.log_sqrt (by norm_num)]; exact Real.log_le_log hs2 hγ1
  have hlogγ2 : Real.log γ ≤ 3 * Real.log 2 / 2 := by
    have : Real.log (2 * √2) = 3 * Real.log 2 / 2 := by
      rw [Real.log_mul (by norm_num) hs2.ne', Real.log_sqrt (by norm_num)]; ring
    rw [← this]; exact Real.log_le_log hγpos hγ2
  have hUL : Real.log U = Real.log γ + Real.log L := by
    rw [hγ, Real.log_div hU0.ne' (by linarith)]; ring
  have hlogL1 : Real.log (L + 1) ≤ Real.log L + 1 / L := by
    have e : L + 1 = L * (1 + 1 / L) := by field_simp
    have h2 := Real.log_le_sub_one_of_pos (x := 1 + 1 / L) (by positivity)
    rw [e, Real.log_mul (by linarith) (by positivity)]
    linarith
  have hlogL0 : Real.log L ≤ Real.log (L + 1) := Real.log_le_log (by linarith) (by linarith)
  set y := Real.logb 2 L with hy
  have hyl : y ≤ 1.45 * Real.log (L + 1) := by
    rw [hy, Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
    have : 0 ≤ Real.log L := Real.log_nonneg hL
    nlinarith
  set x := L - y - 3 / 2 with hx
  have hxk : x ≤ k := G.kx
  have hkL : (k : ℝ) ≤ L := F.hkL
  have hcL : (c : ℝ) ≤ L + 1 := F.hc1
  have hjL : (j : ℝ) ≤ L + 1 := G.jL
  have hc2 : (c : ℝ) = k + 2 := by rw [G.hc]; push_cast; ring
  have hx0 : 0 ≤ x := by have := G.y8; linarith
  have hxL : x ≤ L := by linarith [G.y0]
  -- the logarithms of the three bases
  have lk : 1 + Real.log γ ≤ Real.log (Real.exp 1 * U / k) := by
    rw [Real.log_div (x := Real.exp 1 * U) (y := k) (by positivity) hk0.ne',
      Real.log_mul (by positivity) hU0.ne',
      Real.log_exp, hUL]
    linarith [Real.log_le_log hk0 hkL]
  have lc : 1 + Real.log γ - 1 / L ≤ Real.log (Real.exp 1 * U / c) := by
    rw [Real.log_div (x := Real.exp 1 * U) (y := c) (by positivity) hc0.ne',
      Real.log_mul (by positivity) hU0.ne',
      Real.log_exp, hUL]
    linarith [Real.log_le_log hc0 hcL]
  have lj : 1 + Real.log γ - 2 * Real.log 2 - 1 / L ≤ Real.log (Real.exp 1 * U / (4 * j)) := by
    rw [Real.log_div (x := Real.exp 1 * U) (y := 4 * j) (by positivity) (by positivity),
      Real.log_mul (by positivity) hU0.ne', Real.log_exp, hUL, Real.log_mul (by norm_num) hj0.ne',
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_le_log hj0 hjL]
  have hL1 : 1 / L ≤ 1 / 16 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  -- the terms
  have tk : x * (1 + Real.log γ) ≤ k * Real.log (Real.exp 1 * U / k) := by
    have : 0 ≤ 1 + Real.log γ := by linarith
    calc x * (1 + Real.log γ) ≤ k * (1 + Real.log γ) := by gcongr
      _ ≤ _ := by gcongr
  have tc : x * (1 + Real.log γ) - 1 ≤ c * Real.log (Real.exp 1 * U / c) := by
    have h0 : 0 ≤ 1 + Real.log γ - 1 / L := by linarith
    have h1 : x * (1 + Real.log γ - 1 / L) ≤ c * (1 + Real.log γ - 1 / L) := by
      gcongr; linarith
    have h2 : x * (1 / L) ≤ 1 := by
      rw [mul_one_div, div_le_one (by linarith)]; exact hxL
    calc x * (1 + Real.log γ) - 1 ≤ x * (1 + Real.log γ - 1 / L) := by nlinarith
      _ ≤ c * (1 + Real.log γ - 1 / L) := h1
      _ ≤ _ := by gcongr
  set w := 1 + Real.log γ - 2 * Real.log 2 with hw
  have hw1 : -1 ≤ w := by rw [hw]; linarith
  have hw2 : w ≤ 1 := by rw [hw]; linarith
  have tj : L * w - 3 ≤ j * Real.log (Real.exp 1 * U / (4 * j)) := by
    have h1 : j * (w - 1 / L) ≤ j * Real.log (Real.exp 1 * U / (4 * j)) := by gcongr
    have h2 : (j : ℝ) * (1 / L) ≤ 2 := by
      rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
    have h3 : L * w - 1 ≤ j * w := by
      rcases le_or_gt 0 w with hw0 | hw0
      · have := mul_le_mul_of_nonneg_right G.jL' hw0; linarith
      · have := mul_le_mul_of_nonpos_right hjL hw0.le; linarith
    have h4 : (j : ℝ) * (w - 1 / L) = j * w - j * (1 / L) := by ring
    linarith
  have tlog : Real.log (k * c * j) ≤ 3 * Real.log (L + 1) := by
    rw [Real.log_mul (by positivity) hj0.ne', Real.log_mul hk0.ne' hc0.ne']
    have := Real.log_le_log hk0 (by linarith : (k : ℝ) ≤ L + 1)
    have := Real.log_le_log hc0 hcL
    have := Real.log_le_log hj0 hjL
    linarith
  have hphi := phi_ge hγ1 hγ2
  have hUγ : U = γ * L := by rw [hγ]; field_simp
  -- assemble
  have hQ : 0.49 * L - 12 * Real.log (L + 1) - 20 ≤
      Real.log (1 / 4) - 5 - Real.log (k * c * j) + k * Real.log (Real.exp 1 * U / k) +
        c * Real.log (Real.exp 1 * U / c) + j * Real.log (Real.exp 1 * U / (4 * j)) -
        3 / 2 * U := by
    have h4 : Real.log (1 / 4) ≥ -1.4 := by
      rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast
      linarith
    have hlg : 1 + Real.log γ ≤ 3 := by linarith
    have hlg0 : 0 ≤ 1 + Real.log γ := by linarith
    have hyy : 0 ≤ y := G.y0
    have e1 : L * (3 + 3 * Real.log γ - 2 * Real.log 2 - 3 / 2 * γ) =
        2 * L * (1 + Real.log γ) + L * w - 3 / 2 * U := by rw [hw, hUγ]; ring
    have e2 : 2 * x * (1 + Real.log γ) =
        2 * L * (1 + Real.log γ) - (2 * y + 3) * (1 + Real.log γ) := by
      rw [hx]; ring
    have p1 : L * 0.49 ≤ L * (3 + 3 * Real.log γ - 2 * Real.log 2 - 3 / 2 * γ) :=
      mul_le_mul_of_nonneg_left hphi (by linarith)
    have p2 : (2 * y + 3) * (1 + Real.log γ) ≤ (2 * y + 3) * 3 :=
      mul_le_mul_of_nonneg_left hlg (by linarith)
    have hl0 : 0 ≤ Real.log (L + 1) := Real.log_nonneg (by linarith)
    have tk' : 2 * x * (1 + Real.log γ) - 1 ≤ k * Real.log (Real.exp 1 * U / k) +
        c * Real.log (Real.exp 1 * U / c) := by linarith
    linarith
  have hexp : ∀ (r : ℕ) (A : ℝ), 0 < A → Real.exp (r * Real.log A) = A ^ r := fun r A hA => by
    rw [← Real.log_pow, Real.exp_log (pow_pos hA r)]
  calc Real.exp (0.49 * L - 12 * Real.log (L + 1) - 20)
      ≤ Real.exp (Real.log (1 / 4) - 5 - Real.log (k * c * j) + k * Real.log (Real.exp 1 * U / k) +
        c * Real.log (Real.exp 1 * U / c) + j * Real.log (Real.exp 1 * U / (4 * j)) -
        3 / 2 * U) := Real.exp_le_exp.2 hQ
    _ = _ := by
        rw [Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_sub, Real.exp_sub,
          Real.exp_log (by norm_num : (0 : ℝ) < 1 / 4),
          Real.exp_log (by positivity : (0 : ℝ) < k * c * j),
          hexp k _ (by positivity), hexp c _ (by positivity), hexp j _ (by positivity),
          Real.exp_neg (3 / 2 * U)]
        field_simp
        rw [← Real.exp_add]; norm_num

end l46

lemma two_rpow_half : (2 : ℝ) ^ ((1 : ℝ) / 2) = √2 := (Real.sqrt_eq_rpow 2).symm

theorem facts46_eventually : ∀ᶠ n : ℕ in atTop, Facts46 n (kk n) (cc n) (jj n) (LL n) := by
  have hsq := ev_pow_le 2 (b := 1) (C := 1 / 72) one_pos (by norm_num)
  filter_upwards [tendsto_LL.eventually ev_real, tendsto_LL.eventually hsq,
    eventually_ge_atTop 1] with n hn hs hn1
  obtain ⟨h16, hy8, -, -, -, -⟩ := hn
  set L := LL n with hLdef
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnL : (n : ℝ) = (2 : ℝ) ^ L := by
    rw [hLdef, LL, Real.rpow_logb (by norm_num) (by norm_num) hnpos]
  have hLpos : 0 < L := by linarith
  set y := Real.logb 2 L with hydef
  have h2y : (2 : ℝ) ^ y = L := Real.rpow_logb (by norm_num) (by norm_num) hLpos
  have hy1 : 1 ≤ y := by
    rw [hydef, Real.le_logb_iff_rpow_le (by norm_num) hLpos]; norm_num; linarith
  have shiftn : ∀ z : ℝ, (2 : ℝ) ^ (-(L - y + z)) = L * 2 ^ (-z) / n := by
    intro z
    rw [Real.rpow_neg (by norm_num), Real.rpow_add (by norm_num), Real.rpow_sub (by norm_num),
      ← hnL, h2y, Real.rpow_neg (by norm_num)]
    field_simp
  set x := L - y - 3 / 2 with hxdef
  have hx0 : 0 < x := by linarith
  have hk : x ≤ kk n ∧ (kk n : ℝ) < x + 1 := ⟨Nat.le_ceil _, Nat.ceil_lt_add_one hx0.le⟩
  have hkk : kk n = ⌈x⌉₊ := rfl
  refine
    { hc := by
        unfold cc; rw [← hLdef, ← hydef, hkk]
        rw [show L - y + 1 / 2 = x + ((2 : ℕ) : ℝ) by rw [hxdef]; push_cast; ring]
        exact Nat.ceil_add_natCast hx0.le 2
      U1 := by
        rw [half_pow_eq]
        have : (2 : ℝ) ^ (-(L - y + (-(1 / 2)))) ≤ 2 ^ (-(kk n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hk.2])
        rw [shiftn, neg_neg, two_rpow_half, div_le_iff₀ hnpos] at this
        calc √2 * L = L * √2 := by ring
          _ ≤ _ := this
          _ = _ := by ring
      U2 := by
        rw [half_pow_eq]
        have : (2 : ℝ) ^ (-(kk n : ℝ)) ≤ 2 ^ (-(L - y + (-(3 / 2)))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hk.1])
        rw [shiftn, neg_neg] at this
        have h32 : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * √2 := by
          rw [← two_rpow_half, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
            Real.rpow_add (by norm_num), Real.rpow_one]
        rw [h32, le_div_iff₀ hnpos] at this
        calc (n : ℝ) * 2 ^ (-(kk n : ℝ)) = 2 ^ (-(kk n : ℝ)) * n := by ring
          _ ≤ _ := this
          _ = _ := by ring
      kx := hk.1
      jL := (Nat.ceil_lt_add_one hLpos.le).le
      jL' := Nat.le_ceil _
      y0 := by linarith
      y8 := hy8
      sq := by
        simp only [one_mul] at hs
        rw [hnL]; linarith }


/-- **Lemma 46** (`lem:215-first-moment`): at `p = 1/2`, with the book's sizes, the expected
number of good sets tends to infinity; in fact `E W ≥ e^{0.49 L - 12 log(L+1) - 20}`. -/
theorem lemma46 : Tendsto (fun n => EWv n (kk n) (cc n) (jj n)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_exp_lower.comp tendsto_LL)
  filter_upwards [facts_eventually, facts46_eventually] with n F G
  exact EW_ge_exp F G

/-- **Theorem 45** (`thm:215-present`): at `p = 1/2`, frame 215 is present. -/
theorem S045_present : Present (1 / 2) frame215 := S045_of_lemma46 lemma46

/-- The last claim of Theorem 45: `χ_{215} ∉ ML^as` at `p = 1/2`. -/
theorem S045_chi : chi frame215 ∉ MLas (1 / 2) (Option (Fin 3)) := by
  intro h
  have hab := (chi_mem_MLas_iff_absent (by norm_num) (by norm_num) frame215).1 h
  have := tendsto_nhds_unique hab S045_present
  norm_num at this


end analysis

end Modal.S045
