import Maths.Random.S062A15831
import Maths.Random.S126Step3

/-!
# S149, part 1: the configuration with a pool (the case `t = 0`, `y` without loop)

Theorem 149 (monograph Theorem A.27, appendix A1; repository statement 149) in the case where
both arrows `y → z`, `z → y` are present and `y` has no loop (class 8251375). The book takes
configurations `(S, C, T, Q)` with `|T| = 3` and the pool `Q` of `S` in the configuration. Here
`T` has `y = ⌈2 log₂ L⌉` points (the book's remark: "with `|T|` about `2 log₂ L` as in
Theorem 125 it is free"; for `t = 0` the pool does not involve `T`), so that the configuration
`(S, C, T)` is that of frame 15831 (`s062D15831`, verified second moment), and the pool is
taken in step 3, inside the good event:

* `s149Q ω x`: the points outside `U = S ∪ C ∪ T` that receive no arrow from `S` and send an
  arrow into `T` (the cluster of `z`; the outside points that receive none from `S` and send none
  into `T` go to the cluster of the host `h`, `Z(T) \ (T ∪ Q)`).
* `s149P M ω x`: `|Q| ≤ M`, and every point outside `S` sends an arrow into `Q`.
* `s149Good M ω x`: the event `G_ω` of frame 15831 and `s149P M ω x`.

`s149_pr_good`: `Pr(G ∧ P) = Pr(G) Pr(P)` (disjoint arrows: `G` uses arrows ending in `U` that
start in `U` or end in `S ∪ C`; `P` uses arrows ending outside `U` and arrows from outside `U`
into `T`). `s149_pr_P_ge`: `Pr(P) ≥ 1 - 16/μ - n 2^{-3μ/4}` with
`μ = (n - k - c - y) 2^{-k} (1 - 2^{-y})` the mean size of `Q`, when `5μ/4 ≤ M` (Chebyshev for
`|Q|`, then conditioning on `Q`).
-/

namespace Modal.Random

open Finset Modal.S045

variable {n : ℕ}

open Classical in
/-- The pool: outside points with no arrow from `S` and an arrow into `T`. -/
noncomputable def s149Q (ω : Fin 3 → Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    Finset (Fin n) :=
  (s062U ω)ᶜ.filter fun u => (∀ w ∈ ω 0, x (w, u) = false) ∧ s055Sees x u (ω 2)

/-- The second part of the event. -/
def s149P (M : ℕ) (ω : Fin 3 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (s149Q ω x).card ≤ M ∧ ∀ u, u ∉ ω 0 → s055Sees x u (s149Q ω x)

/-- The good event. -/
def s149Good (M : ℕ) (ω : Fin 3 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  s059G15831 (ω 0) (ω 1) (ω 2) x ∧ s149P M ω x

/-- The data: frame 15831's configuration with the good event `s149Good`. -/
def s149D (n k c y M : ℕ) : S062Data n 3 2 where
  s := ![k, c, y]
  a0 := 0
  rq := ![(0, true), (1, true)]
  A := s062A15831
  Good := s149Good M

lemma s149_mem_Q {ω : Fin 3 → Finset (Fin n)} {x : Fin n × Fin n → Bool} {u : Fin n} :
    u ∈ s149Q ω x ↔ u ∉ s062U ω ∧ (∀ w ∈ ω 0, x (w, u) = false) ∧ s055Sees x u (ω 2) := by
  classical
  simp only [s149Q, mem_filter, mem_compl]

/-- **Validity**, from that of frame 15831. -/
theorem s149_valid (k c y M : ℕ) : (s149D n k c y M).Valid := by
  have V := s062_valid15831 (n := n) k c y
  exact
    { rq_inj := V.rq_inj
      A_sub := V.A_sub
      ind_sub := V.ind_sub
      good_A := fun ω hω x hg => V.good_A ω hω x hg.1
      good_E := fun ω hω x hg => V.good_E ω hω x hg.1
      uniq := fun ω hω ω' hω' x hg hg' h => V.uniq ω hω ω' hω' x hg.1 hg'.1 h
      close := V.close }

/-! ## The two parts are independent -/

/-- The arrows of `G`. -/
def s149K1 (ω : Fin 3 → Finset (Fin n)) : Set (Fin n × Fin n) :=
  {i | i.2 ∈ s062U ω ∧ (i.1 ∈ s062U ω ∨ i.2 ∈ ω 0 ∨ i.2 ∈ ω 1)}

/-- The arrows of `P`. -/
def s149K2 (ω : Fin 3 → Finset (Fin n)) : Set (Fin n × Fin n) :=
  {i | i.2 ∉ s062U ω ∨ (i.1 ∉ s062U ω ∧ i.2 ∈ ω 2)}

lemma s149_K_disj {s : Fin 3 → ℕ} {ω : Fin 3 → Finset (Fin n)} (hω : ω ∈ s062Cfg n s) :
    Disjoint (s149K1 ω) (s149K2 ω) := by
  obtain ⟨-, -, -, -, d02, d12⟩ := s062_cfg3 hω
  rw [Set.disjoint_left]
  rintro ⟨a, b⟩ ⟨h1, h2⟩ h3
  simp only [s149K2, Set.mem_ofPred_eq] at h3
  rcases h3 with h3 | ⟨h3, h4⟩
  · exact h3 h1
  · rcases h2 with h2 | h2 | h2
    · exact h3 h2
    · exact Finset.disjoint_left.1 d02 h2 h4
    · exact Finset.disjoint_left.1 d12 h2 h4

lemma s149_G_dep (ω : Fin 3 → Finset (Fin n)) :
    DependsOn (fun x => s059G15831 (ω 0) (ω 1) (ω 2) x) (s149K1 ω) := by
  have sU : ∀ a, ω a ⊆ s062U ω := s062_sub_U ω
  have key : ∀ x y : Fin n × Fin n → Bool, (∀ i ∈ s149K1 ω, x i = y i) →
      s059G15831 (ω 0) (ω 1) (ω 2) x → s059G15831 (ω 0) (ω 1) (ω 2) y := by
    intro x y h ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have tr : ∀ u (X : Finset (Fin n)), (∀ w ∈ X, (u, w) ∈ s149K1 ω) → s055Sees x u X →
        s055Sees y u X := by
      rintro u X hX ⟨w, hw, hx⟩
      exact ⟨w, hw, by rw [← h _ (hX w hw)]; exact hx⟩
    have both : ∀ a b : Fin 3, ∀ u ∈ ω a, ∀ v ∈ ω b, (u, v) ∈ s149K1 ω := fun a b u hu v hv =>
      ⟨sU b hv, Or.inl (sU a hu)⟩
    refine ⟨fun u hu v hv => ?_, fun u hu v hv => ?_, fun u hu v hv => ?_, fun u hu v hv => ?_,
      fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩
    · rw [← h _ (both 0 0 u hu v hv)]; exact h1 u hu v hv
    · rw [← h _ (both 1 0 u hu v hv)]; exact h2 u hu v hv
    · rw [← h _ (both 2 1 u hu v hv)]; exact h3 u hu v hv
    · rw [← h _ (both 2 2 u hu v hv)]; exact h4 u hu v hv
    · exact tr u _ (fun w hw => ⟨sU 0 hw, Or.inr (Or.inl hw)⟩) (h5 u hu)
    · exact tr u _ (fun w hw => ⟨sU 1 hw, Or.inr (Or.inr hw)⟩) (h6 u hu)
    · have huU : u ∈ s062U ω := by
        rcases mem_union.1 hu with h' | h'
        · exact sU 0 h'
        · exact sU 1 h'
      exact tr u _ (fun w hw => ⟨sU 2 hw, Or.inl huU⟩) (h7 u hu)
  intro x y h
  exact ⟨key x y h, key y x fun i hi => (h i hi).symm⟩

lemma s149_Q_congr {ω : Fin 3 → Finset (Fin n)} {x y : Fin n × Fin n → Bool}
    (h : ∀ i ∈ s149K2 ω, x i = y i) : s149Q ω x = s149Q ω y := by
  ext u
  rw [s149_mem_Q, s149_mem_Q]
  constructor
  · rintro ⟨hu, h1, ⟨w, hw, hx⟩⟩
    refine ⟨hu, fun v hv => ?_, ⟨w, hw, ?_⟩⟩
    · rw [← h _ (Or.inl hu)]; exact h1 v hv
    · rw [← h _ (Or.inr ⟨hu, hw⟩)]; exact hx
  · rintro ⟨hu, h1, ⟨w, hw, hx⟩⟩
    refine ⟨hu, fun v hv => ?_, ⟨w, hw, ?_⟩⟩
    · rw [h _ (Or.inl hu)]; exact h1 v hv
    · rw [h _ (Or.inr ⟨hu, hw⟩)]; exact hx

lemma s149_P_dep (M : ℕ) (ω : Fin 3 → Finset (Fin n)) : DependsOn (s149P M ω) (s149K2 ω) := by
  have key : ∀ x y : Fin n × Fin n → Bool, (∀ i ∈ s149K2 ω, x i = y i) →
      s149P M ω x → s149P M ω y := by
    intro x y h ⟨h1, h2⟩
    have e := s149_Q_congr h
    refine ⟨e ▸ h1, fun u hu => ?_⟩
    obtain ⟨w, hw, hx⟩ := h2 u hu
    refine ⟨w, e ▸ hw, ?_⟩
    rw [← h _ (Or.inl (s149_mem_Q.1 hw).1)]; exact hx
  intro x y h
  exact ⟨key x y h, key y x fun i hi => (h i hi).symm⟩

/-- **The two parts are independent.** -/
theorem s149_pr_good {k c y M : ℕ} {ω : Fin 3 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s149D n k c y M).s) :
    pr (1 / 2) ((s149D n k c y M).Good ω) =
      pr (1 / 2) (fun x => s059G15831 (ω 0) (ω 1) (ω 2) x) * pr (1 / 2) (s149P M ω) :=
  pr_and (s149_G_dep ω) (s149_P_dep M ω) (s149_K_disj hω)

/-! ## The pool (the book's step 3 for `Q`) -/

/-- The mean size of the pool. -/
noncomputable def s149μ (n k c y : ℕ) : ℝ :=
  ((n - (k + c + y) : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ k * (1 - (1 / 2 : ℝ) ^ y))

/-- The failure probability of the pool. -/
noncomputable def s149eps (n k c y : ℕ) : ℝ :=
  16 / s149μ n k c y + n * (1 / 2 : ℝ) ^ (3 / 4 * s149μ n k c y)

/-- **`Pr(P) ≥ 1 - 16/μ - n 2^{-3μ/4}`** when `5μ/4 ≤ M`. -/
theorem s149_pr_P_ge {k c y M : ℕ} (hy : 1 ≤ y) (hN : k + c + y < n)
    {ω : Fin 3 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s149D n k c y M).s)
    (hM : 5 / 4 * s149μ n k c y ≤ M) :
    1 - s149eps n k c y ≤ pr (1 / 2) (s149P M ω) := by
  classical
  obtain ⟨c0, c1, c2, d01, d02, d12⟩ := s062_cfg3 hω
  simp only [s149D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at c0 c1 c2
  set U := s062U ω with hUdef
  set O := Uᶜ with hOdef
  set S := ω 0
  set T := ω 2
  have hU : U.card = k + c + y := by
    rw [hUdef, s062_card_U hω]; simp [s149D, Fin.sum_univ_three]
  have hO : O.card = n - (k + c + y) := by
    rw [hOdef, card_compl, Fintype.card_fin, hU]
  have hSU : S ⊆ U := s062_sub_U ω 0
  have hTU : T ⊆ U := s062_sub_U ω 2
  have hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hb0 : (1 / 2 : ℝ) ^ y ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ y ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hy
      _ = 1 / 2 := by norm_num
  set t1 := (1 / 2 : ℝ) ^ k * (1 - (1 / 2 : ℝ) ^ y) with ht1
  have ht10 : 0 < t1 := mul_pos (by positivity) (by linarith)
  set μ := s149μ n k c y with hμ
  have hμe : μ = O.card * t1 := by rw [hO]; rfl
  have hμ0 : 0 < μ := by
    rw [hμe, hO]
    have : 0 < n - (k + c + y) := by omega
    have : (0 : ℝ) < ((n - (k + c + y) : ℕ) : ℝ) := by exact_mod_cast this
    positivity
  -- the events of the points
  let B : Fin n → (Fin n × Fin n → Bool) → Prop := fun u x =>
    (∀ w ∈ S, x (w, u) = false) ∧ s055Sees x u T
  have dcol : ∀ u, DependsOn (fun x : Fin n × Fin n → Bool => ∀ w ∈ S, x (w, u) = false)
      ↑(S ×ˢ {u}) := by
    intro u x z h
    have e : ∀ w ∈ S, x (w, u) = z (w, u) := fun w hw => h _ (by simp [hw])
    exact ⟨fun hx w hw => by rw [← e w hw]; exact hx w hw,
      fun hz w hw => by rw [e w hw]; exact hz w hw⟩
  have hdisj1 : ∀ u ∈ O, Disjoint (↑(S ×ˢ {u}) : Set (Fin n × Fin n)) ↑({u} ×ˢ T) := by
    intro u hu
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [mem_product, mem_singleton] at h1 h2
    exact (mem_compl.1 hu) (hSU (h2.1 ▸ h1.1))
  have dB : ∀ u, DependsOn (B u) (↑(S ×ˢ {u}) ∪ ↑({u} ×ˢ T)) := fun u =>
    (dcol u).and (s126_dep_row_sees u T)
  have pcol : ∀ u, pr (1 / 2) (fun x : Fin n × Fin n → Bool => ∀ w ∈ S, x (w, u) = false) =
      (1 / 2 : ℝ) ^ k := by
    intro u
    have h := pr_allFalse (p := (1 / 2 : ℝ)) (S ×ˢ {u})
    rw [card_product, card_singleton, mul_one, c0] at h
    rw [show (1 / 2 : ℝ) ^ k = (1 - 1 / 2) ^ k by norm_num, ← h]
    refine pr_congr fun x => ?_
    simp only [mem_product, mem_singleton]
    constructor
    · rintro h ⟨a, b⟩ ⟨ha, hb⟩; simp only at hb; subst hb; exact h a ha
    · intro h w hw; exact h (w, u) ⟨hw, rfl⟩
  have pB : ∀ u ∈ O, pr (1 / 2) (B u) = t1 := by
    intro u hu
    rw [pr_and (dcol u) (s126_dep_row_sees u T) (hdisj1 u hu), pcol, s126_pr_sees, c2]
  have pBB : ∀ u ∈ O, ∀ w ∈ O, u ≠ w → pr (1 / 2) (fun x => B u x ∧ B w x) = t1 ^ 2 := by
    intro u hu w hw huw
    have hd : Disjoint (↑(S ×ˢ {u}) ∪ ↑({u} ×ˢ T) : Set (Fin n × Fin n))
        (↑(S ×ˢ {w}) ∪ ↑({w} ×ˢ T)) := by
      rw [← Finset.coe_union, ← Finset.coe_union, Finset.disjoint_coe, Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [mem_union, mem_product, mem_singleton] at h1 h2
      rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · exact huw (h1b.symm.trans h2b)
      · exact (mem_compl.1 hw) (hSU (h2a ▸ h1a))
      · exact (mem_compl.1 hu) (hSU (h1a ▸ h2a))
      · exact huw (h1a.symm.trans h2a)
    rw [pr_and (dB u) (dB w) hd, pB u hu, pB w hw, sq]
  have hQ : ∀ x, s149Q ω x = O.filter fun u => B u x := fun x => rfl
  -- the failure events
  let E1 : (Fin n × Fin n → Bool) → Prop := fun x =>
    μ / 4 ≤ |((O.filter fun u => B u x).card : ℝ) - O.card * t1|
  let Kc : Set (Fin n × Fin n) := {i | (i.1 ∈ S ∧ i.2 ∉ U) ∨ (i.1 ∉ U ∧ i.2 ∈ T)}
  let Gd : Finset (Fin n) → Prop := fun a => a ⊆ O ∧ 3 / 4 * μ < a.card
  let F : Finset (Fin n) → (Fin n × Fin n → Bool) → Prop := fun a x =>
    ∃ u ∈ (univ : Finset (Fin n)).filter (fun u => u ∉ S), ∀ w ∈ a, x (u, w) = false
  let E4 : (Fin n × Fin n → Bool) → Prop := fun x => True ∧ Gd (s149Q ω x) ∧ F (s149Q ω x) x
  have himp : ∀ x, ¬ s149P M ω x → E1 x ∨ E4 x := by
    intro x hP
    by_contra hno
    simp only [not_or] at hno
    obtain ⟨n1, n4⟩ := hno
    have hab : |((O.filter fun u => B u x).card : ℝ) - O.card * t1| < μ / 4 := by
      exact lt_of_not_ge n1
    rw [← hμe] at hab
    have hlo : 3 / 4 * μ < (s149Q ω x).card := by
      rw [hQ]; have := neg_abs_le (((O.filter fun u => B u x).card : ℝ) - μ); linarith
    have hhi : ((s149Q ω x).card : ℝ) ≤ M := by
      rw [hQ]; have := le_abs_self (((O.filter fun u => B u x).card : ℝ) - μ); linarith
    apply hP
    refine ⟨by exact_mod_cast hhi, fun u hu => ?_⟩
    by_contra hns
    refine n4 ⟨trivial, ⟨fun v hv => (s149_mem_Q.1 hv).1 |> mem_compl.2, hlo⟩,
      ⟨u, mem_filter.2 ⟨mem_univ _, hu⟩, fun w hw => ?_⟩⟩
    by_contra hx
    exact hns ⟨w, hw, by simpa using hx⟩
  have b1 : pr (1 / 2) E1 ≤ 16 / μ := by
    have hpos : (0 : ℝ) < μ / 4 := by linarith
    refine (s055_cheb hp0 hp1 O B ht10.le pB pBB hpos).trans (le_of_eq ?_)
    rw [← hμe]
    field_simp; ring
  have b4 : pr (1 / 2) E4 ≤ n * (1 / 2 : ℝ) ^ (3 / 4 * μ) := by
    have h := s055_pr_condition_mul hp0 hp1 (K := Kc) (fun _ => True) (fun _ _ _ => Iff.rfl)
      (s149Q ω) ?_ Gd F ?_ (ε := n * (1 / 2 : ℝ) ^ (3 / 4 * μ)) (by positivity) ?_
    · rw [pr_true, one_mul] at h; exact h
    · -- the pool depends on `Kc`
      intro x z hxz
      ext u
      rw [s149_mem_Q, s149_mem_Q]
      constructor
      · rintro ⟨hu, h1, ⟨w, hw, hx⟩⟩
        refine ⟨hu, fun v hv => ?_, ⟨w, hw, ?_⟩⟩
        · rw [← hxz (v, u) (Or.inl ⟨hv, hu⟩)]; exact h1 v hv
        · rw [← hxz (u, w) (Or.inr ⟨hu, hw⟩)]; exact hx
      · rintro ⟨hu, h1, ⟨w, hw, hx⟩⟩
        refine ⟨hu, fun v hv => ?_, ⟨w, hw, ?_⟩⟩
        · rw [hxz (v, u) (Or.inl ⟨hv, hu⟩)]; exact h1 v hv
        · rw [hxz (u, w) (Or.inr ⟨hu, hw⟩)]; exact hx
    · -- `F a` depends on arrows outside `Kc`
      intro a ha x z hxz
      obtain ⟨ha1, -⟩ := ha
      have e : ∀ u, u ∉ S → ∀ w ∈ a, x (u, w) = z (u, w) := fun u hu w hw => hxz (u, w) (by
        rintro (⟨h1, -⟩ | ⟨-, h2⟩)
        · exact hu h1
        · exact (mem_compl.1 (ha1 hw)) (hTU h2))
      simp only [F]
      refine exists_congr fun u => ?_
      constructor
      · rintro ⟨hu, h⟩
        refine ⟨hu, fun w hw => ?_⟩
        rw [← e u (mem_filter.1 hu).2 w hw]; exact h w hw
      · rintro ⟨hu, h⟩
        refine ⟨hu, fun w hw => ?_⟩
        rw [e u (mem_filter.1 hu).2 w hw]; exact h w hw
    · -- the bound for a fixed pool
      intro a ha
      obtain ⟨-, h1⟩ := ha
      refine (pr_exists_le hp0 hp1 _ _).trans ?_
      calc ∑ u ∈ (univ : Finset (Fin n)).filter (fun u => u ∉ S),
            pr (1 / 2) (fun x : Fin n × Fin n → Bool => ∀ w ∈ a, x (u, w) = false)
          ≤ ∑ _u ∈ (univ : Finset (Fin n)).filter (fun u => u ∉ S),
              (1 / 2 : ℝ) ^ (3 / 4 * μ) := by
            refine Finset.sum_le_sum fun u _ => ?_
            rw [s055_pr_noSee, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
            exact s126_half_pow_le h1.le
        _ ≤ ∑ _u : Fin n, (1 / 2 : ℝ) ^ (3 / 4 * μ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
        _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnot : pr (1 / 2) (fun x => ¬ s149P M ω x) ≤ s149eps n k c y := by
    calc pr (1 / 2) (fun x => ¬ s149P M ω x)
        ≤ pr (1 / 2) (fun x => E1 x ∨ E4 x) := pr_mono hp0 hp1 himp
      _ ≤ pr (1 / 2) E1 + pr (1 / 2) E4 := pr_or_le hp0 hp1 _ _
      _ ≤ s149eps n k c y := by unfold s149eps; rw [← hμ]; linarith
  have := pr_add_not (p := (1 / 2 : ℝ)) (s149P M ω)
  linarith

end Modal.Random
