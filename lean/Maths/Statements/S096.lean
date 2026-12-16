import Maths.Statements.S095

/-!
# S96 (monograph Proposition 3.3, `prop:several-logics`), parts (a) and (b)

For an infinite set `A` of sizes, `ML^as_A = {φ : P_n(φ) → 1 as n → ∞ in A}`, and `ML^d` is the
set of formulae `φ` such that for every `ε > 0` the set `{n : P_n(φ) < 1 - ε}` has density `0`.

**Statement.**
* (a) Each `ML^as_A`, and `ML^d`, is a normal modal logic. `ML^as ⊆ ML^d`; `ML^as ⊆ ML^as_A` for
  every `A`; and `A ⊆ B` implies `ML^as_B ⊆ ML^as_A`.
* (b) For a finite frame `ℱ` with a central point: `ℱ ⊨ ML^as_A` iff `Pr(𝒢_n ↠ ℱ)` does not tend to
  `0` along `A`; and `ℱ ⊨ ML^d` iff there is no set of sizes of density `1` along which it tends
  to `0`.

Parts (c), (d) (`p = 1/2`, the frames 13111, 14139, 15159, 30077) are not formalised here.

**Definitions.**
* `densityFrac S n = |S ∩ [0, n)| / n`; `DensityZero S` : `densityFrac S n → 0`;
  `DensityOne S` : `DensityZero Sᶜ`. (`n = 0` gives `0 / 0 = 0`, irrelevant for the limit.)
* `MLasA p A α`: `Pn p n φ → 1` along the filter `atTop ⊓ 𝓟 A`.
* `MLd p α`: `∀ ε > 0, DensityZero {n | Pn p n φ < 1 - ε}`.

**Verified.**
* (a): `MLasA_normal`, `MLd_normal` (for `0 ≤ p ≤ 1`), `MLas_subset_MLd`, `MLas_subset_MLasA`,
  `MLasA_anti`.
* (b): `S096b_MLasA`, `S096b_MLd` (for `0 < p ≤ 1`, `ℱ` on a `Fintype` in `Type`), plus the
  equivalent form `S096b_MLd'` (for some `ε > 0` the set where `Pr(𝒢_n ↠ ℱ) ≥ ε` does not have
  density `0`).
* The "standard fact" of the proof of (b), with the diagonal argument: `s096_standard_fact`
  (for `π ≥ 0`: `π → 0` along a set of density `1` iff `{n : π_n ≥ ε}` has density `0` for every
  `ε > 0`). It is derived from `tendsto_densityFilter_iff`: for any real sequence, convergence along
  the filter of sets of density `1` is convergence along some single set of density `1`.

**Differences from the book.** The hypothesis "`A` infinite" is not needed and not assumed: for a
finite `A` the filter `atTop ⊓ 𝓟 A` is `⊥`, `ML^as_A` contains every formula, and both sides of (b)
are false. The proof of (b) is uniform: both `ML^as_A` and `ML^d` are "`P_n → 1` along a filter
`L ≤ atTop`" (for `ML^d` the filter `densityFilter` of sets of density `1`, `MLd_eq`), and
`s096_validates_iff` proves (b) for every such `L`. The book's route for `ML^d` (a set `D` of
positive upper density, some `n ∈ D` with `P_n(φ) ≥ 1 - ε/2`) is replaced by this filter argument;
the content is the same.
-/

namespace Modal.Random

open Filter Topology

variable {p : ℝ}

/-! ## Logics along a filter -/

/-- The formulae whose probability of validity tends to `1` along the filter `L`. -/
def s096_MLF (p : ℝ) (L : Filter ℕ) (α : Type*) : Set (Formula α) :=
  {φ | Tendsto (fun n => Pn p n φ) L (𝓝 1)}

section normal

variable {α : Type*} (hp : 0 ≤ p) (hp1 : p ≤ 1)
include hp hp1

lemma s096_mem_of_lower {L : Filter ℕ} {φ : Formula α} (g : ℕ → ℝ) (hg : Tendsto g L (𝓝 1))
    (hle : ∀ n, g n ≤ Pn p n φ) : φ ∈ s096_MLF p L α :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le hg tendsto_const_nhds hle
    fun _ => prob_le_one hp hp1 _

lemma s096_mem_of_valid {L : Filter ℕ} {φ : Formula α}
    (h : ∀ (n : ℕ) (E : Config n), ValidOn (rel E) φ) : φ ∈ s096_MLF p L α :=
  s096_mem_of_lower hp hp1 (fun _ => 1) tendsto_const_nhds fun n =>
    (prob_true (p := p) (n := n)).symm.le.trans (prob_mono hp hp1 fun E _ => h n E)

/-- For every filter `L`, `{φ : P_n(φ) → 1 along L}` is a normal modal logic. -/
theorem s096_MLF_normal {L : Filter ℕ} {φ : Formula α} (h : Derives (s096_MLF p L α) φ) :
    φ ∈ s096_MLF p L α := by
  have valid_of_empty : ∀ {ψ : Formula α}, Derives (∅ : Set (Formula α)) ψ →
      ∀ (n : ℕ) (E : Config n), ValidOn (rel E) ψ := fun hψ n E =>
    Derives.sound (by simp) hψ
  induction h with
  | ax hφ => exact hφ
  | taut hφ => exact s096_mem_of_valid hp hp1 (valid_of_empty (Derives.taut hφ))
  | K φ ψ => exact s096_mem_of_valid hp hp1 (valid_of_empty (Derives.K φ ψ))
  | diaBox φ => exact s096_mem_of_valid hp hp1 (valid_of_empty (Derives.diaBox φ))
  | boxDia φ => exact s096_mem_of_valid hp hp1 (valid_of_empty (Derives.boxDia φ))
  | @mp φ ψ _ _ ih1 ih2 =>
    refine s096_mem_of_lower hp hp1 (fun n => Pn p n (Formula.imp φ ψ) + Pn p n φ - 1) ?_ ?_
    · have h1 : Tendsto (fun n => Pn p n (Formula.imp φ ψ)) L (𝓝 1) := ih1
      have h2 : Tendsto (fun n => Pn p n φ) L (𝓝 1) := ih2
      simpa using (h1.add h2).sub_const 1
    · intro n
      refine (prob_and_ge hp hp1 _ _).trans (prob_mono hp hp1 fun E h V w => ?_)
      exact h.1 V w (h.2 V w)
  | @nec φ _ ih =>
    refine s096_mem_of_lower hp hp1 (fun n => Pn p n φ) ih fun n =>
      prob_mono hp hp1 fun E h V w v _ => h V v
  | @subst φ σ _ ih =>
    refine s096_mem_of_lower hp hp1 (fun n => Pn p n φ) ih fun n =>
      prob_mono hp hp1 fun E h V w => (sat_subst σ V φ w).2 (h _ w)

end normal

/-! ## Density -/

/-- The proportion `|S ∩ [0, n)| / n`. -/
noncomputable def densityFrac (S : Set ℕ) (n : ℕ) : ℝ := ((S ∩ Set.Iio n).ncard : ℝ) / n

/-- `S` has density `0`. -/
def DensityZero (S : Set ℕ) : Prop := Tendsto (densityFrac S) atTop (𝓝 0)

/-- `S` has density `1`: its complement has density `0`. -/
def DensityOne (S : Set ℕ) : Prop := DensityZero Sᶜ

lemma densityFrac_nonneg (S : Set ℕ) (n : ℕ) : 0 ≤ densityFrac S n :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma densityFrac_le_of_Iio {S T : Set ℕ} {n : ℕ} (h : ∀ m < n, m ∈ S → m ∈ T) :
    densityFrac S n ≤ densityFrac T n := by
  unfold densityFrac
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Set.ncard_le_ncard (s := S ∩ Set.Iio n) (t := T ∩ Set.Iio n)
    (fun m hm => ⟨h m hm.2 hm.1, hm.2⟩)
    ((Set.finite_Iio n).subset Set.inter_subset_right)

lemma densityFrac_mono {S T : Set ℕ} (h : S ⊆ T) (n : ℕ) : densityFrac S n ≤ densityFrac T n :=
  densityFrac_le_of_Iio fun _ _ hm => h hm

lemma densityFrac_union_le (S T : Set ℕ) (n : ℕ) :
    densityFrac (S ∪ T) n ≤ densityFrac S n + densityFrac T n := by
  unfold densityFrac
  rw [← add_div, Set.union_inter_distrib_right]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Set.ncard_union_le _ _

lemma DensityZero.mono {S T : Set ℕ} (hT : DensityZero T) (h : S ⊆ T) : DensityZero S :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT (densityFrac_nonneg S)
    (densityFrac_mono h)

lemma DensityZero.union {S T : Set ℕ} (hS : DensityZero S) (hT : DensityZero T) :
    DensityZero (S ∪ T) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (densityFrac_nonneg _)
    (densityFrac_union_le S T)
  simpa using hS.add hT

lemma densityZero_Iio (N : ℕ) : DensityZero (Set.Iio N) := by
  have hlim : Tendsto (fun n : ℕ => (N : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (N : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (densityFrac_nonneg _) fun n => ?_
  unfold densityFrac
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have : (Set.Iio N ∩ Set.Iio n).ncard ≤ (Set.Iio N).ncard :=
    Set.ncard_le_ncard Set.inter_subset_left (Set.finite_Iio N)
  rw [Set.ncard_eq_toFinset_card' (Set.Iio N)] at this
  simp only [Set.toFinset_Iio, Nat.card_Iio] at this
  exact_mod_cast this

lemma densityZero_empty : DensityZero ∅ := (densityZero_Iio 0).mono (by simp)

/-- The filter of sets of density `1`. -/
def densityFilter : Filter ℕ where
  sets := {s | DensityZero sᶜ}
  univ_sets := by simpa using densityZero_empty
  sets_of_superset := fun hs hst => DensityZero.mono hs (Set.compl_subset_compl.2 hst)
  inter_sets := fun hs ht => by
    show DensityZero (_ ∩ _)ᶜ
    rw [Set.compl_inter]; exact hs.union ht

lemma mem_densityFilter {s : Set ℕ} : s ∈ densityFilter ↔ DensityZero sᶜ := Iff.rfl

lemma densityFilter_le_atTop : densityFilter ≤ atTop := by
  intro s hs
  obtain ⟨N, hN⟩ := mem_atTop_sets.1 hs
  refine (densityZero_Iio N).mono fun n hn => ?_
  by_contra h
  exact hn (hN n (not_lt.1 h))

/-! ## The standard fact, with the diagonal argument -/

/-- Convergence along the sets of density `1` is convergence along one set of density `1`. -/
theorem tendsto_densityFilter_iff (f : ℕ → ℝ) (c : ℝ) :
    Tendsto f densityFilter (𝓝 c) ↔ ∃ B, DensityOne B ∧ Tendsto f (atTop ⊓ 𝓟 B) (𝓝 c) := by
  classical
  constructor
  · intro h
    -- `S k`: the sizes where `f` is at distance at least `1/(k+1)` from `c`
    set S : ℕ → Set ℕ := fun k => {n | 1 / ((k : ℝ) + 1) ≤ dist (f n) c} with hSdef
    have hS : ∀ k, DensityZero (S k) := by
      intro k
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have := Metric.tendsto_nhds.1 h _ hpos
      refine (mem_densityFilter.1 this).mono fun n hn hlt => ?_
      have hn' : 1 / ((k : ℝ) + 1) ≤ dist (f n) c := hn
      have hlt' : dist (f n) c < 1 / ((k : ℝ) + 1) := hlt
      exact (not_lt.2 hn') hlt'
    have hSmono : ∀ {j k}, j ≤ k → S j ⊆ S k := by
      intro j k hjk n hn
      have hn' : 1 / ((j : ℝ) + 1) ≤ dist (f n) c := hn
      show 1 / ((k : ℝ) + 1) ≤ dist (f n) c
      refine le_trans ?_ hn'
      have : (j : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hjk
      exact one_div_le_one_div_of_le (by positivity) this
    -- `P k n`: from `n` on, the proportion of `S k` is at most `1/(k+1)`
    set P : ℕ → ℕ → Prop := fun k n => ∀ m ≥ n, densityFrac (S k) m ≤ 1 / ((k : ℝ) + 1)
    have hPev : ∀ k, ∀ᶠ n in atTop, P k n := by
      intro k
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨N, hN⟩ := eventually_atTop.1 ((hS k).eventually (gt_mem_nhds hpos))
      filter_upwards [eventually_ge_atTop N] with n hn m hm using (hN m (hn.trans hm)).le
    have hPmono : ∀ {k n n'}, n ≤ n' → P k n → P k n' := fun hnn h m hm => h m (hnn.trans hm)
    set Q : ℕ → ℕ → Prop := fun n k => ∀ j ≤ k, P j n
    have hQev : ∀ k, ∀ᶠ n in atTop, Q n k := by
      intro k
      have := (Filter.eventually_all_finite (Set.finite_le_nat k)).2 fun j _ => hPev j
      filter_upwards [this] with n hn j hj using hn j hj
    -- the diagonal index `K n`: the largest `k ≤ n` with `Q n k`
    set K : ℕ → ℕ := fun n => Nat.findGreatest (Q n) n
    have hKmono : Monotone K := fun n n' hnn =>
      Nat.findGreatest_mono (fun k hk j hj => hPmono hnn (hk j hj)) hnn
    have hKtop : ∀ k, ∀ᶠ n in atTop, k ≤ K n := by
      intro k
      filter_upwards [hQev k, eventually_ge_atTop k] with n hn hkn using Nat.le_findGreatest hkn hn
    have hKspec : ∀ᶠ n in atTop, P (K n) n := by
      filter_upwards [hQev 0] with n hn using
        Nat.findGreatest_spec (P := Q n) (Nat.zero_le n) hn (K n) le_rfl
    have hKlim : Tendsto (fun n => 1 / ((K n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_atTop.2 hKtop)
    -- the removed set `E = {n : n ∈ S (K n)}`
    set E : Set ℕ := {n | n ∈ S (K n)}
    refine ⟨Eᶜ, ?_, ?_⟩
    · show DensityZero Eᶜᶜ
      rw [compl_compl]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hKlim
        (Eventually.of_forall (densityFrac_nonneg E)) ?_
      filter_upwards [hKspec] with n hn
      refine le_trans (densityFrac_le_of_Iio fun m hm hmE => ?_) (hn n le_rfl)
      exact hSmono (hKmono hm.le) hmE
    · refine Metric.tendsto_nhds.2 fun ε hε => ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      have h1 : ∀ᶠ n in atTop ⊓ 𝓟 Eᶜ, k ≤ K n := (hKtop k).filter_mono inf_le_left
      have h2 : ∀ᶠ n in atTop ⊓ 𝓟 Eᶜ, n ∈ Eᶜ := mem_inf_of_right (mem_principal_self _)
      filter_upwards [h1, h2] with n hkn hnE
      have hlt : dist (f n) c < 1 / ((K n : ℝ) + 1) := not_le.1 hnE
      refine hlt.trans_le (le_trans ?_ hk.le)
      have : (k : ℝ) + 1 ≤ (K n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hkn
      exact one_div_le_one_div_of_le (by positivity) this
  · rintro ⟨B, hB, hf⟩
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have := mem_inf_principal.1 (Metric.tendsto_nhds.1 hf ε hε)
    obtain ⟨N, hN⟩ := mem_atTop_sets.1 this
    refine mem_densityFilter.2 ((DensityZero.union hB (densityZero_Iio N)).mono fun n hn => ?_)
    by_contra hc
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, Set.mem_Iio, not_lt] at hc
    exact hn (hN n hc.2 hc.1)

/-- The **standard fact** of the proof of (b): for `π ≥ 0`, `π_n → 0` along a set of density `1`
iff for every `ε > 0` the set `{n : π_n ≥ ε}` has density `0`. -/
theorem s096_standard_fact (π : ℕ → ℝ) (hπ : ∀ n, 0 ≤ π n) :
    (∃ B, DensityOne B ∧ Tendsto π (atTop ⊓ 𝓟 B) (𝓝 0)) ↔
      ∀ ε > 0, DensityZero {n | ε ≤ π n} := by
  rw [← tendsto_densityFilter_iff, Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    refine (mem_densityFilter.1 (h ε hε)).mono fun n hn hlt => ?_
    have hn' : ε ≤ π n := hn
    have hlt' : dist (π n) 0 < ε := hlt
    rw [Real.dist_0_eq_abs, abs_of_nonneg (hπ n)] at hlt'
    exact (not_le.2 hlt') hn'
  · intro h ε hε
    refine mem_densityFilter.2 ((h ε hε).mono fun n hn => ?_)
    have hn' : ¬ dist (π n) 0 < ε := hn
    rw [Real.dist_0_eq_abs, abs_of_nonneg (hπ n)] at hn'
    exact not_lt.1 hn'

/-! ## The logics -/

/-- `ML^as_A`: the formulae with `P_n(φ) → 1` as `n → ∞` in `A`. -/
def MLasA (p : ℝ) (A : Set ℕ) (α : Type*) : Set (Formula α) :=
  {φ | Tendsto (fun n => Pn p n φ) (atTop ⊓ 𝓟 A) (𝓝 1)}

/-- `ML^d`: for every `ε > 0`, the sizes with `P_n(φ) < 1 - ε` have density `0`. -/
def MLd (p : ℝ) (α : Type*) : Set (Formula α) :=
  {φ | ∀ ε > 0, DensityZero {n | Pn p n φ < 1 - ε}}

lemma MLasA_eq (A : Set ℕ) (α : Type*) : MLasA p A α = s096_MLF p (atTop ⊓ 𝓟 A) α := rfl

lemma MLas_eq (α : Type*) : MLas p α = s096_MLF p atTop α := rfl

/-- `ML^d` is `P_n → 1` along the filter of sets of density `1`. -/
lemma MLd_eq (hp : 0 ≤ p) (hp1 : p ≤ 1) (α : Type*) : MLd p α = s096_MLF p densityFilter α := by
  ext φ
  simp only [MLd, s096_MLF, Set.mem_ofPred_eq, Metric.tendsto_nhds]
  have hle : ∀ n, Pn p n φ ≤ 1 := fun n => prob_le_one hp hp1 _
  constructor
  · intro h ε hε
    refine mem_densityFilter.2 ((h (ε / 2) (by positivity)).mono fun n hn => ?_)
    have hn' : ε ≤ dist (Pn p n φ) 1 := not_lt.1 hn
    rw [Real.dist_eq, abs_of_nonpos (by linarith [hle n])] at hn'
    show Pn p n φ < 1 - ε / 2
    linarith
  · intro h ε hε
    refine (mem_densityFilter.1 (h ε hε)).mono fun n hn hlt0 => ?_
    have hn' : Pn p n φ < 1 - ε := hn
    have hlt : dist (Pn p n φ) 1 < ε := hlt0
    rw [Real.dist_eq, abs_of_nonpos (by linarith [hle n])] at hlt
    linarith

/-! ## (a) -/

section a

variable {α : Type*}

/-- **S96(a)**: `ML^as_A` is a normal modal logic. -/
theorem MLasA_normal (hp : 0 ≤ p) (hp1 : p ≤ 1) {A : Set ℕ} {φ : Formula α}
    (h : Derives (MLasA p A α) φ) : φ ∈ MLasA p A α :=
  s096_MLF_normal hp hp1 h

/-- **S96(a)**: `ML^d` is a normal modal logic. -/
theorem MLd_normal (hp : 0 ≤ p) (hp1 : p ≤ 1) {φ : Formula α} (h : Derives (MLd p α) φ) :
    φ ∈ MLd p α := by
  rw [MLd_eq hp hp1] at h ⊢
  exact s096_MLF_normal hp hp1 h

/-- **S96(a)**: `ML^as ⊆ ML^d`. -/
theorem MLas_subset_MLd (hp : 0 ≤ p) (hp1 : p ≤ 1) : MLas p α ⊆ MLd p α := by
  rw [MLd_eq hp hp1]
  exact fun _ hφ => Tendsto.mono_left hφ densityFilter_le_atTop

/-- **S96(a)**: `ML^as ⊆ ML^as_A`. -/
theorem MLas_subset_MLasA (A : Set ℕ) : MLas p α ⊆ MLasA p A α :=
  fun _ hφ => Tendsto.mono_left hφ inf_le_left

/-- **S96(a)**: `A ⊆ B` implies `ML^as_B ⊆ ML^as_A`. -/
theorem MLasA_anti {A B : Set ℕ} (hAB : A ⊆ B) : MLasA p B α ⊆ MLasA p A α :=
  fun _ hφ => Tendsto.mono_left hφ (inf_le_inf_left _ (principal_mono.2 hAB))

end a

/-! ## (b) -/

/-- `χ_ℱ` lies in the logic along `L ≤ atTop` once `Pr(𝒢_n ↠ ℱ) → 0` along `L`. -/
lemma s096_chi_mem (hp0 : 0 < p) (hp1 : p ≤ 1) {L : Filter ℕ} (hL : L ≤ atTop) {S : Type*}
    [Fintype S] (RF : S → S → Prop)
    (h : Tendsto (fun n => prob p (fun E : Config n => MapsOnto (rel E) RF)) L (𝓝 0)) :
    chi RF ∈ s096_MLF p L S := by
  have hp := hp0.le
  set a : ℕ → ℝ := fun n => prob p (fun E : Config n => ¬ ValidOn (rel E) (chi RF))
  set b : ℕ → ℝ := fun n => prob p (fun E : Config n => MapsOnto (rel E) RF)
  set t : ℕ → ℝ := fun n => prob p (fun E : Config n => ¬ TwoStepComplete (rel E))
  have ht : Tendsto t L (𝓝 0) := (tendsto_prob_not_twoStep hp hp1 hp0).mono_left hL
  have hPa : ∀ n, Pn p n (chi RF) = 1 - a n := fun n => by
    have := prob_add_not (p := p) (fun E : Config n => ValidOn (rel E) (chi RF))
    simp only [Pn, a]; linarith
  have hab : ∀ n, 1 ≤ n → a n ≤ b n + t n := fun n hn => by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine (prob_mono hp hp1 fun E h => ?_).trans (prob_or_le hp hp1 _ _)
    by_cases h2 : TwoStepComplete (rel E)
    · exact Or.inl ((lemma_2_2 (rel E) h2 RF).1 h)
    · exact Or.inr h2
  have ha : Tendsto a L (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using h.add ht) (Eventually.of_forall fun n => prob_nonneg hp hp1 _)
      (by filter_upwards [hL (eventually_ge_atTop 1)] with n hn using hab n hn)
  have : Tendsto (fun n => 1 - a n) L (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ha
  exact this.congr fun n => (hPa n).symm

/-- (b) for every filter `L ≤ atTop`: a finite frame with a central point validates the logic
along `L` iff `Pr(𝒢_n ↠ ℱ)` does not tend to `0` along `L`. -/
theorem s096_validates_iff (hp0 : 0 < p) (hp1 : p ≤ 1) {L : Filter ℕ} (hL : L ≤ atTop)
    {S : Type} [Fintype S] {RF : S → S → Prop} {x : S} (hx : IsCentral RF x) :
    (∀ (α : Type) (φ : Formula α), φ ∈ s096_MLF p L α → ValidOn RF φ) ↔
      ¬ Tendsto (fun n => prob p (fun E : Config n => MapsOnto (rel E) RF)) L (𝓝 0) := by
  constructor
  · intro h habs
    have : Nonempty S := ⟨x⟩
    have hrefute : ¬ ValidOn RF (chi RF) := (lemma_2_2 RF hx.twoStepComplete RF).2
      ⟨id, Function.surjective_id, ⟨fun _ _ h => h, fun u t h => ⟨t, h, rfl⟩⟩⟩
    exact hrefute (h S (chi RF) (s096_chi_mem hp0 hp1 hL RF habs))
  · intro hna α φ hφ
    by_contra hnv
    apply hna
    have hle : ∀ n, prob p (fun E : Config n => MapsOnto (rel E) RF) ≤ 1 - Pn p n φ := by
      intro n
      have hsum := prob_add_not (p := p) (fun E : Config n => ValidOn (rel E) φ)
      have : prob p (fun E : Config n => MapsOnto (rel E) RF) ≤
          prob p (fun E : Config n => ¬ ValidOn (rel E) φ) :=
        prob_mono hp0.le hp1 fun E hm hv => hnv (ValidOn.of_mapsOnto hm hv)
      unfold Pn
      linarith
    have hlim : Tendsto (fun n => 1 - Pn p n φ) L (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (show Tendsto _ L (𝓝 1) from hφ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => prob_nonneg hp0.le hp1 _) hle

/-- **S96(b)**, first half: `ℱ ⊨ ML^as_A` iff `Pr(𝒢_n ↠ ℱ)` does not tend to `0` along `A`. -/
theorem S096b_MLasA (hp0 : 0 < p) (hp1 : p ≤ 1) (A : Set ℕ) {S : Type} [Fintype S]
    {RF : S → S → Prop} {x : S} (hx : IsCentral RF x) :
    (∀ (α : Type) (φ : Formula α), φ ∈ MLasA p A α → ValidOn RF φ) ↔
      ¬ Tendsto (fun n => prob p (fun E : Config n => MapsOnto (rel E) RF))
        (atTop ⊓ 𝓟 A) (𝓝 0) :=
  s096_validates_iff hp0 hp1 inf_le_left hx

/-- **S96(b)**, second half: `ℱ ⊨ ML^d` iff there is no set of sizes of density `1` along which
`Pr(𝒢_n ↠ ℱ)` tends to `0`. -/
theorem S096b_MLd (hp0 : 0 < p) (hp1 : p ≤ 1) {S : Type} [Fintype S]
    {RF : S → S → Prop} {x : S} (hx : IsCentral RF x) :
    (∀ (α : Type) (φ : Formula α), φ ∈ MLd p α → ValidOn RF φ) ↔
      ¬ ∃ B, DensityOne B ∧ Tendsto (fun n => prob p (fun E : Config n => MapsOnto (rel E) RF))
        (atTop ⊓ 𝓟 B) (𝓝 0) := by
  rw [← tendsto_densityFilter_iff, ← s096_validates_iff hp0 hp1 densityFilter_le_atTop hx]
  simp only [MLd_eq hp0.le hp1]

/-- **S96(b)**, second half, in the equivalent form of the statement file: `ℱ ⊨ ML^d` iff for
some `ε > 0` the set of sizes with `Pr(𝒢_n ↠ ℱ) ≥ ε` does not have density `0`. -/
theorem S096b_MLd' (hp0 : 0 < p) (hp1 : p ≤ 1) {S : Type} [Fintype S]
    {RF : S → S → Prop} {x : S} (hx : IsCentral RF x) :
    (∀ (α : Type) (φ : Formula α), φ ∈ MLd p α → ValidOn RF φ) ↔
      ∃ ε > 0, ¬ DensityZero {n | ε ≤ prob p (fun E : Config n => MapsOnto (rel E) RF)} := by
  rw [S096b_MLd hp0 hp1 hx, s096_standard_fact _ fun n => prob_nonneg hp0.le hp1 _]
  push Not
  rfl

end Modal.Random
