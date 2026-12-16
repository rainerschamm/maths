import Maths.Random.S185Part
import Maths.Random.S184Glue
import Maths.Random.S100Harris

/-!
# S185, part 2: the good event with leaf groups, its probability, and the partition

Monograph chapter 6 (`\stno{185}`), statement file `185-determined-schemes-with-leaf-groups.md`.

The frame `F̂` (`RFh`, on `Option (Fin m)`) is `F` with every leaf group merged into one leaf; it
has a plain determined scheme `sc`, and `r g ≥ 1` is the number of leaves that the point `g` of
`F̂` stands for (`r g ≥ 2` only for leaves: the groups). A configuration is one of `F̂`
(`s062Cfg`, sizes `k`), the group `g` being one cluster `ω g`.

* `s185Parts`: the book's (R2) for the parts: every point to which (R2) for `g` applies (it lies
  in no cluster `c` with `c ↛ g`) sends an arrow into each part `s185part (ω g) (r g) j`.
* `s185Good`: the event of Theorem 184 for `F̂` (`s184Good`) and the part requirements. (The
  book replaces (R2) for `X` by (R2) for the parts; keeping both is the same event.)
* `s185D`: the data `s184D` with this good event; `s185_valid` (Lemma A(a): the good event implies
  the old one, so uniqueness given the seed is the old one).
* `s185_pr_good_ge`: `Pr(G_ω ∧ parts) ≥ (1 - η) Pr(G_ω)` with
  `η = n ∑_{g : r g ≥ 2} r g q^{⌊k_g / r_g⌋}`, by Harris's inequality (the part requirements
  and `G_ω` are both increasing in the arrows of the part requirements, which are not forbidden)
  and a union bound.
* `s185_mapsOnto`: Lemma A(b), the partition of `F` from a good configuration of `F̂`: the
  `j`-th leaf of the group `g` gets the `j`-th part of `ω g`.
* `s185_eta_tendsto`: `η → 0` for the sizes of Theorem 184 when every group source `Y` has
  window start `a_Y` with `r < 2^{a_Y}` (then `|X| = ⌊β_Y L⌋ > 2^{a_Y} L - 1` and every part has
  at least `(2^{a_Y}/r) L - 2` points).
-/

namespace Modal.Random

open Finset Filter Topology

variable {m n : ℕ}

/-! ## The good event -/

/-- The part requirements of the groups. -/
def s185Parts (RF : Option (Fin m) → Option (Fin m) → Prop) (r : Fin m → ℕ)
    (ω : Fin m → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ u g, 2 ≤ r g → s184App RF ω u (g, true) →
    ∀ j < r g, ∃ w ∈ s185part (ω g) (r g) j, x (u, w) = true

/-- **The event `G_ω` of Theorem 185.** -/
def s185Good (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF] (sc : S184Scheme m)
    (r : Fin m → ℕ) (ω : Fin m → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  s184Good RF sc ω x ∧ s185Parts RF r ω x

/-- **The data of Theorem 185** with sizes `k`: those of Theorem 184 for `F̂`, with the good
event `s185Good`. -/
noncomputable def s185D (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (sc : S184Scheme m) (r : Fin m → ℕ) (n : ℕ) (k : Fin m → ℕ) : S062Data n m (s184R sc) where
  s := k
  a0 := sc.s
  rq := s184rq sc
  A := s184A RF
  Good := s185Good RF sc r

variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {sc : S184Scheme m}

/-- **Lemma A(a)** with groups: the data are valid. -/
theorem s185_valid (hsc : S184IsScheme RF sc) (r : Fin m → ℕ) (n : ℕ) (k : Fin m → ℕ) :
    (s185D RF sc r n k).Valid := by
  have h := s184_valid hsc n k
  exact
    { rq_inj := h.rq_inj
      A_sub := h.A_sub
      ind_sub := h.ind_sub
      good_A := fun ω hω x hG => h.good_A ω hω x hG.1
      good_E := fun ω hω x hG => h.good_E ω hω x hG.1
      uniq := fun ω hω ω' hω' x hG hG' => h.uniq ω hω ω' hω' x hG.1 hG'.1
      close := h.close }

/-! ## The probability of one configuration -/

/-- The arrows of the part requirements. -/
noncomputable def s185K (RF : Option (Fin m) → Option (Fin m) → Prop) (r : Fin m → ℕ)
    (ω : Fin m → Finset (Fin n)) : Finset (Fin n × Fin n) := by
  classical
  exact univ.filter fun i => ∃ g, 2 ≤ r g ∧ s184App RF ω i.1 (g, true) ∧ i.2 ∈ ω g

omit [DecidableRel RF] in
lemma s185_mem_K {r : Fin m → ℕ} {ω : Fin m → Finset (Fin n)} {i : Fin n × Fin n} :
    i ∈ s185K RF r ω ↔ ∃ g, 2 ≤ r g ∧ s184App RF ω i.1 (g, true) ∧ i.2 ∈ ω g := by
  classical
  simp [s185K]

/-- The arrows of the part requirements are not forbidden. -/
lemma s185_K_notA {k : Fin m → ℕ} {r : Fin m → ℕ} {ω : Fin m → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) {i : Fin n × Fin n} (hi : i ∈ s185K RF r ω) : i ∉ s184A RF ω := by
  obtain ⟨u, w⟩ := i
  obtain ⟨g, -, happ, hw⟩ := s185_mem_K.1 hi
  intro hA
  obtain ⟨a, b, hab, ha, hb⟩ := s184_mem_A.1 hA
  have h1 := happ a ha
  simp only [↓reduceIte] at h1
  rw [s184_eq_of_mem hω hb hw] at hab
  exact hab h1

lemma s185_upd_true {x : Fin n × Fin n → Bool} {i j : Fin n × Fin n}
    (h : Function.update x i false j = true) : Function.update x i true j = true := by
  by_cases hj : j = i
  · subst hj; simp
  · rw [Function.update_of_ne hj] at h ⊢; exact h

omit [DecidableRel RF] in
lemma s185_parts_dep (r : Fin m → ℕ) (ω : Fin m → Finset (Fin n)) :
    DependsOn (s185Parts RF r ω) ↑(s185K RF r ω) := by
  have key : ∀ x y : Fin n × Fin n → Bool, (∀ i ∈ (↑(s185K RF r ω) : Set _), x i = y i) →
      s185Parts RF r ω x → s185Parts RF r ω y := by
    intro x y hxy hx u g hg happ j hj
    obtain ⟨w, hw, hx'⟩ := hx u g hg happ j hj
    refine ⟨w, hw, ?_⟩
    rw [← hxy (u, w) (Finset.mem_coe.2 (s185_mem_K.2 ⟨g, hg, happ, s185_part_sub _ _ _ hw⟩))]
    exact hx'
  intro x y hxy
  exact ⟨key x y hxy, key y x fun i hi => (hxy i hi).symm⟩

omit [DecidableRel RF] in
lemma s185_parts_incr (r : Fin m → ℕ) (ω : Fin m → Finset (Fin n)) :
    s100Incr (s185K RF r ω) (s185Parts RF r ω) := by
  intro x i _ hx u g hg happ j hj
  obtain ⟨w, hw, hx'⟩ := hx u g hg happ j hj
  exact ⟨w, hw, s185_upd_true hx'⟩

lemma s185_good_decr {k : Fin m → ℕ} (r : Fin m → ℕ) {ω : Fin m → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) :
    s100Decr (s185K RF r ω) (fun x => ¬ s184Good RF sc ω x) := by
  intro x i hi hx hG
  refine hx ⟨fun i' hi' => ?_, fun u r' happ => ?_⟩
  · have hne : i' ≠ i := fun h => s185_K_notA hω hi (h ▸ hi')
    have := hG.1 i' hi'
    rw [Function.update_of_ne hne] at this ⊢; exact this
  · obtain ⟨j, hj, hx'⟩ := hG.2 u r' happ
    exact ⟨j, hj, s185_upd_true hx'⟩

/-- `η = n ∑_{g : r g ≥ 2} r_g q^{⌊k_g/r_g⌋}`. -/
noncomputable def s185η (q : ℝ) (r k : Fin m → ℕ) (n : ℕ) : ℝ :=
  ∑ g, if 2 ≤ r g then (n : ℝ) * r g * q ^ (k g / r g) else 0

lemma s185_η_nonneg {q : ℝ} (hq : 0 ≤ q) (r k : Fin m → ℕ) (n : ℕ) : 0 ≤ s185η q r k n :=
  Finset.sum_nonneg fun g _ => by split_ifs <;> positivity

omit [DecidableRel RF] in
/-- The part requirements fail with probability at most `η`. -/
theorem s185_pr_parts_ge {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) {k : Fin m → ℕ} (r : Fin m → ℕ)
    {ω : Fin m → Finset (Fin n)} (hω : ω ∈ s062Cfg n k) :
    1 - s185η (1 - p) r k n ≤ pr p (s185Parts RF r ω) := by
  classical
  set q := 1 - p with hq
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  set S := (univ : Finset (Fin n)) ×ˢ
    ((univ.filter fun g : Fin m => 2 ≤ r g).sigma fun g => range (r g)) with hS
  set B : Fin n × (Σ _ : Fin m, ℕ) → Finset (Fin n × Fin n) :=
    fun t => {t.1} ×ˢ s185part (ω t.2.1) (r t.2.1) t.2.2
  have hsub : ∀ x, ¬ s185Parts RF r ω x → ∃ t ∈ S, ∀ i ∈ B t, x i = false := by
    intro x hx
    simp only [s185Parts, not_forall, not_exists, not_and] at hx
    obtain ⟨u, g, hg, -, j, hj, h⟩ := hx
    refine ⟨(u, ⟨g, j⟩), ?_, fun i hi => ?_⟩
    · simp [hS, hg, hj]
    · obtain ⟨h1, h2⟩ := mem_product.1 hi
      rw [mem_singleton] at h1
      have := h i.2 h2
      rw [show i = (u, i.2) from Prod.ext h1 rfl]
      simpa using this
  have hcard : ∀ t ∈ S, (k t.2.1 / r t.2.1) ≤ (B t).card := by
    intro t ht
    simp only [hS, mem_product, mem_sigma, mem_filter, mem_univ, true_and, mem_range] at ht
    simp only [B, card_product, card_singleton, one_mul]
    have := s185_part_card (ω t.2.1) ht.2
    rwa [(s062_mem_cfg.1 hω).1] at this
  have hb : pr p (fun x => ¬ s185Parts RF r ω x) ≤ s185η q r k n := by
    calc pr p (fun x => ¬ s185Parts RF r ω x)
        ≤ pr p (fun x => ∃ t ∈ S, ∀ i ∈ B t, x i = false) := pr_mono hp hp1 hsub
      _ ≤ ∑ t ∈ S, pr p (fun x => ∀ i ∈ B t, x i = false) := pr_exists_le hp hp1 _ _
      _ ≤ ∑ t ∈ S, q ^ (k t.2.1 / r t.2.1) := by
          refine Finset.sum_le_sum fun t ht => ?_
          rw [pr_allFalse]
          exact pow_le_pow_of_le_one hq0 hq1 (hcard t ht)
      _ = s185η q r k n := by
          rw [hS, Finset.sum_product]
          simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [Finset.sum_sigma, s185η, Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr rfl fun g _ => ?_
          simp only [Finset.sum_const, card_range, nsmul_eq_mul]
          ring
  have := pr_add_not (p := p) (s185Parts RF r ω)
  linarith

/-- **The probability of one configuration**: `(1 - η) Pr(G_ω) ≤ Pr(G_ω ∧ parts)`. -/
theorem s185_pr_good_ge {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) {k : Fin m → ℕ} (r : Fin m → ℕ)
    {ω : Fin m → Finset (Fin n)} (hω : ω ∈ s062Cfg n k) :
    (1 - s185η (1 - p) r k n) * pr p (s184Good RF sc ω) ≤ pr p (s185Good RF sc r ω) := by
  classical
  set P := s185Parts RF r ω
  set G := s184Good RF sc ω
  have hH := s100_harris hp hp1 (s185K RF r ω) P (fun x => ¬ G x) (s185_parts_dep r ω)
    (s185_parts_incr r ω) (s185_good_decr r hω)
  have h1 := s100_pr_add_compl (p := p) G P
  have h2 := pr_add_not (p := p) G
  have hcomm : pr p (s185Good RF sc r ω) = pr p (fun x => G x ∧ P x) := rfl
  have hPG : pr p P * pr p G ≤ pr p (s185Good RF sc r ω) := by
    rw [hcomm]
    have e : pr p (fun x => ¬ G x ∧ P x) = pr p (fun x => P x ∧ ¬ G x) :=
      pr_congr fun x => and_comm
    nlinarith [pr_nonneg hp hp1 P]
  exact le_trans (mul_le_mul_of_nonneg_right (s185_pr_parts_ge hp hp1 r hω)
    (pr_nonneg hp hp1 G)) hPG

/-! ## The partition -/

section partition

variable {m' : ℕ} {RF' : Option (Fin m') → Option (Fin m') → Prop}

/-- The clusters of `F`: the `idx a`-th part of the cluster of `π a`. -/
def s185ωF (π : Fin m' → Fin m) (idx : Fin m' → ℕ) (r : Fin m → ℕ) (ω : Fin m → Finset (Fin n))
    (a : Fin m') : Finset (Fin n) :=
  s185part (ω (π a)) (r (π a)) (idx a)

/-- **Lemma A(b)** with groups: a good configuration of `F̂` with clusters of at least `r`
points gives a partition of `F`. -/
theorem s185_mapsOnto (hsc : S184IsScheme RF sc) (π : Fin m' → Fin m) (idx : Fin m' → ℕ)
    (r : Fin m → ℕ) (hF : ∀ a b, RF' a b ↔ RF (a.map π) (b.map π))
    (hidx : ∀ a, idx a < r (π a)) (hinj : ∀ a b, π a = π b → idx a = idx b → a = b)
    (hsurj : ∀ g, ∀ j < r g, ∃ a, π a = g ∧ idx a = j) (hr1 : ∀ g, 1 ≤ r g)
    {k : Fin m → ℕ} {ω : Fin m → Finset (Fin n)} (hω : ω ∈ s062Cfg n k)
    {x : Fin n × Fin n → Bool} (hG : s185Good RF sc r ω x) (hk : ∀ g, r g ≤ k g)
    (hA : ∃ v, v ∉ s062U ω) (hout : ∀ u, ∃ v ∉ s062U ω, x (u, v) = true) :
    Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RF' := by
  classical
  set X := s185ωF π idx r ω with hXdef
  have hXsub : ∀ a, X a ⊆ ω (π a) := fun a => s185_part_sub _ _ _
  have hX : ∀ a b, a ≠ b → Disjoint (X a) (X b) := by
    intro a b hab
    by_cases hp : π a = π b
    · have hi : idx a ≠ idx b := fun h => hab (hinj a b hp h)
      simp only [hXdef, s185ωF, hp]
      exact s185_part_disj _ _ hi
    · exact ((s062_mem_cfg.1 hω).2 _ _ hp).mono (hXsub a) (hXsub b)
  have hcov : ∀ g u, u ∈ ω g → ∃ a, π a = g ∧ u ∈ X a := by
    intro g u hu
    obtain ⟨j, hj, hu'⟩ := s185_part_cover (r := r g) (by have := hr1 g; omega) hu
    obtain ⟨a, rfl, rfl⟩ := hsurj g j hj
    exact ⟨a, rfl, hu'⟩
  have hne : ∀ a, (X a).Nonempty := by
    intro a
    rw [← Finset.card_pos]
    have h1 := s185_part_card (ω (π a)) (hidx a)
    rw [(s062_mem_cfg.1 hω).1] at h1
    have h2 : 1 ≤ k (π a) / r (π a) :=
      (Nat.one_le_div_iff (by have := hr1 (π a); omega)).2 (hk (π a))
    exact lt_of_lt_of_le h2 h1
  have hnone : ∀ v, v ∉ s062U ω → s059toF X v = none := fun v hv =>
    s059toF_none fun i hi => hv (s062_sub_U ω _ (hXsub i hi))
  -- the cluster of `F̂` of a point of `X a`
  have hmapF : ∀ u, (s059toF X u).map π = none ∨
      ∃ a, s059toF X u = some a ∧ u ∈ X a := by
    intro u
    rcases h : s059toF X u with _ | a
    · exact Or.inl rfl
    · exact Or.inr ⟨a, rfl, (s059toF_eq_some hX u a).1 h⟩
  refine s059_mapsOnto_toF RF' x X hX hne ?_ ?_ ?_
  · obtain ⟨v, hv⟩ := hA
    exact ⟨v, fun i hi => hv (s062_sub_U ω _ (hXsub i hi))⟩
  · intro u v h
    rw [hF] at h
    rcases hu : s059toF X u with _ | a
    · rw [hu] at h; exact absurd (hsc.central _).1 h
    rcases hv : s059toF X v with _ | b
    · rw [hv] at h; exact absurd (hsc.central _).2 h
    rw [hu, hv] at h
    exact hG.1.1 _ (s184_mem_A.2 ⟨π a, π b, h, hXsub a ((s059toF_eq_some hX u a).1 hu),
      hXsub b ((s059toF_eq_some hX v b).1 hv)⟩)
  · intro u t ht
    rcases t with _ | c
    · obtain ⟨v, hv, hx⟩ := hout u
      exact ⟨v, hnone v hv, hx⟩
    · set g := π c
      have happ : s184App RF ω u (g, true) := by
        intro c' hc'
        simp only [↓reduceIte]
        obtain ⟨a', rfl, ha'⟩ := hcov c' u hc'
        rw [s059toF_some hX ha', hF] at ht
        exact ht
      by_cases h2 : 2 ≤ r g
      · obtain ⟨w, hw, hx⟩ := hG.2 u g h2 happ (idx c) (hidx c)
        exact ⟨w, s059toF_some hX hw, hx⟩
      · have hr : r g = 1 := by have := hr1 g; omega
        have hic : idx c = 0 := by have h' : idx c < r g := hidx c; omega
        obtain ⟨r', hr'⟩ := s184_rq_surj sc (tb := (g, true)) (Or.inl rfl)
        have happ' : s184App RF ω u (s184rq sc r') := by rw [hr']; exact happ
        obtain ⟨i, hi, hx⟩ := hG.1.2 u r' happ'
        simp only [s062H, hr', ↓reduceIte, mem_product, mem_singleton] at hi
        have hw : i.2 ∈ X c := by
          simp only [hXdef, s185ωF, hic]
          rw [show r (π c) = 1 from hr, s185_part_one]
          exact hi.2
        refine ⟨i.2, s059toF_some hX hw, ?_⟩
        rw [show (u, i.2) = i from Prod.ext hi.1.symm rfl]; exact hx

end partition

/-! ## `η → 0` -/

/-- **`η → 0`** for the sizes of Theorem 184 when every group source `Y` has `r < 2^{a_Y}`. -/
theorem s185_eta_tendsto (sc : S184Scheme m) (a : Fin m → ℝ) (r : Fin m → ℕ)
    (hr : ∀ g, 2 ≤ r g → ¬ sc.Crit g ∧ (r g : ℝ) < (2 : ℝ) ^ a (sc.par g)) :
    Tendsto (fun n => s185η (1 - 1 / 2) r (s184k sc a n) n) atTop (𝓝 0) := by
  have hsum : Tendsto (fun n => s185η (1 - 1 / 2) r (s184k sc a n) n) atTop
      (𝓝 (∑ _g : Fin m, (0 : ℝ))) := by
    refine tendsto_finsetSum _ fun g _ => ?_
    by_cases h2 : 2 ≤ r g
    · simp only [h2, ↓reduceIte]
      obtain ⟨hcrit, hlt⟩ := hr g h2
      set Y := sc.par g
      set R : ℝ := ((r g : ℕ) : ℝ) with hR
      have hR2 : (2 : ℝ) ≤ R := by rw [hR]; exact_mod_cast h2
      set c : ℝ := (2 : ℝ) ^ a Y / R with hc
      have hc1 : 1 < c := by rw [hc, one_lt_div (by linarith)]; exact hlt
      have hlim := s062_tendsto_L_pow 0 (b := c - 1) (by linarith) (4 * R)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun n => by positivity) ?_
      filter_upwards [s184_facts sc a] with n F
      have hYc := (s184_crit_par hcrit).2
      have hβ := F.crit_β Y hYc
      have hβ1 : 1 ≤ s184β a Y n := by linarith [hβ.1]
      have hk := (F.leaf2 g hcrit hβ1).2
      set L := s059L n with hL
      have hL0 : 0 ≤ L := by linarith [F.L2]
      set K := s184k sc a n g
      set N := K / r g
      -- `K ≤ r (N + 1)`
      have hKN : (K : ℝ) ≤ R * (N + 1) := by
        have h := Nat.div_add_mod K (r g)
        have hm := Nat.mod_lt K (show 0 < r g by omega)
        have : K ≤ r g * (N + 1) := by
          change K ≤ r g * (K / r g + 1)
          rw [Nat.mul_add, Nat.mul_one]
          omega
        rw [hR]; exact_mod_cast this
      have hNlo : c * L - 2 ≤ (N : ℝ) := by
        have h1 : (2 : ℝ) ^ a Y * L ≤ s184β a Y n * L :=
          mul_le_mul_of_nonneg_right hβ.1.le hL0
        have h2 : c * L * R = (2 : ℝ) ^ a Y * L := by
          rw [hc]; field_simp
        have h3 : c * L * R - 1 ≤ R * (N + 1) := by linarith
        have h4 : c * L - 1 / R - 1 ≤ N := by
          have : (c * L * R - 1) / R ≤ N + 1 := by
            rw [div_le_iff₀ (by linarith)]; linarith
          have e : (c * L * R - 1) / R = c * L - 1 / R := by field_simp
          linarith
        have : 1 / R ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      have hn1 := F.n1
      have hpow : (n : ℝ) * (1 - 1 / 2 : ℝ) ^ N ≤ 4 * (2 : ℝ) ^ (-((c - 1) * L)) := by
        rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, s059_half_pow, ← s059_two_pow_L hn1,
          ← Real.rpow_add (by norm_num)]
        have e4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        rw [e4, ← Real.rpow_add (by norm_num)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [← hL]; nlinarith)
      have hR0 : 0 ≤ R := by linarith
      calc (n : ℝ) * (r g : ℝ) * (1 - 1 / 2 : ℝ) ^ (s184k sc a n g / r g)
          = R * ((n : ℝ) * (1 - 1 / 2 : ℝ) ^ N) := by rw [hR]; ring
        _ ≤ R * (4 * (2 : ℝ) ^ (-((c - 1) * L))) := mul_le_mul_of_nonneg_left hpow hR0
        _ = 4 * R * (L ^ 0 * (2 : ℝ) ^ (-((c - 1) * L))) := by ring
    · simp only [h2, ↓reduceIte]
      exact tendsto_const_nhds
  simpa using hsum

/-- Eventually every cluster of `F̂` has at least `r` points. -/
lemma s185_r_le_k (sc : S184Scheme m) (a : Fin m → ℝ) (r : Fin m → ℕ) (hr1 : ∀ g, 1 ≤ r g)
    (hr : ∀ g, 2 ≤ r g → ¬ sc.Crit g ∧ (r g : ℝ) < (2 : ℝ) ^ a (sc.par g)) :
    ∀ᶠ n in atTop, ∀ g, r g ≤ s184k sc a n g := by
  filter_upwards [s184_facts sc a] with n F g
  by_cases h2 : 2 ≤ r g
  · obtain ⟨hcrit, hlt⟩ := hr g h2
    have hYc := (s184_crit_par hcrit).2
    have hβ := F.crit_β (sc.par g) hYc
    have hR : (2 : ℝ) ≤ (r g : ℝ) := by exact_mod_cast h2
    have hβ1 : 1 ≤ s184β a (sc.par g) n := by linarith [hβ.1]
    have hk := (F.leaf2 g hcrit hβ1).2
    have hL := F.L2
    have h1 : (r g : ℝ) * s059L n < s184β a (sc.par g) n * s059L n :=
      mul_lt_mul_of_pos_right (hlt.trans hβ.1) (by linarith)
    have : (r g : ℝ) ≤ s184k sc a n g := by nlinarith
    exact_mod_cast this
  · have := F.k1 g
    have := hr1 g
    omega

end Modal.Random
