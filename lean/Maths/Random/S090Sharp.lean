import Maths.Random.S090Expo
import Maths.Random.S090Sums

/-!
# S90: the sum over the sizes for a set that is sharply bounded with leaves

The pointwise bound of `S090Data.W` (`Maths/Random/S090Defs.lean`) by a product of factors of
the points, and the sum over the sizes: the pendants are summed out (`s088_pendants`), then the
chosen pendants of capped leaves, then the leaves and the representatives of merged leaves
(`s090_hang` with the bounds of `Maths/Random/S090Sums.lean`); every core point is then a
weighted index of Lemma 87 (weight `1 - Θ`, `1/2` or `1/(1+m)`), and the paid points are summed
by `s090_paid_sum`.
-/

namespace Modal.Random

open Finset
open scoped Nat

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

namespace S090Data

variable (d : S090Data V)

open Classical in
/-- Core points whose cost is the line `Θ < 1` (or that have no leaf). -/
noncomputable def Pl (p : ℝ) : Finset V :=
  d.R0.filter fun t => t ∉ d.Mg ∧ d.Θ (1 - p) t < 1 ∧
    d.δ t = s090lg (1 - p) (1 / (1 - d.Θ (1 - p) t))

variable (RF) in
open Classical in
/-- Core points whose cost is the line of a capped leaf (and not the line `Θ < 1`). -/
noncomputable def Cap (S : Finset V) (p : ℝ) : Finset V :=
  (d.R0.filter fun t => t ∉ d.Mg ∧ ∃ l, s090leaves d.Lf d.α t = {l} ∧ l ∈ s088Forced RF S ∧
    (∃ w ∈ d.U, d.α w = l ∧ w ∈ s088Forced RF S) ∧ d.δ t = s090lg (1 - p) 4) \ d.Pl p

variable (RF) in
/-- The remaining core points outside `Mg`: their cost is the line of a tied leaf. -/
noncomputable def Tie (S : Finset V) (p : ℝ) : Finset V :=
  (d.R0 \ d.Mg) \ (d.Pl p ∪ d.Cap RF S p)

variable (RF) in
open Classical in
/-- The capped leaves. -/
noncomputable def CapL (S : Finset V) (p : ℝ) : Finset V :=
  d.Lf.filter fun l => d.α l ∈ d.Cap RF S p

variable (RF) in
open Classical in
/-- The chosen forced pendant of a capped leaf. -/
noncomputable def cw (S : Finset V) (l : V) : V :=
  if h : ∃ w ∈ d.U, d.α w = l ∧ w ∈ s088Forced RF S then h.choose else l

variable (RF) in
/-- The chosen pendants. -/
noncomputable def Wc (S : Finset V) (p : ℝ) : Finset V := (d.CapL RF S p).image (d.cw RF S)

end S090Data


/-- The forcing factor `e^{-n q^y}`. -/
noncomputable def s090e (p : ℝ) (n y : ℕ) : ℝ := Real.exp (-(n * (1 - p) ^ y))

namespace S090Data

variable (d : S090Data V)

variable (RF) in
open Classical in
/-- The factor of a leaf `h` that is not merged, of size `x`, on a core cluster of size `y`. -/
noncomputable def fL (S : Finset V) (p : ℝ) (n K1 : ℕ) (h : V) (x y : ℕ) : ℝ :=
  (n.choose x : ℝ) * (1 - p) ^ (x * y) * (1 - p) ^ (d.dcnt h * x) *
    (1 - p) ^ (d.mcnt h * (x - K1)) * (if h ∈ d.CapL RF S p then s090e p n x else 1)

/-- The factor of the representative of the merged leaves of `t`, of size `x`. -/
noncomputable def fR (p : ℝ) (n K1 : ℕ) (t : V) (x y : ℕ) : ℝ :=
  (n.choose x : ℝ) * (1 - p) ^ (x * y) *
    (1 - p) ^ (d.J t * (x - (s090leaves d.Lf d.α t).card * K1))

variable (RF) in
/-- The factor of a paid point. -/
noncomputable def fP (S : Finset V) (p : ℝ) (n K1 : ℕ) (u : V) (x : ℕ) : ℝ :=
  (n.choose x : ℝ) * (1 - p) ^ (d.dcnt u * (K1 * x)) *
    (1 - (1 - p) ^ x) ^ ((d.pins RF S u).card * K1)

/-- The factor of the core: Lemma 87's summand. -/
noncomputable def core (p : ℝ) (n : ℕ) (k : V → ℕ) : ℝ :=
  (∏ x ∈ d.R0, (n.choose (k x) : ℝ) * s090e p n (k x)) *
    (1 - p) ^ (∑ x ∈ d.R0, k x * k (d.σ x))

end S090Data


namespace S090Data

variable (d : S090Data V)

variable (RF) in
/-- The sum over the size of a chosen pendant `w` on a capped leaf of size `y`. -/
noncomputable def g2 (S : Finset V) (p : ℝ) (n K1 b : ℕ) (w : V) (y : ℕ) : ℝ :=
  ∑ x ∈ d.box RF S K1 b w, (n.choose x : ℝ) * (1 - p) ^ (x * y)

variable (RF) in
open Classical in
/-- The factor of a leaf or representative `h` once the chosen pendants are summed out. -/
noncomputable def f3 (S : Finset V) (p : ℝ) (n K1 b : ℕ) (h : V) (x y : ℕ) : ℝ :=
  if h ∈ d.ML then d.fR p n K1 (d.α h) x y
  else d.fL RF S p n K1 h x y *
    (if h ∈ d.CapL RF S p then d.g2 RF S p n K1 b (d.cw RF S h) x else 1)

variable (RF) in
open Classical in
/-- The bound for the sum over the size of a leaf or representative `h` on a core cluster of
size `y ≥ K₁`. -/
noncomputable def gL (S : Finset V) (p : ℝ) (n K1 b ks : ℕ) (h : V) (y : ℕ) : ℝ :=
  if K1 ≤ y then
    (if h ∈ d.ML then
      (((1 : ℝ) + (s090leaves d.Lf d.α (d.α h)).card) / (s090leaves d.Lf d.α (d.α h)).card) ^
        ((s090leaves d.Lf d.α (d.α h)).card * K1) *
        Real.exp ((s090leaves d.Lf d.α (d.α h)).card * (n * (1 - p) ^ y) /
          (1 + (s090leaves d.Lf d.α (d.α h)).card))
    else if d.α h ∈ d.Pl p then Real.exp (n * ((1 - p) ^ d.dcnt h * (1 - p) ^ y))
    else if d.α h ∈ d.Cap RF S p then 2 * 2 ^ ks * Real.exp (n * (1 - p) ^ y / 2)
    else 2 ^ K1 * (1 - p) ^ (d.dcnt h * K1) * Real.exp (n * (1 - p) ^ y / 2))
  else ∑ x ∈ d.box RF S K1 b h, d.f3 RF S p n K1 b h x y

end S090Data


/-- The constant of `s087_single_sum`. -/
noncomputable def s090C87 (ω : ℝ) (s : ℕ) (c0 L : ℝ) : ℝ :=
  (((⌈2 + 4 / ω⌉₊ + s : ℕ) : ℝ) * (2 * Real.exp ω) ^ (⌈2 + 4 / ω⌉₊ + s) + 2) *
    L ^ (2 * c0 * ((⌈2 + 4 / ω⌉₊ + s : ℕ) : ℝ))

namespace S090Data

variable (d : S090Data V)

open Classical in
/-- The weight of a core point as an index of Lemma 87. -/
noncomputable def ρc (p : ℝ) (t : V) : ℝ :=
  if t ∈ d.Mg then 1 / (1 + (s090leaves d.Lf d.α t).card)
  else if t ∈ d.Pl p then 1 - d.Θ (1 - p) t else 1 / 2

variable (RF) in
open Classical in
/-- The constant factor of a core point. -/
noncomputable def Xc (S : Finset V) (p : ℝ) (K1 ks : ℕ) (t : V) : ℝ :=
  if t ∈ d.Mg then
    (((1 : ℝ) + (s090leaves d.Lf d.α t).card) / (s090leaves d.Lf d.α t).card) ^
      ((s090leaves d.Lf d.α t).card * K1)
  else if t ∈ d.Pl p then 1
  else if t ∈ d.Cap RF S p then 2 * 2 ^ ks
  else 2 ^ K1 * (1 - p) ^ ((∑ l ∈ s090leaves d.Lf d.α t, d.dcnt l) * K1)

end S090Data


lemma f3_nonneg' {d : S090Data V} {S : Finset V} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {n K1 b : ℕ} (h : V) (x y : ℕ) : 0 ≤ d.f3 RF S p n K1 b h x y := by
  have hq0 : 0 ≤ 1 - p := by linarith
  unfold S090Data.f3 S090Data.fR S090Data.fL S090Data.g2 s090e
  split_ifs <;> first | positivity |
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)

lemma gL_nonneg {d : S090Data V} {S : Finset V} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {n K1 b ks : ℕ} (h : V) (y : ℕ) : 0 ≤ d.gL RF S p n K1 b ks h y := by
  have hq0 : 0 ≤ 1 - p := by linarith
  unfold S090Data.gL
  split_ifs <;> first | positivity | exact Finset.sum_nonneg fun _ _ => f3_nonneg' hp0 hp1 _ _ _

namespace S090Data.Valid

variable {d : S090Data V} {p : ℝ} {S : Finset V} (hd : d.Valid RF p S)
include hd

lemma cap_spec {t : V} (ht : t ∈ d.Cap RF S p) : t ∈ d.R0 ∧ t ∉ d.Mg ∧
    ∃ l, s090leaves d.Lf d.α t = {l} ∧ l ∈ s088Forced RF S ∧
      (∃ w ∈ d.U, d.α w = l ∧ w ∈ s088Forced RF S) ∧ d.δ t = s090lg (1 - p) 4 := by
  obtain ⟨h1, -⟩ := Finset.mem_sdiff.1 ht
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h1
  exact ⟨h1, h2⟩

lemma pl_spec {t : V} (ht : t ∈ d.Pl p) : t ∈ d.R0 ∧ t ∉ d.Mg ∧ d.Θ (1 - p) t < 1 ∧
    d.δ t = s090lg (1 - p) (1 / (1 - d.Θ (1 - p) t)) := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
  exact ⟨h1, h2⟩

lemma tie_spec {t : V} (ht : t ∈ d.Tie RF S p) : t ∈ d.R0 ∧ t ∉ d.Mg ∧
    ∃ l, s090leaves d.Lf d.α t = {l} ∧ l ∈ s088Forced RF S ∧
      1 ≤ d.dcnt l + d.mcnt l ∧ (1 - p) ^ (d.dcnt l + d.mcnt l) ≤ 1 / 2 ∧
      d.δ t = s090lg (1 - p) 4 - d.dcnt l := by
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 ht
  obtain ⟨hR, hM⟩ := Finset.mem_sdiff.1 h1
  have hnPl : t ∉ d.Pl p := fun h => h2 (Finset.mem_union_left _ h)
  have hnCap : t ∉ d.Cap RF S p := fun h => h2 (Finset.mem_union_right _ h)
  refine ⟨hR, hM, ?_⟩
  rcases hd.cost t hR with ⟨h, -⟩ | ⟨-, h | h | h | h⟩
  · exact absurd h hM
  · exfalso; apply hnPl
    refine Finset.mem_filter.2 ⟨hR, hM, ?_, ?_⟩
    · simp [S090Data.Θ, h.1]
    · simp [S090Data.Θ, h.1, h.2, s090lg]
  · exact absurd (Finset.mem_filter.2 ⟨hR, hM, h⟩) hnPl
  · exact absurd (Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨hR, hM, h⟩, hnPl⟩) hnCap
  · exact h

lemma cw_spec {l : V} (hl : l ∈ d.CapL RF S p) :
    d.cw RF S l ∈ d.U ∧ d.α (d.cw RF S l) = l ∧ d.cw RF S l ∈ s088Forced RF S := by
  obtain ⟨hlf, hcap⟩ := Finset.mem_filter.1 hl
  obtain ⟨-, -, l', hl', -, hw, -⟩ := hd.cap_spec hcap
  have hll : l = l' := by
    have : l ∈ s090leaves d.Lf d.α (d.α l) := Finset.mem_filter.2 ⟨hlf, rfl⟩
    rw [hl'] at this; exact Finset.mem_singleton.1 this
  subst hll
  have h : ∃ w ∈ d.U, d.α w = l ∧ w ∈ s088Forced RF S := hw
  simp only [S090Data.cw, h, ↓reduceDIte]
  obtain ⟨h1, h2, h3⟩ := h.choose_spec
  exact ⟨h1, h2, h3⟩

lemma box_sizes {K1 b : ℕ} (hK1 : 1 ≤ K1) {k : V → ℕ}
    (hk : k ∈ Fintype.piFinset (d.box RF S K1 b)) : d.Sizes RF S K1 k := by
  have hb := Fintype.mem_piFinset.1 hk
  have hnot : ∀ v, v ∉ d.ML → k v ∈ s088gBx S (s088Forced RF S) K1 b v := by
    intro v hv
    have := hb v
    have hR : v ∉ d.Reps := fun h => hv (S090Data.reps_sub_ML (fun t ht => hd.rep_mem ht) h)
    simpa [S090Data.box, hR, hv] using this
  refine ⟨fun v hv hML => ?_, fun v hv hML => ?_, fun t ht => ?_⟩
  · have := hnot v hML
    simp only [s088gBx, hd.forced_S hv, hv, ↓reduceIte, Finset.mem_Icc] at this
    exact this.1
  · have := hnot v hML
    simp only [s088gBx, hv, ↓reduceIte] at this
    split_ifs at this <;> simp only [Finset.mem_Icc] at this <;> omega
  · have := hb (d.rep t)
    have hR : d.rep t ∈ d.Reps := Finset.mem_image_of_mem _ ht
    simp only [S090Data.box, hR, ↓reduceIte, hd.rep_alpha ht, Finset.mem_Icc] at this
    exact this.1

lemma box_zero {K1 b : ℕ} {k : V → ℕ} (hk : k ∈ Fintype.piFinset (d.box RF S K1 b)) {v : V}
    (hv : v ∉ S ∨ v ∈ d.NR) : k v = 0 := by
  have := Fintype.mem_piFinset.1 hk v
  rcases hv with hv | hv
  · have hML : v ∉ d.ML := fun h => hv (hd.lf_S (hd.ML_lf h))
    have hR : v ∉ d.Reps := fun h => hML (S090Data.reps_sub_ML (fun t ht => hd.rep_mem ht) h)
    simpa [S090Data.box, hR, hML, s088gBx, hv] using this
  · obtain ⟨hML, hR⟩ := Finset.mem_sdiff.1 hv
    simpa [S090Data.box, hR, hML] using this

lemma pend_not_ML {u : V} (hu : u ∈ d.U) : d.α u ∉ d.ML := by
  intro h
  obtain ⟨hMg, hl⟩ := hd.ML_leaves h
  exact ((hd.merged _ hMg).2.1 _ hl).2 u hu rfl

lemma capL_sub {l : V} (hl : l ∈ d.CapL RF S p) :
    l ∈ d.Lf \ d.ML ∧ l ∈ s088Forced RF S := by
  obtain ⟨hlf, hcap⟩ := Finset.mem_filter.1 hl
  obtain ⟨-, hM, l', hl', hF, -⟩ := hd.cap_spec hcap
  have : l ∈ s090leaves d.Lf d.α (d.α l) := Finset.mem_filter.2 ⟨hlf, rfl⟩
  rw [hl'] at this
  rw [Finset.mem_singleton.1 this]
  rw [Finset.mem_singleton.1 this] at hlf
  refine ⟨Finset.mem_sdiff.2 ⟨hlf, fun h => ?_⟩, hF⟩
  have := (Finset.mem_filter.1 h).2
  have hα : d.α l' = d.α l := by
    have h2 : l' ∈ s090leaves d.Lf d.α (d.α l) := hl' ▸ Finset.mem_singleton_self l'
    exact (Finset.mem_filter.1 h2).2
  exact hM (hα ▸ this)

lemma cw_inj : Set.InjOn (d.cw RF S) ↑(d.CapL RF S p) := by
  intro l hl l' hl' h
  rw [← (hd.cw_spec hl).2.1, ← (hd.cw_spec hl').2.1, h]

lemma wc_sub : d.Wc RF S p ⊆ d.U := by
  intro w hw
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hw
  exact (hd.cw_spec hl).1

lemma S_cover {v : V} (hv : v ∈ S) : v ∈ d.R0 ∨ v ∈ d.Lf ∨ v ∈ d.U ∨ v ∈ d.Pd := by
  by_cases h : v ∈ d.R0
  · exact Or.inl h
  · have : v ∈ d.Lf ∪ d.U ∪ d.Pd := hd.roles ▸ Finset.mem_sdiff.2 ⟨hv, h⟩
    simp only [Finset.mem_union] at this
    tauto

lemma reps_ML {v : V} (hv : v ∈ d.Reps) : v ∈ d.ML :=
  S090Data.reps_sub_ML (fun t ht => hd.rep_mem ht) hv

open Classical in
/-- **The pointwise bound**: the binomials times the bound `W` are at most the product of the
factors of the core, the leaves, the representatives, the chosen pendants, the other pendants
and the paid points. -/
theorem pointwise (hp0 : 0 < p) (hp1 : p < 1) {n K1 b : ℕ} (hK1 : 1 ≤ K1) {k : V → ℕ}
    (hk : k ∈ Fintype.piFinset (d.box RF S K1 b)) :
    (∏ v, (n.choose (k v) : ℝ)) * d.W RF S p n k ≤
      d.core p n k * (∏ h ∈ d.Lf \ d.ML, d.fL RF S p n K1 h (k h) (k (d.α h))) *
        (∏ t ∈ d.Mg, d.fR p n K1 t (k (d.rep t)) (k t)) *
        (∏ w ∈ d.Wc RF S p, (n.choose (k w) : ℝ) * (1 - p) ^ (k w * k (d.α w))) *
        (∏ u ∈ d.U \ d.Wc RF S p, s088pend n (1 - p) (k u) (k (d.α u))) *
        ∏ u ∈ d.Pd, d.fP RF S p n K1 u (k u) := by
  have hs := hd.box_sizes hK1 hk
  have hq0 : 0 ≤ 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  set q := 1 - p with hqdef
  set LN := d.Lf \ d.ML with hLN
  set Wc := d.Wc RF S p with hWc
  set U' := d.U \ Wc with hU'
  set CapL := d.CapL RF S p with hCapL
  set C : V → ℝ := fun v => (n.choose (k v) : ℝ) with hCdef
  set e : ℕ → ℝ := fun y => s090e p n y with hedef
  have hWcU : Wc ⊆ d.U := hd.wc_sub
  -- membership facts
  have hLN1 : ∀ v ∈ LN, v ∈ d.Lf ∧ v ∉ d.ML := fun v hv => Finset.mem_sdiff.1 hv
  have hRepsLf : ∀ v ∈ d.Reps, v ∈ d.Lf := fun v hv => hd.ML_lf (hd.reps_ML hv)
  -- (a) the binomials
  have hC : ∏ v, C v = (∏ x ∈ d.R0, C x) * (∏ h ∈ LN, C h) * (∏ t ∈ d.Mg, C (d.rep t)) *
      (∏ w ∈ Wc, C w) * (∏ u ∈ U', C u) * ∏ u ∈ d.Pd, C u := by
    have d1 : Disjoint d.R0 LN := Finset.disjoint_left.2 fun v h1 h2 =>
      hd.lf_R0 (hLN1 v h2).1 h1
    have d2 : Disjoint (d.R0 ∪ LN) d.Reps := Finset.disjoint_left.2 fun v h1 h2 => by
      rcases Finset.mem_union.1 h1 with h1 | h1
      · exact hd.lf_R0 (hRepsLf v h2) h1
      · exact (hLN1 v h1).2 (hd.reps_ML h2)
    have d3 : Disjoint (d.R0 ∪ LN ∪ d.Reps) Wc := Finset.disjoint_left.2 fun v h1 h2 => by
      have hu := hWcU h2
      rcases Finset.mem_union.1 h1 with h1 | h1
      · rcases Finset.mem_union.1 h1 with h1 | h1
        · exact hd.u_R0 hu h1
        · exact hd.lf_not_u (hLN1 v h1).1 hu
      · exact hd.lf_not_u (hRepsLf v h1) hu
    have d4 : Disjoint (d.R0 ∪ LN ∪ d.Reps ∪ Wc) U' := Finset.disjoint_left.2 fun v h1 h2 => by
      obtain ⟨hu, hnw⟩ := Finset.mem_sdiff.1 h2
      rcases Finset.mem_union.1 h1 with h1 | h1
      · rcases Finset.mem_union.1 h1 with h1 | h1
        · rcases Finset.mem_union.1 h1 with h1 | h1
          · exact hd.u_R0 hu h1
          · exact hd.lf_not_u (hLN1 v h1).1 hu
        · exact hd.lf_not_u (hRepsLf v h1) hu
      · exact hnw h1
    have d5 : Disjoint (d.R0 ∪ LN ∪ d.Reps ∪ Wc ∪ U') d.Pd :=
      Finset.disjoint_left.2 fun v h1 h2 => by
      rcases Finset.mem_union.1 h1 with h1 | h1
      · rcases Finset.mem_union.1 h1 with h1 | h1
        · rcases Finset.mem_union.1 h1 with h1 | h1
          · rcases Finset.mem_union.1 h1 with h1 | h1
            · exact hd.pd_R0 h2 h1
            · exact hd.lf_not_pd (hLN1 v h1).1 h2
          · exact hd.lf_not_pd (hRepsLf v h1) h2
        · exact Finset.disjoint_left.1 hd.disj_UP (hWcU h1) h2
      · exact Finset.disjoint_left.1 hd.disj_UP (Finset.mem_sdiff.1 h1).1 h2
    rw [← Finset.prod_subset (Finset.subset_univ (d.R0 ∪ LN ∪ d.Reps ∪ Wc ∪ U' ∪ d.Pd))
      (fun v _ hv => ?_), Finset.prod_union d5, Finset.prod_union d4, Finset.prod_union d3,
      Finset.prod_union d2, Finset.prod_union d1, S090Data.Reps,
      Finset.prod_image fun t ht t' ht' h => hd.rep_inj ht ht' h]
    have hk0 : k v = 0 := by
      refine hd.box_zero hk ?_
      by_contra hc
      push Not at hc
      obtain ⟨hvS, hvNR⟩ := hc
      apply hv
      simp only [Finset.mem_union]
      rcases hd.S_cover hvS with h | h | h | h
      · tauto
      · by_cases hM : v ∈ d.ML
        · have : v ∈ d.Reps := by
            by_contra h'; exact hvNR (Finset.mem_sdiff.2 ⟨hM, h'⟩)
          tauto
        · have : v ∈ LN := Finset.mem_sdiff.2 ⟨h, hM⟩
          tauto
      · by_cases hw : v ∈ Wc
        · tauto
        · have : v ∈ U' := Finset.mem_sdiff.2 ⟨h, hw⟩
          tauto
      · tauto
    simp [hCdef, hk0]
  -- (b) the exponent of `q`
  have hE := hd.expo_split hs
  rw [← hLN] at hE
  have hUsplit : ∀ f : V → ℕ, ∑ w ∈ LN ∪ d.U, f w =
      ∑ w ∈ LN, f w + ∑ w ∈ Wc, f w + ∑ w ∈ U', f w := by
    intro f
    have hdLU : Disjoint LN d.U := Finset.disjoint_left.2 fun v h1 h2 =>
      hd.lf_not_u (hLN1 v h1).1 h2
    rw [Finset.sum_union hdLU, ← Finset.sum_sdiff hWcU]
    ring
  rw [hUsplit] at hE
  have hqD : q ^ (∑ e ∈ d.Dp RF, k e.1 * k e.2) ≤
      q ^ (∑ x ∈ d.R0, k x * k (d.σ x)) *
      (∏ w ∈ LN, q ^ (k w * k (d.α w))) * (∏ w ∈ Wc, q ^ (k w * k (d.α w))) *
      (∏ w ∈ U', q ^ (k w * k (d.α w))) *
      (∏ t ∈ d.Mg, q ^ (k (d.rep t) * k t)) * (∏ u ∈ d.Pd, q ^ (d.dcnt u * (K1 * k u))) *
      (∏ l ∈ LN, q ^ (d.dcnt l * k l)) * (∏ l ∈ LN, q ^ (d.mcnt l * (k l - K1))) *
      ∏ t ∈ d.Mg, q ^ (d.J t * (k (d.rep t) - (s090leaves d.Lf d.α t).card * K1)) := by
    simp only [Finset.prod_pow_eq_pow_sum, ← pow_add]
    exact pow_le_pow_of_le_one hq0 hq1 (by omega)
  -- (c) the forcing
  have hαU' : ∀ u ∈ U', d.α u ∈ d.Rp RF S := fun u hu => by
    have hu' := (Finset.mem_sdiff.1 hu).1
    exact Finset.mem_sdiff.2 ⟨(hd.pend u hu').1, hd.pend_not_ML hu'⟩
  have he1 : ∀ y, 0 ≤ e y ∧ e y ≤ 1 := fun y => ⟨Real.exp_nonneg _, Real.exp_le_one_iff.2
    (by have : (0 : ℝ) ≤ n * q ^ y := by positivity
        linarith)⟩
  have hF : ∏ t ∈ d.Rp RF S, e (k t) ≤
      (∏ x ∈ d.R0, e (k x)) * (∏ l ∈ CapL, e (k l)) * ∏ u ∈ U', e (k (d.α u)) := by
    have dA : Disjoint d.R0 CapL := Finset.disjoint_left.2 fun v h1 h2 =>
      hd.lf_R0 (Finset.mem_sdiff.1 (hd.capL_sub h2).1).1 h1
    have dB : Disjoint (d.R0 ∪ CapL) (U'.image d.α) := Finset.disjoint_left.2 fun v h1 h2 => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h2
      obtain ⟨hu', hnw⟩ := Finset.mem_sdiff.1 hu
      rcases Finset.mem_union.1 h1 with h1 | h1
      · exact (hd.pend u hu').2.1 h1
      · apply hnw
        have hc := hd.cw_spec h1
        have : d.cw RF S (d.α u) = u := hd.pend_inj hc.1 hu' hc.2.1
        rw [← this]; exact Finset.mem_image_of_mem _ h1
    have hsub : d.R0 ∪ CapL ∪ U'.image d.α ⊆ d.Rp RF S := by
      intro v hv
      rcases Finset.mem_union.1 hv with hv | hv
      · rcases Finset.mem_union.1 hv with hv | hv
        · exact Finset.mem_sdiff.2 ⟨hd.core_sub hv, fun h => hd.lf_R0 (hd.ML_lf h) hv⟩
        · exact Finset.mem_sdiff.2 ⟨(hd.capL_sub hv).2, (Finset.mem_sdiff.1
            (hd.capL_sub hv).1).2⟩
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
        exact hαU' u hu
    rw [← Finset.prod_sdiff hsub, Finset.prod_union dB, Finset.prod_union dA,
      Finset.prod_image fun x hx y hy h => hd.pend_inj (Finset.mem_sdiff.1 hx).1
        (Finset.mem_sdiff.1 hy).1 h]
    have h1 : ∏ t ∈ d.Rp RF S \ (d.R0 ∪ CapL ∪ U'.image d.α), e (k t) ≤ 1 :=
      Finset.prod_le_one₀ (fun t _ => (he1 _).1) fun t _ => (he1 _).2
    have h0 : 0 ≤ (∏ x ∈ d.R0, e (k x)) * (∏ l ∈ CapL, e (k l)) * ∏ u ∈ U', e (k (d.α u)) :=
      mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => (he1 _).1)
        (Finset.prod_nonneg fun _ _ => (he1 _).1)) (Finset.prod_nonneg fun _ _ => (he1 _).1)
    nlinarith
  -- (d) the pins
  have hpin01 : ∀ y : ℕ, 0 ≤ 1 - q ^ y ∧ 1 - q ^ y ≤ 1 := fun y =>
    ⟨by have := pow_le_one₀ (n := y) hq0 hq1; linarith, by have := pow_nonneg hq0 y; linarith⟩
  have hP : ∏ tu ∈ d.Pinsp RF S, (1 - q ^ k tu.2) ^ k tu.1 ≤
      ∏ u ∈ d.Pd, (1 - q ^ k u) ^ ((d.pins RF S u).card * K1) := by
    rw [S090Data.Pinsp, Finset.prod_biUnion]
    · refine Finset.prod_le_prod₀ (fun u _ => Finset.prod_nonneg fun _ _ =>
        pow_nonneg (hpin01 _).1 _) fun u hu => ?_
      rw [Finset.prod_image fun x _ y _ h => (Prod.ext_iff.1 h).1]
      calc ∏ t ∈ d.pins RF S u, (1 - q ^ k u) ^ k t
          ≤ ∏ _t ∈ d.pins RF S u, (1 - q ^ k u) ^ K1 :=
            Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (hpin01 _).1 _) fun t ht => by
              simp only [S090Data.pins, Finset.mem_filter, Finset.mem_sdiff] at ht
              exact pow_le_pow_of_le_one (hpin01 _).1 (hpin01 _).2
                (hs.forced t ht.1.1 ht.1.2)
        _ = _ := by rw [Finset.prod_const, ← pow_mul, mul_comm]
    · intro u _ u' _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x h1 h2
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨t', -, h⟩ := Finset.mem_image.1 h2
      exact hne (Prod.ext_iff.1 h).2.symm
  -- (e) together
  have hCapLN : CapL ⊆ LN := fun l hl => (hd.capL_sub hl).1
  have hite : ∏ h ∈ LN, (if h ∈ CapL then e (k h) else 1) = ∏ l ∈ CapL, e (k l) := by
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.2 hCapLN]
  have hRHS : d.core p n k * (∏ h ∈ LN, d.fL RF S p n K1 h (k h) (k (d.α h))) *
      (∏ t ∈ d.Mg, d.fR p n K1 t (k (d.rep t)) (k t)) *
      (∏ w ∈ Wc, (n.choose (k w) : ℝ) * q ^ (k w * k (d.α w))) *
      (∏ u ∈ U', s088pend n q (k u) (k (d.α u))) *
      ∏ u ∈ d.Pd, d.fP RF S p n K1 u (k u) =
      ((∏ x ∈ d.R0, C x) * (∏ h ∈ LN, C h) * (∏ t ∈ d.Mg, C (d.rep t)) *
        (∏ w ∈ Wc, C w) * (∏ u ∈ U', C u) * ∏ u ∈ d.Pd, C u) *
      ((q ^ (∑ x ∈ d.R0, k x * k (d.σ x)) *
        (∏ w ∈ LN, q ^ (k w * k (d.α w))) * (∏ w ∈ Wc, q ^ (k w * k (d.α w))) *
        (∏ w ∈ U', q ^ (k w * k (d.α w))) *
        (∏ t ∈ d.Mg, q ^ (k (d.rep t) * k t)) * (∏ u ∈ d.Pd, q ^ (d.dcnt u * (K1 * k u))) *
        (∏ l ∈ LN, q ^ (d.dcnt l * k l)) * (∏ l ∈ LN, q ^ (d.mcnt l * (k l - K1))) *
        ∏ t ∈ d.Mg, q ^ (d.J t * (k (d.rep t) - (s090leaves d.Lf d.α t).card * K1))) *
       ((∏ x ∈ d.R0, e (k x)) * (∏ l ∈ CapL, e (k l)) * ∏ u ∈ U', e (k (d.α u))) *
       ∏ u ∈ d.Pd, (1 - q ^ k u) ^ ((d.pins RF S u).card * K1)) := by
    rw [← hite]
    simp only [S090Data.core, S090Data.fL, S090Data.fR, S090Data.fP, s088pend, hCdef, hedef,
      s090e, Finset.prod_mul_distrib]
    ring
  rw [hRHS, ← hC]
  unfold S090Data.W
  have hC0 : 0 ≤ ∏ v, C v := Finset.prod_nonneg fun v _ => by positivity
  have hqD0 : 0 ≤ q ^ (∑ e ∈ d.Dp RF, k e.1 * k e.2) := pow_nonneg hq0 _
  have hF0 : 0 ≤ ∏ t ∈ d.Rp RF S, e (k t) := Finset.prod_nonneg fun t _ => (he1 _).1
  have hP0 : 0 ≤ ∏ tu ∈ d.Pinsp RF S, (1 - q ^ k tu.2) ^ k tu.1 :=
    Finset.prod_nonneg fun tu _ => pow_nonneg (hpin01 _).1 _
  refine mul_le_mul_of_nonneg_left ?_ hC0
  exact mul_le_mul (mul_le_mul hqD hF hF0 (le_trans hqD0 hqD)) hP hP0
    (mul_nonneg (le_trans hqD0 hqD) (le_trans hF0 hF))

lemma box_forced {K1 b : ℕ} {v : V} (hF : v ∈ s088Forced RF S) (hv : v ∉ d.ML) :
    d.box RF S K1 b v = Icc K1 b := by
  have hR : v ∉ d.Reps := fun h => hv (hd.reps_ML h)
  simp [S090Data.box, hR, hv, s088gBx, hd.forced_S hF, hF]

lemma box_rep {K1 b : ℕ} {t : V} (ht : t ∈ d.Mg) :
    d.box RF S K1 b (d.rep t) = Icc ((s090leaves d.Lf d.α t).card * K1)
      ((s090leaves d.Lf d.α t).card * b) := by
  have hR : d.rep t ∈ d.Reps := Finset.mem_image_of_mem _ ht
  simp [S090Data.box, hR, hd.rep_alpha ht]

lemma pl_cap_disj {t : V} (h1 : t ∈ d.Pl p) (h2 : t ∈ d.Cap RF S p) : False :=
  (Finset.mem_sdiff.1 h2).2 h1

lemma class_of {t : V} (ht : t ∈ d.R0) (hM : t ∉ d.Mg) :
    t ∈ d.Pl p ∨ t ∈ d.Cap RF S p ∨ t ∈ d.Tie RF S p := by
  by_cases h1 : t ∈ d.Pl p
  · exact Or.inl h1
  by_cases h2 : t ∈ d.Cap RF S p
  · exact Or.inr (Or.inl h2)
  · refine Or.inr (Or.inr (Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨ht, hM⟩, ?_⟩))
    simp [h1, h2]

/-- The sum over the size of a leaf or a representative. -/
lemma f3_sum (hp0 : 0 < p) (hp1 : p < 1) {n K1 b ks : ℕ} (hK1 : 1 ≤ K1)
    (hks : (n : ℝ) * (1 - p) ^ ks ≤ K1 / Real.exp 2)
    (h4 : (n : ℝ) * (1 - p) ^ K1 * (1 - p) ^ K1 ≤ 1 / 4) {h : V}
    (hh : h ∈ (d.Lf \ d.ML) ∪ d.Reps) (y : ℕ) :
    ∑ x ∈ d.box RF S K1 b h, d.f3 RF S p n K1 b h x y ≤ d.gL RF S p n K1 b ks h y := by
  unfold S090Data.gL
  split_ifs with hy hML hPl hCap
  · -- a representative
    have hR : h ∈ d.Reps := by
      rcases Finset.mem_union.1 hh with h' | h'
      · exact absurd hML (Finset.mem_sdiff.1 h').2
      · exact h'
    obtain ⟨t, ht, rfl, hαt⟩ := hd.reps_rep hR
    rw [hαt, hd.box_rep ht]
    have hm := (hd.merged t ht)
    have hm1 : 1 ≤ (s090leaves d.Lf d.α t).card := by have := hm.1; omega
    have := s090_merged_sum (x := (1 - p) ^ y) (by linarith) (by linarith) (by positivity)
      (n := n) (K1 := K1) (j := d.J t) hm1 hm.2.2.2.2.2.2
      (Icc ((s090leaves d.Lf d.α t).card * K1) ((s090leaves d.Lf d.α t).card * b))
      (fun z hz => (Finset.mem_Icc.1 hz).1)
    refine le_trans (le_of_eq ?_) this
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [S090Data.f3, hML, ↓reduceIte, S090Data.fR, hαt, ← pow_mul]
    ring_nf
  · -- a leaf on a core point of the line `Θ < 1`
    have hLN : h ∈ d.Lf \ d.ML := by
      rcases Finset.mem_union.1 hh with h' | h'
      · exact h'
      · exact absurd (hd.reps_ML h') hML
    have hnC : h ∉ d.CapL RF S p := fun h' =>
      hd.pl_cap_disj hPl (Finset.mem_filter.1 h').2
    have := s088_binom_sum n (d.box RF S K1 b h) (a := (1 - p) ^ d.dcnt h * (1 - p) ^ y)
      (by have : (0 : ℝ) ≤ 1 - p := by linarith
          positivity)
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) this
    simp only [S090Data.f3, hML, hnC, ↓reduceIte, mul_one, S090Data.fL]
    have hq0 : (0 : ℝ) ≤ 1 - p := by linarith
    have h1 : (1 - p) ^ (d.mcnt h * (x - K1)) ≤ 1 := pow_le_one₀ hq0 (by linarith)
    have h2 : ((1 - p) ^ d.dcnt h * (1 - p) ^ y) ^ x =
        (1 - p) ^ (x * y) * (1 - p) ^ (d.dcnt h * x) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (d.dcnt h) x, mul_comm y x]; ring
    rw [h2]
    have h0 : 0 ≤ (n.choose x : ℝ) * (1 - p) ^ (x * y) * (1 - p) ^ (d.dcnt h * x) := by
      positivity
    nlinarith
  · -- a capped leaf
    have hLN : h ∈ d.Lf \ d.ML := by
      rcases Finset.mem_union.1 hh with h' | h'
      · exact h'
      · exact absurd (hd.reps_ML h') hML
    have hC : h ∈ d.CapL RF S p := Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hLN).1, hCap⟩
    obtain ⟨-, -, hwF⟩ := hd.cw_spec hC
    have hwML : d.cw RF S h ∉ d.ML := fun h' =>
      hd.lf_not_u (hd.ML_lf h') (hd.cw_spec hC).1
    have hq0 : (0 : ℝ) ≤ 1 - p := by linarith
    have hyq : (n : ℝ) * (1 - p) ^ y * (1 - p) ^ K1 ≤ 1 / 4 := by
      have : (1 - p) ^ y ≤ (1 - p) ^ K1 := pow_le_pow_of_le_one hq0 (by linarith) hy
      have h0 : (0 : ℝ) ≤ (1 - p) ^ K1 := by positivity
      have hn0 : (0 : ℝ) ≤ n := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hn0 h0)]
    have := s090_capped_sum (x := (1 - p) ^ y) (by linarith) (by linarith) (by positivity)
      hK1 hks hyq (d.box RF S K1 b h) (d.box RF S K1 b (d.cw RF S h))
      (fun k hk => by rw [hd.box_forced hwF hwML] at hk; exact (Finset.mem_Icc.1 hk).1)
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) this
    simp only [S090Data.f3, hML, hC, ↓reduceIte, S090Data.fL, S090Data.g2, s090e]
    have h1 : (1 - p) ^ (d.dcnt h * x) ≤ 1 := pow_le_one₀ hq0 (by linarith)
    have h2 : (1 - p) ^ (d.mcnt h * (x - K1)) ≤ 1 := pow_le_one₀ hq0 (by linarith)
    have h3 : ∑ x' ∈ d.box RF S K1 b (d.cw RF S h), (n.choose x' : ℝ) * (1 - p) ^ (x' * x) =
        ∑ kw ∈ d.box RF S K1 b (d.cw RF S h), (n.choose kw : ℝ) * (1 - p) ^ (x * kw) :=
      Finset.sum_congr rfl fun x' _ => by rw [mul_comm x' x]
    rw [h3, ← pow_mul, mul_comm y x]
    have h0 : 0 ≤ ∑ kw ∈ d.box RF S K1 b (d.cw RF S h), (n.choose kw : ℝ) * (1 - p) ^ (x * kw) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have h5 : 0 ≤ (n.choose x : ℝ) * (1 - p) ^ (x * y) * Real.exp (-(n * (1 - p) ^ x)) := by
      positivity
    have h6 : (n.choose x : ℝ) * (1 - p) ^ (x * y) * (1 - p) ^ (d.dcnt h * x) *
        (1 - p) ^ (d.mcnt h * (x - K1)) ≤ (n.choose x : ℝ) * (1 - p) ^ (x * y) := by
      have : 0 ≤ (n.choose x : ℝ) * (1 - p) ^ (x * y) := by positivity
      have h7 : 0 ≤ (1 - p) ^ (d.dcnt h * x) := by positivity
      nlinarith [mul_le_mul h1 h2 (by positivity) zero_le_one]
    have h8 : 0 ≤ Real.exp (-(n * (1 - p) ^ x)) * ∑ kw ∈ d.box RF S K1 b (d.cw RF S h),
        (n.choose kw : ℝ) * (1 - p) ^ (x * kw) := mul_nonneg (Real.exp_nonneg _) h0
    nlinarith [mul_le_mul_of_nonneg_right h6 h8]
  · -- a tied leaf
    have hLN : h ∈ d.Lf \ d.ML := by
      rcases Finset.mem_union.1 hh with h' | h'
      · exact h'
      · exact absurd (hd.reps_ML h') hML
    have hlf := (Finset.mem_sdiff.1 hLN).1
    have hαR := hd.leaf h hlf
    have hαM : d.α h ∉ d.Mg := fun h' => hML (hd.leaves_ML h' (Finset.mem_filter.2 ⟨hlf, rfl⟩))
    have hT : d.α h ∈ d.Tie RF S p := by
      rcases hd.class_of hαR hαM with h' | h' | h'
      · exact absurd h' hPl
      · exact absurd h' hCap
      · exact h'
    obtain ⟨-, -, l, hl, hlF, -, hθ, -⟩ := hd.tie_spec hT
    have hhl : h = l := by
      have : h ∈ s090leaves d.Lf d.α (d.α h) := Finset.mem_filter.2 ⟨hlf, rfl⟩
      rw [hl] at this; exact Finset.mem_singleton.1 this
    subst hhl
    have hnC : h ∉ d.CapL RF S p := fun h' => hCap (Finset.mem_filter.1 h').2
    have := s090_tied_sum (x := (1 - p) ^ y) (by linarith) (by linarith) (by positivity)
      (n := n) (K1 := K1) hθ (d.box RF S K1 b h)
      (fun k hk => by
        rw [hd.box_forced hlF (Finset.mem_sdiff.1 hLN).2] at hk; exact (Finset.mem_Icc.1 hk).1)
    refine le_trans (le_of_eq ?_) this
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [S090Data.f3, hML, hnC, ↓reduceIte, mul_one, S090Data.fL, ← pow_mul,
      mul_comm y x]
  · exact le_rfl

open Classical in
/-- **Summing out the pendants, the chosen pendants, the leaves and the representatives.** -/
theorem sum_hang (hp0 : 0 < p) (hp1 : p < 1) {n K1 b ks : ℕ} (hK1 : 1 ≤ K1)
    (hks : (n : ℝ) * (1 - p) ^ ks ≤ K1 / Real.exp 2)
    (h4 : (n : ℝ) * (1 - p) ^ K1 * (1 - p) ^ K1 ≤ 1 / 4) :
    ∑ k ∈ Fintype.piFinset (d.box RF S K1 b),
      d.core p n k * (∏ h ∈ d.Lf \ d.ML, d.fL RF S p n K1 h (k h) (k (d.α h))) *
        (∏ t ∈ d.Mg, d.fR p n K1 t (k (d.rep t)) (k t)) *
        (∏ w ∈ d.Wc RF S p, (n.choose (k w) : ℝ) * (1 - p) ^ (k w * k (d.α w))) *
        (∏ u ∈ d.U \ d.Wc RF S p, s088pend n (1 - p) (k u) (k (d.α u))) *
        ∏ u ∈ d.Pd, d.fP RF S p n K1 u (k u) ≤
    ∑ k ∈ Fintype.piFinset (fun v => if v ∈ (d.Lf \ d.ML) ∪ d.Reps then {0} else
        if v ∈ d.Wc RF S p then {0} else if v ∈ d.U \ d.Wc RF S p then {0}
        else d.box RF S K1 b v),
      d.core p n k * (∏ u ∈ d.Pd, d.fP RF S p n K1 u (k u)) *
        ∏ h ∈ (d.Lf \ d.ML) ∪ d.Reps, d.gL RF S p n K1 b ks h (k (d.α h)) := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  set LN := d.Lf \ d.ML with hLN
  set Wc := d.Wc RF S p with hWc
  set U' := d.U \ Wc with hU'
  set H3 := LN ∪ d.Reps with hH3
  set box := d.box RF S K1 b with hbox
  set box1 : V → Finset ℕ := fun v => if v ∈ U' then {0} else box v with hbox1
  set box2 : V → Finset ℕ := fun v => if v ∈ Wc then {0} else box1 v with hbox2
  set fP : (V → ℕ) → ℝ := fun k => ∏ u ∈ d.Pd, d.fP RF S p n K1 u (k u) with hfP
  set FL : (V → ℕ) → ℝ := fun k => ∏ h ∈ LN, d.fL RF S p n K1 h (k h) (k (d.α h)) with hFL
  set FR : (V → ℕ) → ℝ := fun k => ∏ t ∈ d.Mg, d.fR p n K1 t (k (d.rep t)) (k t) with hFR
  set F2 : (V → ℕ) → ℝ := fun k =>
    ∏ w ∈ Wc, (n.choose (k w) : ℝ) * (1 - p) ^ (k w * k (d.α w)) with hF2
  -- non-negativity
  have hcore0 : ∀ k, 0 ≤ d.core p n k := fun k => by
    unfold S090Data.core s090e
    exact mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
  have hfP0 : ∀ k, 0 ≤ fP k := fun k => Finset.prod_nonneg fun u _ => by
    unfold S090Data.fP
    have : 0 ≤ 1 - (1 - p) ^ k u := by
      have := pow_le_one₀ (n := k u) hq0 hq1; linarith
    positivity
  have hfL0 : ∀ h x y, 0 ≤ d.fL RF S p n K1 h x y := fun h x y => by
    unfold S090Data.fL s090e; split_ifs <;> positivity
  have hfR0 : ∀ t x y, 0 ≤ d.fR p n K1 t x y := fun t x y => by
    unfold S090Data.fR; positivity
  have hFL0 : ∀ k, 0 ≤ FL k := fun k => Finset.prod_nonneg fun _ _ => hfL0 _ _ _
  have hFR0 : ∀ k, 0 ≤ FR k := fun k => Finset.prod_nonneg fun _ _ => hfR0 _ _ _
  have hF20 : ∀ k, 0 ≤ F2 k := fun k => Finset.prod_nonneg fun _ _ => by positivity
  -- dependence
  have hcoreD : ∀ k k' : V → ℕ, (∀ v ∈ d.R0, k v = k' v) → d.core p n k = d.core p n k' := by
    intro k k' h
    unfold S090Data.core
    rw [Finset.prod_congr rfl fun x hx => by rw [h x hx],
      Finset.sum_congr rfl fun x hx => by rw [h x hx, h _ (hd.cycles x hx).1]]
  have hfPD : ∀ k k' : V → ℕ, (∀ v ∈ d.Pd, k v = k' v) → fP k = fP k' := fun k k' h =>
    Finset.prod_congr rfl fun u hu => by rw [h u hu]
  have hFLD : ∀ k k' : V → ℕ, (∀ v ∈ LN ∪ d.R0, k v = k' v) → FL k = FL k' := fun k k' h =>
    Finset.prod_congr rfl fun l hl => by
      rw [h l (Finset.mem_union_left _ hl),
        h _ (Finset.mem_union_right _ (hd.leaf l (Finset.mem_sdiff.1 hl).1))]
  have hFRD : ∀ k k' : V → ℕ, (∀ v ∈ d.Reps ∪ d.R0, k v = k' v) → FR k = FR k' :=
    fun k k' h => Finset.prod_congr rfl fun t ht => by
      rw [h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht)),
        h t (Finset.mem_union_right _ (hd.Mg_sub ht))]
  have hF2D : ∀ k k' : V → ℕ, (∀ v ∈ Wc ∪ LN, k v = k' v) → F2 k = F2 k' :=
    fun k k' h => Finset.prod_congr rfl fun w hw => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hw
      rw [h _ (Finset.mem_union_left _ hw), (hd.cw_spec hl).2.1,
        h l (Finset.mem_union_right _ (hd.capL_sub hl).1)]
  -- membership
  have hU'U : ∀ u ∈ U', u ∈ d.U := fun u hu => (Finset.mem_sdiff.1 hu).1
  have hnotU' : ∀ v, v ∈ d.R0 ∨ v ∈ d.Lf ∨ v ∈ Wc ∨ v ∈ d.Pd → v ∉ U' := by
    intro v hv hU
    rcases hv with h | h | h | h
    · exact hd.u_R0 (hU'U v hU) h
    · exact hd.lf_not_u h (hU'U v hU)
    · exact (Finset.mem_sdiff.1 hU).2 h
    · exact Finset.disjoint_left.1 hd.disj_UP (hU'U v hU) h
  -- step 1: the pendants
  have step1 : ∑ k ∈ Fintype.piFinset box,
      d.core p n k * FL k * FR k * F2 k *
        (∏ u ∈ U', s088pend n (1 - p) (k u) (k (d.α u))) * fP k ≤
      ∑ k ∈ Fintype.piFinset box1, d.core p n k * FL k * FR k * F2 k * fP k := by
    have := s088_pendants n hq0 U' d.α (hd.pend_inj.mono (fun u hu => hU'U u hu))
      (hd.pend_noReturn.mono fun u hu => hU'U u hu)
      (fun k => d.core p n k * FL k * FR k * F2 k * fP k)
      (fun k => by have := hcore0 k; have := hFL0 k; have := hFR0 k; have := hF20 k
                   have := hfP0 k; positivity)
      (fun k k' h => by
        rw [hcoreD k k' fun v hv => h v (hnotU' v (Or.inl hv)),
          hFLD k k' fun v hv => h v (hnotU' v (by
            rcases Finset.mem_union.1 hv with h' | h'
            · exact Or.inr (Or.inl (Finset.mem_sdiff.1 h').1)
            · exact Or.inl h')),
          hFRD k k' fun v hv => h v (hnotU' v (by
            rcases Finset.mem_union.1 hv with h' | h'
            · exact Or.inr (Or.inl (hd.ML_lf (hd.reps_ML h')))
            · exact Or.inl h')),
          hF2D k k' fun v hv => h v (hnotU' v (by
            rcases Finset.mem_union.1 hv with h' | h'
            · exact Or.inr (Or.inr (Or.inl h'))
            · exact Or.inr (Or.inl (Finset.mem_sdiff.1 h').1))),
          hfPD k k' fun v hv => h v (hnotU' v (Or.inr (Or.inr (Or.inr hv))))]) box
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => by ring)) this
  have hWcU : ∀ w ∈ Wc, w ∈ d.U := fun w hw => hd.wc_sub hw
  have hnotWc : ∀ v, v ∈ d.R0 ∨ v ∈ d.Lf ∨ v ∈ d.Pd → v ∉ Wc := by
    intro v hv hW
    rcases hv with h | h | h
    · exact hd.u_R0 (hWcU v hW) h
    · exact hd.lf_not_u h (hWcU v hW)
    · exact Finset.disjoint_left.1 hd.disj_UP (hWcU v hW) h
  -- step 2: the chosen pendants
  set g : V → ℕ → ℝ := fun w y => ∑ x ∈ box1 w, (n.choose x : ℝ) * (1 - p) ^ (x * y) with hg
  have step2 : ∑ k ∈ Fintype.piFinset box1, d.core p n k * FL k * FR k * F2 k * fP k ≤
      ∑ k ∈ Fintype.piFinset box2, (d.core p n k * FL k * FR k * fP k) *
        ∏ w ∈ Wc, g w (k (d.α w)) := by
    have := s090_hang box1 Wc d.α (fun w hw h' => hd.lf_not_u (by
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hw
        rw [(hd.cw_spec hl).2.1]; exact (Finset.mem_sdiff.1 (hd.capL_sub hl).1).1)
        (hWcU _ h'))
      (fun _ x y => (n.choose x : ℝ) * (1 - p) ^ (x * y)) g
      (fun _ _ _ => by positivity) (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
      (fun _ _ _ => le_rfl) (fun k => d.core p n k * FL k * FR k * fP k)
      (fun k => by have := hcore0 k; have := hFL0 k; have := hFR0 k
                   have := hfP0 k; positivity)
      (fun k k' h => by
        rw [hcoreD k k' fun v hv => h v (hnotWc v (Or.inl hv)),
          hFLD k k' fun v hv => h v (hnotWc v (by
            rcases Finset.mem_union.1 hv with h' | h'
            · exact Or.inr (Or.inl (Finset.mem_sdiff.1 h').1)
            · exact Or.inl h')),
          hFRD k k' fun v hv => h v (hnotWc v (by
            rcases Finset.mem_union.1 hv with h' | h'
            · exact Or.inr (Or.inl (hd.ML_lf (hd.reps_ML h')))
            · exact Or.inl h')),
          hfPD k k' fun v hv => h v (hnotWc v (Or.inr (Or.inr hv)))])
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => by rw [hF2]; ring)) this
  -- step 3: the leaves and representatives
  have hLNReps : Disjoint LN d.Reps := Finset.disjoint_left.2 fun v h1 h2 =>
    (Finset.mem_sdiff.1 h1).2 (hd.reps_ML h2)
  have hid : ∀ k : V → ℕ, (d.core p n k * FL k * FR k * fP k) * ∏ w ∈ Wc, g w (k (d.α w)) =
      (d.core p n k * fP k) * ∏ h ∈ H3, d.f3 RF S p n K1 b h (k h) (k (d.α h)) := by
    intro k
    rw [Finset.prod_union hLNReps, S090Data.Reps,
      Finset.prod_image fun t ht t' ht' h => hd.rep_inj ht ht' h]
    have e1 : ∏ t ∈ d.Mg, d.f3 RF S p n K1 b (d.rep t) (k (d.rep t)) (k (d.α (d.rep t))) =
        FR k := Finset.prod_congr rfl fun t ht => by
      simp [S090Data.f3, hd.leaves_ML ht (hd.rep_mem ht), hd.rep_alpha ht]
    have e2 : ∏ h ∈ LN, d.f3 RF S p n K1 b h (k h) (k (d.α h)) =
        FL k * ∏ h ∈ LN, (if h ∈ d.CapL RF S p then
          d.g2 RF S p n K1 b (d.cw RF S h) (k h) else 1) := by
      rw [hFL, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun h hh => by
        simp [S090Data.f3, (Finset.mem_sdiff.1 hh).2]
    have e3 : ∏ h ∈ LN, (if h ∈ d.CapL RF S p then
        d.g2 RF S p n K1 b (d.cw RF S h) (k h) else 1) = ∏ w ∈ Wc, g w (k (d.α w)) := by
      rw [Finset.prod_ite_mem, Finset.inter_eq_right.2 fun l hl => (hd.capL_sub hl).1, hWc,
        S090Data.Wc, Finset.prod_image fun x hx y hy h => hd.cw_inj hx hy h]
      refine Finset.prod_congr rfl fun l hl => ?_
      rw [(hd.cw_spec hl).2.1]
      have : d.cw RF S l ∉ U' := fun h =>
        (Finset.mem_sdiff.1 h).2 (Finset.mem_image_of_mem _ hl)
      simp [hg, hbox1, this, S090Data.g2, hbox]
    rw [e1, e2, e3]
    ring
  -- step 4
  have hnotH3 : ∀ v ∈ d.R0 ∪ d.Pd, v ∉ H3 := by
    intro v hv hH
    have hvL : v ∈ d.Lf := by
      rcases Finset.mem_union.1 hH with h | h
      · exact (Finset.mem_sdiff.1 h).1
      · exact hd.ML_lf (hd.reps_ML h)
    rcases Finset.mem_union.1 hv with h | h
    · exact hd.lf_R0 hvL h
    · exact hd.lf_not_pd hvL h
  have hH3L : ∀ h ∈ H3, h ∈ d.Lf := fun h hh => by
    rcases Finset.mem_union.1 hh with h' | h'
    · exact (Finset.mem_sdiff.1 h').1
    · exact hd.ML_lf (hd.reps_ML h')
  have hg20 : ∀ w x, 0 ≤ d.g2 RF S p n K1 b w x := fun w x =>
    Finset.sum_nonneg fun _ _ => by positivity
  have hf30 : ∀ h x y, 0 ≤ d.f3 RF S p n K1 b h x y := fun h x y => by
    unfold S090Data.f3
    split_ifs
    · exact hfR0 _ _ _
    · exact mul_nonneg (hfL0 _ _ _) (hg20 _ _)
    · rw [mul_one]; exact hfL0 _ _ _
  have step4 := s090_hang box2 H3 d.α (fun h hh h' =>
      hnotH3 _ (Finset.mem_union_left _ (hd.leaf h (hH3L h hh))) h')
    (d.f3 RF S p n K1 b) (d.gL RF S p n K1 b ks) hf30
    (fun h y => by
      unfold S090Data.gL
      split_ifs <;> first | positivity | exact Finset.sum_nonneg fun _ _ => hf30 _ _ _)
    (fun h hh y => by
      have h1 : h ∉ Wc := hnotWc h (Or.inr (Or.inl (hH3L h hh)))
      have h2 : h ∉ U' := hnotU' h (Or.inr (Or.inl (hH3L h hh)))
      simp only [hbox2, hbox1, h1, h2, ↓reduceIte]
      exact hd.f3_sum hp0 hp1 hK1 hks h4 hh y)
    (fun k => d.core p n k * fP k)
    (fun k => mul_nonneg (hcore0 k) (hfP0 k))
    (fun k k' h => by
      rw [hcoreD k k' fun v hv => h v (hnotH3 v (Finset.mem_union_left _ hv)),
        hfPD k k' fun v hv => h v (hnotH3 v (Finset.mem_union_right _ hv))])
  calc _ ≤ _ := step1
    _ ≤ _ := step2
    _ = _ := Finset.sum_congr rfl fun k _ => hid k
    _ ≤ _ := step4

open Classical in
lemma fiber_Mg {t : V} (ht : t ∈ d.Mg) :
    ((d.Lf \ d.ML) ∪ d.Reps).filter (fun h => d.α h = t) = {d.rep t} := by
  ext h
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact absurd (hd.leaves_ML ht (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 h1).1, h2⟩))
        (Finset.mem_sdiff.1 h1).2
    · obtain ⟨t', ht', rfl, hα⟩ := hd.reps_rep h1
      rw [hα] at h2; rw [h2]
  · rintro rfl
    exact ⟨Or.inr (Finset.mem_image_of_mem _ ht), hd.rep_alpha ht⟩

open Classical in
lemma fiber_not_Mg {t : V} (ht : t ∉ d.Mg) :
    ((d.Lf \ d.ML) ∪ d.Reps).filter (fun h => d.α h = t) = s090leaves d.Lf d.α t := by
  ext h
  simp only [Finset.mem_filter, Finset.mem_union, s090leaves]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact ⟨(Finset.mem_sdiff.1 h1).1, h2⟩
    · obtain ⟨t', ht', rfl, hα⟩ := hd.reps_rep h1
      exact absurd ((hα.symm.trans h2) ▸ ht') ht
  · rintro ⟨h1, h2⟩
    refine ⟨Or.inl (Finset.mem_sdiff.2 ⟨h1, fun h' => ht ?_⟩), h2⟩
    rw [← h2]; exact (Finset.mem_filter.1 h').2

/-- **One core point**: its binomial, its forcing and the bounds of its leaves together are a
weighted index of Lemma 87. -/
lemma fiber_bound (hp0 : 0 < p) (hp1 : p < 1) {n K1 b ks : ℕ} {t : V} (ht : t ∈ d.R0)
    {k : ℕ} (hk : K1 ≤ k) :
    (n.choose k : ℝ) * s090e p n k *
      ∏ h ∈ ((d.Lf \ d.ML) ∪ d.Reps).filter (fun h => d.α h = t),
        d.gL RF S p n K1 b ks h k ≤
      d.Xc RF S p K1 ks t * ((n : ℝ) ^ k / k ! * Real.exp (-(d.ρc p t * n * (1 - p) ^ k))) := by
  have hC : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / k ! := Nat.choose_le_pow_div k n
  have hC0 : (0 : ℝ) ≤ n.choose k := by positivity
  set y := (n : ℝ) * (1 - p) ^ k with hy
  have hy0 : 0 ≤ y := by have : (0 : ℝ) ≤ 1 - p := by linarith
                         positivity
  have hnk : (0 : ℝ) ≤ (n : ℝ) ^ k / k ! := by positivity
  -- the common shape: `C e^{-y} X e^{(1-ρ) y} ≤ X (n^k/k!) e^{-ρ y}`
  have key : ∀ X r : ℝ, 0 ≤ X → (n.choose k : ℝ) * s090e p n k * (X * Real.exp (r * y)) ≤
      X * ((n : ℝ) ^ k / k ! * Real.exp (-((1 - r) * n * (1 - p) ^ k))) := by
    intro X r hX
    have : s090e p n k * Real.exp (r * y) = Real.exp (-((1 - r) * n * (1 - p) ^ k)) := by
      rw [s090e, ← Real.exp_add, hy]; ring_nf
    calc (n.choose k : ℝ) * s090e p n k * (X * Real.exp (r * y))
        = X * ((n.choose k : ℝ) * Real.exp (-((1 - r) * n * (1 - p) ^ k))) := by
          rw [← this]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le) hX
  by_cases hM : t ∈ d.Mg
  · rw [hd.fiber_Mg hM, Finset.prod_singleton]
    have hML : d.rep t ∈ d.ML := hd.leaves_ML hM (hd.rep_mem hM)
    simp only [S090Data.gL, hk, ↓reduceIte, hML, hd.rep_alpha hM, S090Data.Xc, hM,
      S090Data.ρc]
    set m : ℝ := ((s090leaves d.Lf d.α t).card : ℝ)
    have hm : 0 < m := by
      have := (hd.merged t hM).1; simp only [m]; exact_mod_cast (by omega : 0 < _)
    have := key ((((1 : ℝ) + m) / m) ^ ((s090leaves d.Lf d.α t).card * K1)) (m / (1 + m))
      (by positivity)
    have e1 : m * y / (1 + m) = m / (1 + m) * y := by ring
    have e2 : 1 - m / (1 + m) = 1 / (1 + m) := by field_simp; ring
    rw [e1]; rw [e2] at this; exact this
  · rw [hd.fiber_not_Mg hM]
    rcases hd.class_of ht hM with hP | hC' | hT
    · -- `Θ < 1`
      have hleaf : ∀ h ∈ s090leaves d.Lf d.α t, d.gL RF S p n K1 b ks h k =
          Real.exp ((1 - p) ^ d.dcnt h * y) := by
        intro h hh
        obtain ⟨hl, hα⟩ := Finset.mem_filter.1 hh
        have hML : h ∉ d.ML := fun h' => hM (hα ▸ (Finset.mem_filter.1 h').2)
        simp only [S090Data.gL, hk, ↓reduceIte, hML, hα, hP, hy]
        ring_nf
      rw [Finset.prod_congr rfl hleaf, ← Real.exp_sum, ← Finset.sum_mul]
      simp only [S090Data.Xc, hM, hP, ↓reduceIte, S090Data.ρc]
      have := key 1 (d.Θ (1 - p) t) zero_le_one
      simp only [one_mul] at this
      have e : ∑ h ∈ s090leaves d.Lf d.α t, (1 - p) ^ d.dcnt h = d.Θ (1 - p) t := rfl
      rw [e, one_mul]; exact this
    · obtain ⟨-, -, l, hl, -⟩ := hd.cap_spec hC'
      have hnP : t ∉ d.Pl p := fun h => hd.pl_cap_disj h hC'
      rw [hl, Finset.prod_singleton]
      have hl' : l ∈ s090leaves d.Lf d.α t := hl ▸ Finset.mem_singleton_self l
      have hlt : d.α l = t := (Finset.mem_filter.1 hl').2
      have hML : l ∉ d.ML := fun h' => hM (hlt ▸ (Finset.mem_filter.1 h').2)
      simp only [S090Data.gL, hk, ↓reduceIte, hML, hlt, hnP, hC', S090Data.Xc, hM,
        S090Data.ρc]
      have := key (2 * 2 ^ ks) (1 / 2) (by positivity)
      have e1 : (n : ℝ) * (1 - p) ^ k / 2 = 1 / 2 * y := by rw [hy]; ring
      rw [e1]; convert this using 4; norm_num
    · obtain ⟨-, -, l, hl, -⟩ := hd.tie_spec hT
      have hnP : t ∉ d.Pl p := fun h => (Finset.mem_sdiff.1 hT).2 (Finset.mem_union_left _ h)
      have hnC : t ∉ d.Cap RF S p := fun h =>
        (Finset.mem_sdiff.1 hT).2 (Finset.mem_union_right _ h)
      rw [hl, Finset.prod_singleton]
      have hl' : l ∈ s090leaves d.Lf d.α t := hl ▸ Finset.mem_singleton_self l
      have hlt : d.α l = t := (Finset.mem_filter.1 hl').2
      have hML : l ∉ d.ML := fun h' => hM (hlt ▸ (Finset.mem_filter.1 h').2)
      simp only [S090Data.gL, hk, ↓reduceIte, hML, hlt, hnP, hnC, S090Data.Xc, hM,
        S090Data.ρc, hl, Finset.sum_singleton]
      have := key (2 ^ K1 * (1 - p) ^ (d.dcnt l * K1)) (1 / 2)
        (by have : (0 : ℝ) ≤ 1 - p := by linarith
            positivity)
      have e1 : (n : ℝ) * (1 - p) ^ k / 2 = 1 / 2 * y := by rw [hy]; ring
      rw [e1]; convert this using 4; norm_num

lemma box_eq_zero {K1 b : ℕ} {v : V} (hv : v ∉ S ∨ v ∈ d.NR) : d.box RF S K1 b v = {0} := by
  rcases hv with hv | hv
  · have hML : v ∉ d.ML := fun h => hv (hd.lf_S (hd.ML_lf h))
    have hR : v ∉ d.Reps := fun h => hML (hd.reps_ML h)
    simp [S090Data.box, hR, hML, s088gBx, hv]
  · obtain ⟨hML, hR⟩ := Finset.mem_sdiff.1 hv
    simp [S090Data.box, hR, hML]

open Classical in
/-- **The core and the paid points**: the cycles are summed by Lemma 87, each core point a
weighted index; the paid points separately. -/
theorem core_sum (hp0 : 0 < p) (hp1 : p < 1) {n K1 b ks K A s : ℕ} {μ c0 L : ℝ}
    (hn : 1 ≤ n) (hK1 : 1 ≤ K1) (hK : 1 ≤ K) (hKA : K - A ≤ K1)
    (hμ : μ = n * Real.exp (-Real.log (1 / (1 - p)) * K) / K) (hμ1 : 1 ≤ μ)
    (hμ2 : μ ≤ 2 * Real.exp (Real.log (1 / (1 - p))))
    (hs : ∀ t ∈ d.R0, Real.exp (-Real.log (1 / (1 - p)) * s) ≤ d.ρc p t)
    (hL : 1 ≤ L) (hc0 : 0 ≤ c0) (hAL : Real.log (1 / (1 - p)) * A ≤ c0 * Real.log L)
    (hKbig : Real.log (2 * Real.exp (Real.log (1 / (1 - p)))) +
      2 * Real.log (1 / (1 - p)) * A + 1 ≤
        min (Real.log (1 / (1 - p)) ^ 2 / (2 * (s + 1))) (Real.log (1 / (1 - p)) / 2) * K) :
    ∑ k ∈ Fintype.piFinset (fun v => if v ∈ (d.Lf \ d.ML) ∪ d.Reps then {0} else
        if v ∈ d.Wc RF S p then {0} else if v ∈ d.U \ d.Wc RF S p then {0}
        else d.box RF S K1 b v),
      d.core p n k * (∏ u ∈ d.Pd, d.fP RF S p n K1 u (k u)) *
        ∏ h ∈ (d.Lf \ d.ML) ∪ d.Reps, d.gL RF S p n K1 b ks h (k (d.α h)) ≤
    (∏ t ∈ d.R0, d.Xc RF S p K1 ks t * Real.exp (K * Real.log (1 / d.ρc p t)) *
        s090C87 (Real.log (1 / (1 - p))) s c0 L) *
      ∏ u ∈ d.Pd, ∑ x ∈ d.box RF S K1 b u, d.fP RF S p n K1 u x := by
  set ω := Real.log (1 / (1 - p)) with hω
  have hω0 : 0 < ω := s088ω_pos hp0 hp1
  have hq0 : 0 ≤ 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  set H3 := (d.Lf \ d.ML) ∪ d.Reps with hH3
  set box3 : V → Finset ℕ := fun v => if v ∈ H3 then {0} else
    if v ∈ d.Wc RF S p then {0} else if v ∈ d.U \ d.Wc RF S p then {0}
    else d.box RF S K1 b v with hbox3
  have hR0L : ∀ v ∈ d.R0, v ∉ d.Lf := fun v hv h => hd.lf_R0 h hv
  have hH3L : ∀ h ∈ H3, h ∈ d.Lf := fun h hh => by
    rcases Finset.mem_union.1 hh with h' | h'
    · exact (Finset.mem_sdiff.1 h').1
    · exact hd.ML_lf (hd.reps_ML h')
  have hnotH3 : ∀ v, v ∈ d.R0 ∨ v ∈ d.Pd → v ∉ H3 := fun v hv hH => by
    rcases hv with h | h
    · exact hd.lf_R0 (hH3L v hH) h
    · exact hd.lf_not_pd (hH3L v hH) h
  have hnotU : ∀ v, v ∈ d.R0 ∨ v ∈ d.Pd → v ∉ d.U := fun v hv hU => by
    rcases hv with h | h
    · exact hd.u_R0 hU h
    · exact Finset.disjoint_left.1 hd.disj_UP hU h
  have hbox3RP : ∀ v, v ∈ d.R0 ∨ v ∈ d.Pd → box3 v = d.box RF S K1 b v := fun v hv => by
    have h1 := hnotH3 v hv
    have h2 : v ∉ d.Wc RF S p := fun h => hnotU v hv (hd.wc_sub h)
    have h3 : v ∉ d.U \ d.Wc RF S p := fun h => hnotU v hv (Finset.mem_sdiff.1 h).1
    simp [hbox3, h1, h2, hnotU v hv]
  have hbox3R : ∀ t ∈ d.R0, box3 t = Icc K1 b := fun t ht => by
    rw [hbox3RP t (Or.inl ht), hd.box_forced (hd.core_sub ht) (fun h => hR0L t ht (hd.ML_lf h))]
  have hbox3O : ∀ v, v ∉ d.R0 → v ∉ d.Pd → box3 v = {0} := fun v h1 h2 => by
    simp only [hbox3]
    split_ifs with a b c
    · rfl
    · rfl
    · rfl
    · have : v ∉ S ∨ v ∈ d.NR := by
        by_contra hc
        push Not at hc
        rcases hd.S_cover hc.1 with h | h | h | h
        · exact h1 h
        · by_cases hM : v ∈ d.ML
          · have : v ∈ d.Reps := by
              by_contra h'; exact hc.2 (Finset.mem_sdiff.2 ⟨hM, h'⟩)
            exact a (Finset.mem_union_right _ this)
          · exact a (Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨h, hM⟩))
        · by_cases hw : v ∈ d.Wc RF S p
          · exact b hw
          · exact c (Finset.mem_sdiff.2 ⟨h, hw⟩)
        · exact h2 h
      exact hd.box_eq_zero this
  -- the factor of each point
  set ψ : V → ℕ → ℝ := fun v x =>
    if v ∈ d.R0 then d.Xc RF S p K1 ks v * (Real.exp (K * Real.log (1 / d.ρc p v)) *
      s087g K ω A μ (d.ρc p v) ((x : ℝ) - K))
    else if v ∈ d.Pd then d.fP RF S p n K1 v x else 1 with hψ
  have hρpos : ∀ t ∈ d.R0, 0 < d.ρc p t := fun t ht =>
    lt_of_lt_of_le (Real.exp_pos _) (hs t ht)
  have hXc0 : ∀ t, 0 ≤ d.Xc RF S p K1 ks t := fun t => by
    unfold S090Data.Xc; split_ifs <;> positivity
  have hfP0 : ∀ u x, 0 ≤ d.fP RF S p n K1 u x := fun u x => by
    unfold S090Data.fP
    have : 0 ≤ 1 - (1 - p) ^ x := by have := pow_le_one₀ (n := x) hq0 hq1; linarith
    positivity
  have hdR0P : Disjoint d.R0 d.Pd := Finset.disjoint_left.2 fun v h1 h2 => hd.pd_R0 h2 h1
  have hpt : ∀ k ∈ Fintype.piFinset box3,
      d.core p n k * (∏ u ∈ d.Pd, d.fP RF S p n K1 u (k u)) *
        ∏ h ∈ H3, d.gL RF S p n K1 b ks h (k (d.α h)) ≤ ∏ v, ψ v (k v) := by
    intro k hk
    have hkR : ∀ t ∈ d.R0, K1 ≤ k t := fun t ht => by
      have := Fintype.mem_piFinset.1 hk t
      rw [hbox3R t ht] at this; exact (Finset.mem_Icc.1 this).1
    -- `∏ ψ`
    have hψprod : ∏ v, ψ v (k v) = (∏ t ∈ d.R0, d.Xc RF S p K1 ks t *
        (Real.exp (K * Real.log (1 / d.ρc p t)) * s087g K ω A μ (d.ρc p t) ((k t : ℝ) - K))) *
        ∏ u ∈ d.Pd, d.fP RF S p n K1 u (k u) := by
      rw [← Finset.prod_subset (Finset.subset_univ (d.R0 ∪ d.Pd)) (fun v _ hv => by
        simp only [Finset.mem_union, not_or] at hv
        simp [hψ, hv.1, hv.2]), Finset.prod_union hdR0P]
      congr 1
      · exact Finset.prod_congr rfl fun t ht => by simp [hψ, ht]
      · exact Finset.prod_congr rfl fun u hu => by
          simp [hψ, hu, fun h => hd.pd_R0 hu h]
    rw [hψprod]
    -- the leaves by core point
    have hfib : ∏ h ∈ H3, d.gL RF S p n K1 b ks h (k (d.α h)) =
        ∏ t ∈ d.R0, ∏ h ∈ H3.filter (fun h => d.α h = t), d.gL RF S p n K1 b ks h (k t) := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := d.α) (t := d.R0)
        (fun h hh => hd.leaf h (hH3L h hh))]
      exact Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun h hh => by
        rw [(Finset.mem_filter.1 hh).2]
    rw [hfib]
    unfold S090Data.core
    have hpf : ∀ t ∈ d.R0, (n.choose (k t) : ℝ) * s090e p n (k t) *
        ∏ h ∈ H3.filter (fun h => d.α h = t), d.gL RF S p n K1 b ks h (k t) ≤
        d.Xc RF S p K1 ks t * ((n : ℝ) ^ k t / (k t) ! *
          Real.exp (-(d.ρc p t * n * Real.exp (-ω * k t)))) := fun t ht => by
      have := hd.fiber_bound (n := n) (K1 := K1) (b := b) (ks := ks) hp0 hp1 ht (hkR t ht)
      rw [s088_qpow hp1] at this
      convert this using 6; simp [s088ω, hω]
    have hKA' : ∀ x ∈ d.R0, (K : ℝ) - A ≤ k x := fun x hx => by
      have h1 : K - A ≤ k x := le_trans hKA (hkR x hx)
      rcases le_or_gt A K with h | h
      · have : ((K - A : ℕ) : ℝ) = K - A := by rw [Nat.cast_sub h]
        rw [← this]; exact_mod_cast h1
      · have : (K : ℝ) < A := by exact_mod_cast h
        have : (0 : ℝ) ≤ k x := by positivity
        linarith
    have hpw := s087_pointwise d.R0 d.σ (fun x hx => (hd.cycles x hx).1) (n := n) (K := K)
      hK (ω := ω) (A := A) hω0.le (by positivity) (by exact_mod_cast hn) hμ hμ1 (d.ρc p)
      hρpos k hKA'
    have hcross : (1 - p) ^ (∑ x ∈ d.R0, k x * k (d.σ x)) =
        Real.exp (-ω * ∑ x ∈ d.R0, (k x : ℝ) * k (d.σ x)) := by
      rw [s088_qpow hp1]; push_cast; simp [s088ω, hω]
    have hcr0 : 0 ≤ (1 - p) ^ (∑ x ∈ d.R0, k x * k (d.σ x)) := by positivity
    have hP0 : 0 ≤ ∏ u ∈ d.Pd, d.fP RF S p n K1 u (k u) :=
      Finset.prod_nonneg fun u _ => hfP0 _ _
    calc (∏ x ∈ d.R0, (n.choose (k x) : ℝ) * s090e p n (k x)) *
          (1 - p) ^ (∑ x ∈ d.R0, k x * k (d.σ x)) *
          (∏ u ∈ d.Pd, d.fP RF S p n K1 u (k u)) *
          ∏ t ∈ d.R0, ∏ h ∈ H3.filter (fun h => d.α h = t), d.gL RF S p n K1 b ks h (k t)
        = (∏ t ∈ d.R0, ((n.choose (k t) : ℝ) * s090e p n (k t) *
            ∏ h ∈ H3.filter (fun h => d.α h = t), d.gL RF S p n K1 b ks h (k t))) *
          (1 - p) ^ (∑ x ∈ d.R0, k x * k (d.σ x)) *
          ∏ u ∈ d.Pd, d.fP RF S p n K1 u (k u) := by
          simp only [Finset.prod_mul_distrib]; ring
      _ ≤ (∏ t ∈ d.R0, d.Xc RF S p K1 ks t * ((n : ℝ) ^ k t / (k t) ! *
            Real.exp (-(d.ρc p t * n * Real.exp (-ω * k t))))) *
          (1 - p) ^ (∑ x ∈ d.R0, k x * k (d.σ x)) *
          ∏ u ∈ d.Pd, d.fP RF S p n K1 u (k u) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (Finset.prod_le_prod₀ (fun t _ => ?_) hpf) hcr0) hP0
          have : 0 ≤ ∏ h ∈ H3.filter (fun h => d.α h = t), d.gL RF S p n K1 b ks h (k t) :=
            Finset.prod_nonneg fun h _ => gL_nonneg hp0 hp1 _ _
          unfold s090e; positivity
      _ = (∏ t ∈ d.R0, d.Xc RF S p K1 ks t) * ((∏ t ∈ d.R0, ((n : ℝ) ^ k t / (k t) ! *
            Real.exp (-(d.ρc p t * n * Real.exp (-ω * k t))))) *
          Real.exp (-ω * ∑ x ∈ d.R0, (k x : ℝ) * k (d.σ x))) *
          ∏ u ∈ d.Pd, d.fP RF S p n K1 u (k u) := by
          rw [hcross, Finset.prod_mul_distrib]; ring
      _ ≤ (∏ t ∈ d.R0, d.Xc RF S p K1 ks t) * (∏ x ∈ d.R0,
            (Real.exp (K * Real.log (1 / d.ρc p x)) *
              s087g K ω A μ (d.ρc p x) ((k x : ℝ) - K))) *
          ∏ u ∈ d.Pd, d.fP RF S p n K1 u (k u) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpw
            (Finset.prod_nonneg fun t _ => hXc0 t)) hP0
      _ = _ := by rw [← Finset.prod_mul_distrib]
  have hψ0 : ∀ v x, 0 ≤ ψ v x := fun v x => by
    simp only [hψ]
    split_ifs
    · unfold s087g; exact mul_nonneg (hXc0 _) (by positivity)
    · exact hfP0 _ _
    · exact zero_le_one
  have hsum : ∀ v, ∑ x ∈ box3 v, ψ v x ≤
      (if v ∈ d.R0 then d.Xc RF S p K1 ks v * Real.exp (K * Real.log (1 / d.ρc p v)) *
        s090C87 ω s c0 L
      else if v ∈ d.Pd then ∑ x ∈ d.box RF S K1 b v, d.fP RF S p n K1 v x else 1) := by
    intro v
    by_cases hv : v ∈ d.R0
    · simp only [hψ, hv, ↓reduceIte, hbox3R v hv]
      rw [← Finset.mul_sum, ← Finset.mul_sum, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (hXc0 v)
      have h1 := s087_single_sum (K := K) (A := A) (μ := μ) (ρ := d.ρc p v) (c0 := c0)
        (L := L) s hω0 hK hμ1 hμ2 (hs v hv) ?_ hL hc0 hAL hKbig b
      · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_)
          (fun _ _ _ => by unfold s087g; positivity)) h1
        have := Finset.mem_Icc.1 hx
        exact Finset.mem_Icc.2 ⟨le_trans hKA this.1, this.2⟩
      · -- `ρ ≤ 1`
        unfold S090Data.ρc
        split_ifs with h1 h2
        · rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤
            (s090leaves d.Lf d.α v).card)]
        · have : 0 ≤ d.Θ (1 - p) v := Finset.sum_nonneg fun _ _ => by positivity
          linarith
        · norm_num
    · by_cases hP : v ∈ d.Pd
      · simp only [hψ, hv, hP, ↓reduceIte, hbox3RP v (Or.inr hP)]
        exact le_rfl
      · simp [hψ, hv, hP, hbox3O v hv hP]
  calc _ ≤ ∑ k ∈ Fintype.piFinset box3, ∏ v, ψ v (k v) := Finset.sum_le_sum hpt
    _ = ∏ v, ∑ x ∈ box3 v, ψ v x := (Finset.prod_univ_sum box3 ψ).symm
    _ ≤ ∏ v, (if v ∈ d.R0 then d.Xc RF S p K1 ks v * Real.exp (K * Real.log (1 / d.ρc p v)) *
          s090C87 ω s c0 L
        else if v ∈ d.Pd then ∑ x ∈ d.box RF S K1 b v, d.fP RF S p n K1 v x else 1) :=
        Finset.prod_le_prod₀ (fun v _ => Finset.sum_nonneg fun x _ => hψ0 v x)
          fun v _ => hsum v
    _ = _ := by
        rw [← Finset.prod_subset (Finset.subset_univ (d.R0 ∪ d.Pd)) (fun v _ hv => by
          simp only [Finset.mem_union, not_or] at hv
          simp [hv.1, hv.2]), Finset.prod_union hdR0P]
        congr 1
        · exact Finset.prod_congr rfl fun t ht => by simp [ht]
        · exact Finset.prod_congr rfl fun u hu => by simp [hu, fun h => hd.pd_R0 hu h]

open Classical in
/-- **The sum over the sizes** for a set that is sharply bounded with leaves. -/
theorem sharp_total (hp0 : 0 < p) (hp1 : p < 1) {n K1 b ks K A s : ℕ} {μ c0 L : ℝ}
    (hn : 1 ≤ n) (hK1 : 1 ≤ K1) (hK : 1 ≤ K) (hKA : K - A ≤ K1)
    (hks : (n : ℝ) * (1 - p) ^ ks ≤ K1 / Real.exp 2)
    (h4 : (n : ℝ) * (1 - p) ^ K1 * (1 - p) ^ K1 ≤ 1 / 4)
    (hμ : μ = n * Real.exp (-Real.log (1 / (1 - p)) * K) / K) (hμ1 : 1 ≤ μ)
    (hμ2 : μ ≤ 2 * Real.exp (Real.log (1 / (1 - p))))
    (hs : ∀ t ∈ d.R0, Real.exp (-Real.log (1 / (1 - p)) * s) ≤ d.ρc p t)
    (hL : 1 ≤ L) (hc0 : 0 ≤ c0) (hAL : Real.log (1 / (1 - p)) * A ≤ c0 * Real.log L)
    (hKbig : Real.log (2 * Real.exp (Real.log (1 / (1 - p)))) +
      2 * Real.log (1 / (1 - p)) * A + 1 ≤
        min (Real.log (1 / (1 - p)) ^ 2 / (2 * (s + 1))) (Real.log (1 / (1 - p)) / 2) * K) :
    ∑ k ∈ Fintype.piFinset (d.box RF S K1 b),
        (∏ v, (n.choose (k v) : ℝ)) * (2 * d.W RF S p n k) ≤
      2 * ((∏ t ∈ d.R0, d.Xc RF S p K1 ks t * Real.exp (K * Real.log (1 / d.ρc p t)) *
        s090C87 (Real.log (1 / (1 - p))) s c0 L) *
      ∏ u ∈ d.Pd, ∑ x ∈ d.box RF S K1 b u, d.fP RF S p n K1 u x) := by
  calc _ = 2 * ∑ k ∈ Fintype.piFinset (d.box RF S K1 b),
        (∏ v, (n.choose (k v) : ℝ)) * d.W RF S p n k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ 2 * ∑ k ∈ Fintype.piFinset (d.box RF S K1 b),
      d.core p n k * (∏ h ∈ d.Lf \ d.ML, d.fL RF S p n K1 h (k h) (k (d.α h))) *
        (∏ t ∈ d.Mg, d.fR p n K1 t (k (d.rep t)) (k t)) *
        (∏ w ∈ d.Wc RF S p, (n.choose (k w) : ℝ) * (1 - p) ^ (k w * k (d.α w))) *
        (∏ u ∈ d.U \ d.Wc RF S p, s088pend n (1 - p) (k u) (k (d.α u))) *
        ∏ u ∈ d.Pd, d.fP RF S p n K1 u (k u) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk =>
          hd.pointwise hp0 hp1 hK1 hk) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left ((hd.sum_hang (ks := ks) hp0 hp1 hK1 hks h4).trans
        (hd.core_sum hp0 hp1 hn hK1 hK hKA hμ hμ1 hμ2 hs hL hc0 hAL hKbig)) (by norm_num)

omit hd in
/-- `c^K ≤ n^{log_{1/q} c}` for `c ≥ 1`, `K ≤ L`, `n = e^{ωL}`. -/
lemma s090_pow_le_rpow {ω L c : ℝ} {n K : ℕ} (hω : 0 < ω) (hn : (n : ℝ) = Real.exp (ω * L))
    (hKL : (K : ℝ) ≤ L) (hc : 1 ≤ c) : c ^ K ≤ (n : ℝ) ^ (Real.log c / ω) := by
  rw [hn, ← Real.exp_mul, ← Real.exp_log (by linarith : (0 : ℝ) < c), ← Real.exp_natCast_mul,
    Real.log_exp]
  refine Real.exp_le_exp.2 ?_
  have h0 : 0 ≤ Real.log c := Real.log_nonneg hc
  have : ω * L * (Real.log c / ω) = L * Real.log c := by field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_right hKL h0

open Classical in
/-- **The cost of a core point** in powers of `n`. -/
lemma cost_le (hp0 : 0 < p) (hp1 : p < 1) {n K1 K c2 : ℕ} {L τ : ℝ} (hn1 : 1 ≤ n)
    (hn : (n : ℝ) = Real.exp (Real.log (1 / (1 - p)) * L)) (hKL : (K : ℝ) ≤ L)
    (hK1K : K1 ≤ K) (hτ : (n : ℝ) * (1 - p) ^ K1 ≤ τ) (hτ1 : 1 ≤ τ) {t : V} (ht : t ∈ d.R0) :
    d.Xc RF S p K1 (K + c2) t * Real.exp (K * Real.log (1 / d.ρc p t)) ≤
      2 ^ (c2 + 1) * τ ^ d.Gv.card * (n : ℝ) ^ (d.δ t) := by
  set ω := Real.log (1 / (1 - p)) with hω
  have hω0 : 0 < ω := s088ω_pos hp0 hp1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hq0 : 0 ≤ 1 - p := by linarith
  have hτG : 1 ≤ τ ^ d.Gv.card := one_le_pow₀ hτ1
  have h2c : (1 : ℝ) ≤ 2 ^ (c2 + 1) := one_le_pow₀ (by norm_num)
  have hnδ : 0 ≤ (n : ℝ) ^ (d.δ t) := by positivity
  have hexp : ∀ r : ℝ, 0 < r → Real.exp (K * Real.log (1 / r)) = (1 / r) ^ K := fun r hr => by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  -- `X ≤ n^δ` suffices
  have hfin : ∀ X : ℝ, X ≤ (n : ℝ) ^ (d.δ t) →
      X ≤ 2 ^ (c2 + 1) * τ ^ d.Gv.card * (n : ℝ) ^ (d.δ t) := fun X hX => by
    have : (n : ℝ) ^ (d.δ t) ≤ 2 ^ (c2 + 1) * τ ^ d.Gv.card * (n : ℝ) ^ (d.δ t) := by
      have := one_le_mul_of_one_le_of_one_le h2c hτG
      nlinarith
    linarith
  rcases hd.cost t ht with ⟨hM, hδ⟩ | ⟨hM, -⟩
  · -- merged
    simp only [S090Data.Xc, S090Data.ρc, hM, ↓reduceIte]
    set m := (s090leaves d.Lf d.α t).card
    have hm : 1 ≤ m := by have := (hd.merged t hM).1; omega
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    rw [hexp _ (by positivity), one_div_one_div]
    refine hfin _ ?_
    rw [hδ]
    have h1 : ((1 + (m : ℝ)) / m) ^ (m * K1) ≤ ((1 + (m : ℝ)) / m) ^ (m * K) :=
      pow_le_pow_right₀ (by rw [le_div_iff₀ hm0]; linarith) (Nat.mul_le_mul_left _ hK1K)
    have h2 : ((1 + (m : ℝ)) / m) ^ (m * K) * (1 + m) ^ K = s090zeta m ^ K := by
      rw [s090zeta, pow_mul, ← mul_pow]
      congr 1
      rw [div_pow, add_comm 1 m, pow_succ]
      ring
    have hz : 1 ≤ s090zeta m := by
      rw [s090zeta, le_div_iff₀ (by positivity), one_mul]
      calc (m : ℝ) ^ m ≤ (1 + m) ^ m := pow_le_pow_left₀ hm0.le (by linarith) m
        _ ≤ (1 + m) ^ (1 + m) := pow_le_pow_right₀ (by linarith) (by omega)
    calc _ ≤ ((1 + (m : ℝ)) / m) ^ (m * K) * (1 + m) ^ K :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = s090zeta m ^ K := h2
      _ ≤ _ := s090_pow_le_rpow hω0 hn hKL hz
  · rcases hd.class_of ht hM with hP | hC | hT
    · obtain ⟨-, -, hΘ, hδ⟩ := hd.pl_spec hP
      simp only [S090Data.Xc, S090Data.ρc, hM, hP, ↓reduceIte, one_mul]
      have hρ : 0 < 1 - d.Θ (1 - p) t := by linarith
      rw [hexp _ hρ]
      refine hfin _ ?_
      rw [hδ]
      refine s090_pow_le_rpow hω0 hn hKL ?_
      rw [le_div_iff₀ hρ]
      have : 0 ≤ d.Θ (1 - p) t := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    · obtain ⟨-, -, l, -, -, -, hδ⟩ := hd.cap_spec hC
      have hnP : t ∉ d.Pl p := fun h => hd.pl_cap_disj h hC
      simp only [S090Data.Xc, S090Data.ρc, hM, hnP, hC, ↓reduceIte]
      rw [hexp _ (by norm_num), hδ]
      have h4 := s090_pow_le_rpow hω0 hn hKL (c := 4) (by norm_num)
      have : (2 : ℝ) * 2 ^ (K + c2) * (1 / (1 / 2)) ^ K = 2 ^ (c2 + 1) * 4 ^ K := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
      rw [this]
      have h0 : (0 : ℝ) ≤ 2 ^ (c2 + 1) := by positivity
      calc (2 : ℝ) ^ (c2 + 1) * 4 ^ K ≤ 2 ^ (c2 + 1) * (n : ℝ) ^ (Real.log 4 / ω) :=
            mul_le_mul_of_nonneg_left h4 h0
        _ ≤ 2 ^ (c2 + 1) * τ ^ d.Gv.card * (n : ℝ) ^ (Real.log 4 / ω) := by
            have : (0 : ℝ) ≤ (n : ℝ) ^ (Real.log 4 / ω) := by positivity
            nlinarith [mul_le_mul_of_nonneg_left hτG (mul_nonneg h0 this)]
        _ = _ := by rw [s090lg]
    · obtain ⟨-, -, l, hl, -, -, -, hδ⟩ := hd.tie_spec hT
      have hnP : t ∉ d.Pl p := fun h => (Finset.mem_sdiff.1 hT).2 (Finset.mem_union_left _ h)
      have hnC : t ∉ d.Cap RF S p := fun h =>
        (Finset.mem_sdiff.1 hT).2 (Finset.mem_union_right _ h)
      simp only [S090Data.Xc, S090Data.ρc, hM, hnP, hnC, ↓reduceIte, hl, Finset.sum_singleton]
      rw [hexp _ (by norm_num), hδ]
      set dl := d.dcnt l
      have hdG : dl ≤ d.Gv.card := Finset.card_filter_le _ _
      have hqK : (1 - p) ^ K1 ≤ τ / n := by rw [le_div_iff₀ hn0]; linarith
      have h1 : (2 : ℝ) ^ K1 ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hK1K
      have h2 : (1 - p) ^ (dl * K1) ≤ (τ / n) ^ dl := by
        rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (by positivity) hqK dl
      have h4 := s090_pow_le_rpow hω0 hn hKL (c := 4) (by norm_num)
      have hτd : τ ^ dl ≤ τ ^ d.Gv.card := pow_le_pow_right₀ hτ1 hdG
      have hnd : (n : ℝ) ^ (s090lg (1 - p) 4 - dl) = (n : ℝ) ^ (Real.log 4 / ω) / (n : ℝ) ^ dl := by
        rw [Real.rpow_sub hn0, Real.rpow_natCast]; rfl
      rw [hnd]
      calc (2 : ℝ) ^ K1 * (1 - p) ^ (dl * K1) * (1 / (1 / 2)) ^ K
          ≤ 2 ^ K * (τ / n) ^ dl * 2 ^ K := by
            rw [one_div_one_div]
            exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity))
              (by positivity)
        _ = 4 ^ K * τ ^ dl / (n : ℝ) ^ dl := by
            rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, div_pow]; ring
        _ ≤ (n : ℝ) ^ (Real.log 4 / ω) * τ ^ dl / (n : ℝ) ^ dl := by
            gcongr
        _ ≤ 2 ^ (c2 + 1) * τ ^ d.Gv.card * ((n : ℝ) ^ (Real.log 4 / ω) / (n : ℝ) ^ dl) := by
            rw [mul_div_assoc]
            have h0 : 0 ≤ (n : ℝ) ^ (Real.log 4 / ω) / (n : ℝ) ^ dl := by positivity
            have := one_le_mul_of_one_le_of_one_le h2c hτG
            calc (n : ℝ) ^ (Real.log 4 / ω) * (τ ^ dl / (n : ℝ) ^ dl) =
                  τ ^ dl * ((n : ℝ) ^ (Real.log 4 / ω) / (n : ℝ) ^ dl) := by ring
              _ ≤ τ ^ d.Gv.card * ((n : ℝ) ^ (Real.log 4 / ω) / (n : ℝ) ^ dl) :=
                  mul_le_mul_of_nonneg_right hτd h0
              _ ≤ _ := by
                  have h0' : 0 ≤ τ ^ d.Gv.card * ((n : ℝ) ^ (Real.log 4 / ω) / (n : ℝ) ^ dl) :=
                    mul_nonneg (by positivity) h0
                  nlinarith [mul_le_mul_of_nonneg_right h2c h0']

end S090Data.Valid

end Modal.Random
