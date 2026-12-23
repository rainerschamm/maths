import Maths.Random.S186Rat
import Maths.Random.S185Good

/-!
# S186B, part 1: Theorem 186 with leaf groups (`2^{a_Y} > r`), the general theorem

Monograph chapter 6 (`\stno{186}`, Theorem 6.56), statement file
`186-determined-schemes-with-one-choice.md`.

The frame `𝓕` (`RF'` on `Option (Fin m')`) has leaf groups; `𝓕̂` (`RF` on `Option (Fin m)`) is
`𝓕` with every group merged into one leaf, and has a scheme with one choice *without* leaf groups
(`S186gIs RF ch`). As in `S185`: `π : Fin m' → Fin m`, `idx`, `r`, with `RF' a b ↔ RF (π a) (π b)`
(so the points of a group are twins). The restriction (`hr`): every group `g` (`r g ≥ 2`) is a
leaf of `𝓕̂` which is not the remainder of the choice node, and `r g < 2^{a_Y}` for its source
`Y` (the group may hang under the chosen point `c` or elsewhere).

Construction: the configurations and the event `G_ω` of Theorem 186 for `𝓕̂` (`s186gG`); a group
is one cluster of `k = ⌊β_Y L⌋` points (Theorem 184's size; it is not the remainder), split into
`r` parts by rank mod `r` (`s185part`). The new event `s186bG` is `G_ω` and the part requirements
(every point to which (R2) for `g` applies sends an arrow into every part), and `W'` counts the
configurations with it. Then
* `W' ≤ W` pointwise, so `E[W'²] ≤ E[W²]` (`s186b_ex_sq_le`);
* `Pr(G_ω ∧ parts) ≥ (1 - η) Pr(G_ω)` by Harris's inequality (`s186b_pr_good_ge`), with
  `η = n ∑_{r_g ≥ 2} r_g 2^{-⌊k_g/r_g⌋}`, so `E[W'] ≥ (1 - η) E[W]`; `η → 0` is
  `s185_eta_tendsto` (the sizes of the groups are Theorem 184's);
* `E[W'²]/E[W']² ≤ (E[W²]/E[W]²)/(1-η)²`, and the bound of `s186g_ratio_G` applies;
* a good configuration gives a partition of `𝓕` (`s186b_mapsOnto`): the `j`-th leaf of a group
  gets the `j`-th part.

`S186Bgen`: the theorem; `s186b_present_of_data`: the same with closed rational data (the proof
of `s186g_present_of_data` with the last step replaced).
-/

namespace Modal.GenSM

open Finset Filter Topology Modal.Random Modal.S045

variable {m n : ℕ}

/-! ## The event with parts -/

/-- The part requirements of the groups: every point to which (R2) for `g` applies sends an
arrow into every part of `ω g`. -/
def s186bParts (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (ch : S186gScheme m) (r : Fin m → ℕ) (ω : Fin (m + 1) → Finset (Fin n))
    (x : Fin n × Fin n → Bool) : Prop :=
  ∀ u g, 2 ≤ r g → u ∉ s186gNin RF ch ω g →
    ∀ j < r g, ∃ w ∈ s185part (ω g.castSucc) (r g) j, x (u, w) = true

/-- **The good event with groups.** -/
def s186bG (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (ch : S186gScheme m) (r : Fin m → ℕ) (ω : Fin (m + 1) → Finset (Fin n))
    (x : Fin n × Fin n → Bool) : Prop :=
  s186gG RF ch ω x ∧ s186bParts RF ch r ω x

/-- **`W'`**: the number of configurations with the event with groups. -/
noncomputable def s186bW (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (ch : S186gScheme m) (r : Fin m → ℕ) (k : Fin (m + 1) → ℕ) (x : Fin n × Fin n → Bool) : ℝ :=
  gsm_W (s062Cfg n k) (fun _ => 1) (s186bG RF ch r) x

variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {ch : S186gScheme m}

/-! ## Harris -/

/-- The arrows of the part requirements. -/
noncomputable def s186bK (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (ch : S186gScheme m) (r : Fin m → ℕ) (ω : Fin (m + 1) → Finset (Fin n)) :
    Finset (Fin n × Fin n) := by
  classical
  exact univ.filter fun i => ∃ g, 2 ≤ r g ∧ i.1 ∉ s186gNin RF ch ω g ∧ i.2 ∈ ω g.castSucc

lemma s186b_mem_K {r : Fin m → ℕ} {ω : Fin (m + 1) → Finset (Fin n)} {i : Fin n × Fin n} :
    i ∈ s186bK RF ch r ω ↔ ∃ g, 2 ≤ r g ∧ i.1 ∉ s186gNin RF ch ω g ∧ i.2 ∈ ω g.castSucc := by
  classical
  simp [s186bK]

lemma s186b_K_notA {k : Fin (m + 1) → ℕ} {r : Fin m → ℕ} {ω : Fin (m + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) {i : Fin n × Fin n} (hi : i ∈ s186bK RF ch r ω) :
    i ∉ s186gA RF ch ω := by
  obtain ⟨u, w⟩ := i
  obtain ⟨g, -, hu, hw⟩ := s186b_mem_K.1 hi
  intro hA
  obtain ⟨a, b, hab, ha, hb⟩ := s184_mem_A.1 hA
  have e : b = g.castSucc := s186g_eq_of_mem hω hb hw
  subst e
  exact hu (s186g_mem_Nin.2 ⟨a, hab, ha⟩)

lemma s186b_parts_dep (r : Fin m → ℕ) (ω : Fin (m + 1) → Finset (Fin n)) :
    Modal.Random.DependsOn (s186bParts RF ch r ω) ↑(s186bK RF ch r ω) := by
  have key : ∀ x y : Fin n × Fin n → Bool, (∀ i ∈ (↑(s186bK RF ch r ω) : Set _), x i = y i) →
      s186bParts RF ch r ω x → s186bParts RF ch r ω y := by
    intro x y hxy hx u g hg hu j hj
    obtain ⟨w, hw, hx'⟩ := hx u g hg hu j hj
    refine ⟨w, hw, ?_⟩
    rw [← hxy (u, w) (Finset.mem_coe.2 (s186b_mem_K.2 ⟨g, hg, hu, s185_part_sub _ _ _ hw⟩))]
    exact hx'
  intro x y hxy
  exact ⟨key x y hxy, key y x fun i hi => (hxy i hi).symm⟩

lemma s186b_parts_incr (r : Fin m → ℕ) (ω : Fin (m + 1) → Finset (Fin n)) :
    s100Incr (s186bK RF ch r ω) (s186bParts RF ch r ω) := by
  intro x i _ hx u g hg hu j hj
  obtain ⟨w, hw, hx'⟩ := hx u g hg hu j hj
  exact ⟨w, hw, s185_upd_true hx'⟩

lemma s186b_good_decr {k : Fin (m + 1) → ℕ} (r : Fin m → ℕ) {ω : Fin (m + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) :
    s100Decr (s186bK RF ch r ω) (fun x => ¬ s186gG RF ch ω x) := by
  intro x i hi hx hG
  refine hx ⟨⟨fun i' hi' => absurd hi' (notMem_empty i'), fun i' hi' => ?_⟩, fun v r' hr' => ?_⟩
  · have hne : i' ≠ i := fun h => s186b_K_notA hω hi (h ▸ hi')
    have := hG.1.2 i' hi'
    rw [Function.update_of_ne hne] at this ⊢; exact this
  · obtain ⟨j, hj, hx'⟩ := hG.2 v r' hr'
    exact ⟨j, hj, s185_upd_true hx'⟩

/-- The part requirements fail with probability at most `η`. -/
theorem s186b_pr_parts_ge {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) {k : Fin (m + 1) → ℕ}
    (r : Fin m → ℕ) {ω : Fin (m + 1) → Finset (Fin n)} (hω : ω ∈ s062Cfg n k) :
    1 - s185η (1 - p) r (fun g => k g.castSucc) n ≤ pr p (s186bParts RF ch r ω) := by
  classical
  set q := 1 - p with hq
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  set S := (univ : Finset (Fin n)) ×ˢ
    ((univ.filter fun g : Fin m => 2 ≤ r g).sigma fun g => range (r g)) with hS
  set B : Fin n × (Σ _ : Fin m, ℕ) → Finset (Fin n × Fin n) :=
    fun t => {t.1} ×ˢ s185part (ω t.2.1.castSucc) (r t.2.1) t.2.2
  have hsub : ∀ x, ¬ s186bParts RF ch r ω x → ∃ t ∈ S, ∀ i ∈ B t, x i = false := by
    intro x hx
    simp only [s186bParts, not_forall, not_exists, not_and] at hx
    obtain ⟨u, g, hg, -, j, hj, h⟩ := hx
    refine ⟨(u, ⟨g, j⟩), ?_, fun i hi => ?_⟩
    · simp [hS, hg, hj]
    · obtain ⟨h1, h2⟩ := mem_product.1 hi
      rw [mem_singleton] at h1
      have := h i.2 h2
      rw [show i = (u, i.2) from Prod.ext h1 rfl]
      simpa using this
  have hcard : ∀ t ∈ S, (k t.2.1.castSucc / r t.2.1) ≤ (B t).card := by
    intro t ht
    simp only [hS, mem_product, mem_sigma, mem_filter, mem_univ, true_and, mem_range] at ht
    simp only [B, card_product, card_singleton, one_mul]
    have := s185_part_card (ω t.2.1.castSucc) ht.2
    rwa [(s062_mem_cfg.1 hω).1] at this
  have hb : pr p (fun x => ¬ s186bParts RF ch r ω x) ≤
      s185η q r (fun g => k g.castSucc) n := by
    calc pr p (fun x => ¬ s186bParts RF ch r ω x)
        ≤ pr p (fun x => ∃ t ∈ S, ∀ i ∈ B t, x i = false) := pr_mono hp hp1 hsub
      _ ≤ ∑ t ∈ S, pr p (fun x => ∀ i ∈ B t, x i = false) := pr_exists_le hp hp1 _ _
      _ ≤ ∑ t ∈ S, q ^ (k t.2.1.castSucc / r t.2.1) := by
          refine Finset.sum_le_sum fun t ht => ?_
          rw [pr_allFalse]
          exact pow_le_pow_of_le_one hq0 hq1 (hcard t ht)
      _ = s185η q r (fun g => k g.castSucc) n := by
          rw [hS, Finset.sum_product]
          simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [Finset.sum_sigma, s185η, Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr rfl fun g _ => ?_
          simp only [Finset.sum_const, card_range, nsmul_eq_mul]
          ring
  have := pr_add_not (p := p) (s186bParts RF ch r ω)
  linarith

/-- **The probability of one configuration**: `(1 - η) Pr(G_ω) ≤ Pr(G_ω ∧ parts)`. -/
theorem s186b_pr_good_ge {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) {k : Fin (m + 1) → ℕ}
    (r : Fin m → ℕ) {ω : Fin (m + 1) → Finset (Fin n)} (hω : ω ∈ s062Cfg n k) :
    (1 - s185η (1 - p) r (fun g => k g.castSucc) n) * pr p (s186gG RF ch ω) ≤
      pr p (s186bG RF ch r ω) := by
  classical
  set P := s186bParts RF ch r ω
  set G := s186gG RF ch ω
  have hH := s100_harris hp hp1 (s186bK RF ch r ω) P (fun x => ¬ G x) (s186b_parts_dep r ω)
    (s186b_parts_incr r ω) (s186b_good_decr r hω)
  have h1 := s100_pr_add_compl (p := p) G P
  have h2 := pr_add_not (p := p) G
  have hcomm : pr p (s186bG RF ch r ω) = pr p (fun x => G x ∧ P x) := rfl
  have hPG : pr p P * pr p G ≤ pr p (s186bG RF ch r ω) := by
    rw [hcomm]
    have e : pr p (fun x => ¬ G x ∧ P x) = pr p (fun x => P x ∧ ¬ G x) :=
      pr_congr fun x => and_comm
    nlinarith [pr_nonneg hp hp1 P]
  exact le_trans (mul_le_mul_of_nonneg_right (s186b_pr_parts_ge hp hp1 r hω)
    (pr_nonneg hp hp1 G)) hPG

/-! ## The moments of `W'` against those of `W` -/

lemma s186b_ex_sq_le (r : Fin m → ℕ) (k : Fin (m + 1) → ℕ) :
    ex (1 / 2) (fun x => s186bW RF ch r k (n := n) x ^ 2) ≤
      ex (1 / 2) (fun x => s186gW RF ch k (n := n) x ^ 2) := by
  unfold s186bW s186gW
  rw [gsm_ex_W_sq, gsm_ex_W_sq]
  refine Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun ω' _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact pr_mono (by norm_num) (by norm_num) fun x h => ⟨h.1.1, h.2.1⟩

lemma s186b_ex_ge (r : Fin m → ℕ) (k : Fin (m + 1) → ℕ) :
    (1 - s185η (1 - 1 / 2) r (fun g => k g.castSucc) n) *
        ex (1 / 2) (s186gW RF ch k (n := n)) ≤ ex (1 / 2) (s186bW RF ch r k (n := n)) := by
  unfold s186bW s186gW
  rw [gsm_ex_W, gsm_ex_W, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω hω => ?_
  rw [one_mul, one_mul]
  exact s186b_pr_good_ge (by norm_num) (by norm_num) r hω

lemma s186b_ratio_aux {S S' E E' g e : ℝ} (hE : 0 < E) (he : 0 < e) (hE' : e * E ≤ E')
    (hS : S' ≤ S) (hS0 : 0 ≤ S') (hg : S / E ^ 2 ≤ g) : S' / E' ^ 2 ≤ g / e ^ 2 := by
  have heE : 0 < e * E := mul_pos he hE
  have h1 : S' / E' ^ 2 ≤ S / (e * E) ^ 2 :=
    div_le_div₀ (hS0.trans hS) hS (by positivity) (pow_le_pow_left₀ heE.le hE' 2)
  have h2 : S / (e * E) ^ 2 = S / E ^ 2 / e ^ 2 := by
    rw [mul_pow]; field_simp
  rw [h2] at h1
  exact h1.trans (div_le_div_of_nonneg_right hg (by positivity))

/-! ## The partition -/

section partition

variable {m' : ℕ} {RF' : Option (Fin m') → Option (Fin m') → Prop}

/-- **Lemma A(b)** with groups: a good configuration of `𝓕̂` with clusters of at least `r`
points gives a partition of `𝓕` (the `j`-th leaf of a group gets the `j`-th part; `Q` goes to
the central cluster). -/
theorem s186b_mapsOnto (hsc : S186gIs RF ch) (π : Fin m' → Fin m) (idx : Fin m' → ℕ)
    (r : Fin m → ℕ) (hF : ∀ a b, RF' a b ↔ RF (a.map π) (b.map π))
    (hidx : ∀ a, idx a < r (π a)) (hinj : ∀ a b, π a = π b → idx a = idx b → a = b)
    (hsurj : ∀ g, ∀ j < r g, ∃ a, π a = g ∧ idx a = j) (hr1 : ∀ g, 1 ≤ r g)
    {k : Fin (m + 1) → ℕ} {ω : Fin (m + 1) → Finset (Fin n)} (hω : ω ∈ s062Cfg n k)
    {x : Fin n × Fin n → Bool} (hG : s186bG RF ch r ω x) (hk : ∀ g, r g ≤ k g.castSucc)
    (hA : ∃ v, v ∉ s062U ω) (hout : ∀ u, ∃ v ∉ s062U ω, x (u, v) = true) :
    Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RF' := by
  classical
  set X : Fin m' → Finset (Fin n) :=
    fun a => s185part (ω (π a).castSucc) (r (π a)) (idx a) with hXdef
  have hXsub : ∀ a, X a ⊆ ω (π a).castSucc := fun a => s185_part_sub _ _ _
  have hd := (s062_mem_cfg.1 hω).2
  have hX : ∀ a b, a ≠ b → Disjoint (X a) (X b) := by
    intro a b hab
    by_cases hp : π a = π b
    · have hi : idx a ≠ idx b := fun h => hab (hinj a b hp h)
      simp only [hXdef, hp]
      exact s185_part_disj _ _ hi
    · exact (hd _ _ fun e => hp (s186g_cs_inj e)).mono (hXsub a) (hXsub b)
  have hcov : ∀ g u, u ∈ ω g.castSucc → ∃ a, π a = g ∧ u ∈ X a := by
    intro g u hu
    obtain ⟨j, hj, hu'⟩ := s185_part_cover (r := r g) (by have := hr1 g; omega) hu
    obtain ⟨a, rfl, rfl⟩ := hsurj g j hj
    exact ⟨a, rfl, hu'⟩
  have hne : ∀ a, (X a).Nonempty := by
    intro a
    rw [← Finset.card_pos]
    have h1 := s185_part_card (ω (π a).castSucc) (hidx a)
    rw [(s062_mem_cfg.1 hω).1] at h1
    have h2 : 1 ≤ k (π a).castSucc / r (π a) :=
      (Nat.one_le_div_iff (by have := hr1 (π a); omega)).2 (hk (π a))
    exact lt_of_lt_of_le h2 h1
  have hnone : ∀ v, v ∉ s062U ω → s059toF X v = none := fun v hv =>
    s059toF_none fun i hi => hv (s062_sub_U ω _ (hXsub i hi))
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
    exact s186g_neg hG.1 (s184_mem_A.2 ⟨(π a).castSucc, (π b).castSucc, by simpa using h,
      hXsub a ((s059toF_eq_some hX u a).1 hu), hXsub b ((s059toF_eq_some hX v b).1 hv)⟩)
  · intro u t ht
    rcases t with _ | c'
    · obtain ⟨v, hv, hx⟩ := hout u
      exact ⟨v, hnone v hv, hx⟩
    · set g := π c'
      have hu : u ∉ s186gNin RF ch ω g := by
        rw [s186g_mem_Nin]
        rintro ⟨b, hb, hub⟩
        rcases s186g_cases b with ⟨b', rfl⟩ | rfl
        · obtain ⟨a', rfl, ha'⟩ := hcov b' u hub
          rw [s059toF_some hX ha', hF] at ht
          exact hb (by simpa using ht)
        · exact hb (s186g_rf_Q _)
      by_cases h2 : 2 ≤ r g
      · obtain ⟨w, hw, hx⟩ := hG.2 u g h2 hu (idx c') (hidx c')
        exact ⟨w, s059toF_some hX hw, hx⟩
      · have hr : r g = 1 := by have := hr1 g; omega
        have hic : idx c' = 0 := by have h' : idx c' < r g := hidx c'; omega
        obtain ⟨w, hw, hx⟩ := s186g_R2 hG.1 g u hu
        have hw' : w ∈ X c' := by
          simp only [hXdef, hic]
          rw [show r (π c') = 1 from hr, s185_part_one]
          exact hw
        exact ⟨w, s059toF_some hX hw', hx⟩

end partition

/-! ## The theorem -/

omit [DecidableRel RF] in
/-- `η` of the configurations of Theorem 186 is `η` of Theorem 184's sizes (the groups are not
the remainder). -/
lemma s186b_eta_eq (hsc : S186gIs RF ch) (r : Fin m → ℕ) (a : Fin m → ℝ) (ξ : ℝ) (n : ℕ)
    (hr : ∀ g, 2 ≤ r g → ch.u ≠ some g) :
    s185η (1 - 1 / 2) r (fun g => s186gk ch a ξ n g.castSucc) n =
      s185η (1 - 1 / 2) r (s184k ch.sc a n) n := by
  unfold s185η
  refine Finset.sum_congr rfl fun g _ => ?_
  split_ifs with h
  · dsimp only; rw [s186g_k_t hsc (hr g h)]
  · rfl

/-- **Theorem 186 with leaf groups** (under `r < 2^{a_Y}` at every group source, no group as the
remainder, no large points), at `p = 1/2`. -/
theorem S186Bgen {m' : ℕ} (RF' : Option (Fin m') → Option (Fin m') → Prop)
    (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (π : Fin m' → Fin m) (idx : Fin m' → ℕ) (r : Fin m → ℕ)
    (hbl : ∀ a b, RF' a b ↔ RF (a.map π) (b.map π))
    (hidx : ∀ a, idx a < r (π a)) (hinj : ∀ a b, π a = π b → idx a = idx b → a = b)
    (hsurj : ∀ g, ∀ j < r g, ∃ a, π a = g ∧ idx a = j) (hr1 : ∀ g, 1 ≤ r g)
    (ch : S186gScheme m) (hsc : S186gIs RF ch) (hc : ch.sc.Crit ch.c) (a : Fin m → ℝ)
    (hr : ∀ g, 2 ≤ r g →
      ¬ ch.sc.Crit g ∧ ch.u ≠ some g ∧ (r g : ℝ) < (2 : ℝ) ^ a (ch.sc.par g))
    {ξ : ℝ} (hξ : 1 < ξ) (hξ2 : ch.u ≠ none → 2 ≤ ξ) {φ₀ : ℝ} (hφ₀ : 0 < φ₀)
    (hC1 : ∀ᶠ n in atTop, φ₀ ≤ s186gPhiD ch ξ (fun t => s184β a t n))
    (hC2 : ∀ᶠ n in atTop, φ₀ ≤ s186gH ξ + s186gPhiS ch (fun t => s184β a t n))
    (hC3 : ∀ᶠ n in atTop, φ₀ ≤ Real.log 2 + s186gPhiD ch ξ (fun t => s184β a t n) +
      s186gPhiS ch (fun t => s184β a t n))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (hτ : S184Overlap (s186gRF RF ch) ch.sc.s.castSucc (s186gκ ch a ξ) τ) :
    Modal.Present (1 / 2) RF' := by
  classical
  set T : ℕ → ℕ := fun n => ∑ i, s186gk ch a ξ n i with hTdef
  set η : ℕ → ℝ := fun n => s185η (1 - 1 / 2) r (s184k ch.sc a n) n with hηdef
  have hr' : ∀ g, 2 ≤ r g → ¬ ch.sc.Crit g ∧ (r g : ℝ) < (2 : ℝ) ^ a (ch.sc.par g) :=
    fun g hg => ⟨(hr g hg).1, (hr g hg).2.2⟩
  have hηlim : Tendsto η atTop (𝓝 0) := s185_eta_tendsto ch.sc a r hr'
  have hηe : ∀ n, s185η (1 - 1 / 2) r (fun g => s186gk ch a ξ n g.castSucc) n = η n :=
    fun n => s186b_eta_eq hsc r a ξ n fun g hg => (hr g hg).2.1
  set GF : ℕ → ℝ := fun n =>
    s186gGF (m + m) ((1 + τ) / 2) (s186gKK m a ξ) (s186gIota ch a ξ n) (s059L n) +
      3 * Real.exp (-(φ₀ / 4 * s059L n)) with hGFdef
  have hGF1 : Tendsto GF atTop (𝓝 1) := by
    have hι := s186g_iota_tendsto (ch := ch) (a := a) hξ (s186g_facts (a := a) hc hξ hξ2)
    have h := (s186g_GF_tendsto (m + m) (c := (1 + τ) / 2) (K := s186gKK m a ξ)
      (by linarith) _ hι).add ((Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
        (s059_tendsto_L.const_mul_atTop (by positivity : (0 : ℝ) < φ₀ / 4))))).const_mul 3)
    simpa using h
  -- `E[W] > 0` (the proof of `S186g`)
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < ex (1 / 2) (s186gW RF ch (s186gk ch a ξ n) (n := n)) := by
    filter_upwards [s186g_ev_basic (ch := ch) (a := a) hc hξ hξ2] with n ⟨F, hT2, _, hε1, hRε, hRTε⟩
    unfold s186gW; rw [gsm_ex_W]
    have he0 := s186g_e0_ge hsc F hξ hε1
    have he0pos : 0 < s186gE ch (1 - 1 / 2) (s186gk ch a ξ n) := by linarith
    have hn1 : 1 ≤ n := F.F.n1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hcard := s062_card_cfg_ge (s186gk ch a ξ n) hn1
    have hsum : ∑ i, (s186gk ch a ξ n i : ℝ) = ((∑ i, s186gk ch a ξ n i : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hsum] at hcard
    have hfr : 0 < 1 - ((∑ i, s186gk ch a ξ n i : ℕ) : ℝ) ^ 2 / n := by
      rw [sub_pos, div_lt_one hn0]; exact hT2
    have hN : (0 : ℝ) < (s062Cfg n (s186gk ch a ξ n)).card :=
      lt_of_lt_of_le (mul_pos (Finset.prod_pos fun i _ => by
        have : 0 < n.choose (s186gk ch a ξ n i) := Nat.choose_pos (by
          have : ((s186gk ch a ξ n i : ℕ) : ℝ) ≤ ((∑ j, s186gk ch a ξ n j : ℕ) : ℝ) := by
            exact_mod_cast Finset.single_le_sum (f := s186gk ch a ξ n)
              (fun _ _ => Nat.zero_le _) (mem_univ i)
          have : ((∑ j, s186gk ch a ξ n j : ℕ) : ℝ) ≤ n := by
            nlinarith [sq_nonneg (((∑ j, s186gk ch a ξ n j : ℕ) : ℝ) - 1)]
          exact_mod_cast (show ((s186gk ch a ξ n i : ℕ) : ℝ) ≤ n by linarith))
        exact_mod_cast this) hfr) hcard
    have hpos : 0 < ((s062Cfg n (s186gk ch a ξ n)).card : ℝ) *
        ((1 - 1 / 2 : ℝ) ^ s186gAl RF ch (s186gk ch a ξ n) *
          s186gE ch (1 - 1 / 2) (s186gk ch a ξ n) ^ (n - ∑ i, s186gk ch a ξ n i) *
          (1 - (m + m : ℕ) * (∑ i, s186gk ch a ξ n i : ℕ) * s186gEps m a ξ n)) := by
      have : 0 < 1 - ((m + m : ℕ) : ℝ) * ((∑ i, s186gk ch a ξ n i : ℕ) : ℝ) *
          s186gEps m a ξ n := by linarith
      positivity
    refine lt_of_lt_of_le hpos ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun ω hω => ?_
    rw [one_mul]
    exact s186g_pr_ge hω (le_trans (by positivity) (s186g_hε hsc F hξ ch.sc.s))
      (s186g_hε hsc F hξ)
  have hηh : ∀ᶠ n in atTop, η n ≤ 1 / 2 := hηlim.eventually (ge_mem_nhds (by norm_num))
  refine gsm_present_of_ratio RF' (by norm_num) (by norm_num)
    (fun n => s186bW RF ch r (s186gk ch a ξ n) (n := n)) (fun n x => Deg (T n) x) ?_ ?_
    (fun n => GF n / (1 - η n) ^ 2) ?_ ?_ ?_
  · -- the partition
    filter_upwards [s186g_ev_basic (ch := ch) (a := a) hc hξ hξ2,
      s185_r_le_k ch.sc a r hr1 hr'] with n ⟨F, _, hTn, _⟩ hrk x hx hdg
    unfold s186bW at hx
    obtain ⟨ω, hω, hg⟩ := gsm_W_ne_zero hx
    have hU : (s062U ω).card = T n := s062_card_U hω
    have hTlt : T n < n := by exact_mod_cast hTn
    refine s186b_mapsOnto hsc π idx r hbl hidx hinj hsurj hr1 hω hg (fun g => ?_) ?_ ?_
    · by_cases h2 : 2 ≤ r g
      · rw [s186g_k_t hsc (hr g h2).2.1]; exact hrk g
      · have : r g = 1 := by have := hr1 g; omega
        rw [this]
        by_cases hut : ch.u = some g
        · rw [s186g_k_cs]; simp only [hut, ↓reduceIte]; have := F.kcb; omega
        · rw [s186g_k_t hsc hut]; exact F.F.k1 g
    · by_contra h
      push Not at h
      have : (univ : Finset (Fin n)) ⊆ s062U ω := fun v _ => h v
      have := card_le_card this
      rw [card_univ, Fintype.card_fin, hU] at this
      omega
    · exact s059_out_of_deg hTlt.le hdg _ hU.le
  · -- `E[W'] > 0`
    filter_upwards [hpos, hηh] with n hp hη
    have h := s186b_ex_ge (RF := RF) (ch := ch) r (s186gk ch a ξ n) (n := n)
    rw [hηe] at h
    have : 0 < (1 - η n) * ex (1 / 2) (s186gW RF ch (s186gk ch a ξ n) (n := n)) :=
      mul_pos (by linarith) hp
    exact lt_of_lt_of_le this h
  · -- the ratio
    filter_upwards [hpos, hηh, s186g_ratio_G hsc hc hξ hξ2 hφ₀ hC1 hC2 hC3 hτ0 hτ1 hτ]
      with n hp hη hrat
    have h := s186b_ex_ge (RF := RF) (ch := ch) r (s186gk ch a ξ n) (n := n)
    rw [hηe] at h
    refine s186b_ratio_aux hp (by linarith) h (s186b_ex_sq_le r _) ?_ hrat
    unfold ex
    exact Finset.sum_nonneg fun x _ => mul_nonneg (wt_nonneg (by norm_num) (by norm_num) x)
      (sq_nonneg _)
  · -- the limit
    have h1 : Tendsto (fun n => (1 - η n) ^ 2) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hηlim).pow 2
    have h2 := hGF1.div h1 one_ne_zero
    rw [div_one] at h2
    exact h2
  · have hdeg := s184_deg_tendsto (s186gKt m a ξ) (s186g_Kt_pos hξ) T (by
      filter_upwards [s186g_facts (a := a) hc hξ hξ2] with n F
      exact s186g_T_le F hξ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdeg
      (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _)
      (Eventually.of_forall fun n => pr_not_deg_le (by norm_num) (by norm_num) _)

/-! ## From the data to presence -/

/-- `r^d < 2^A` (`A ≥ 0`) gives `r < 2^{A/d}`. -/
lemma s186b_lt_rpow (d : ℕ) (hd : 0 < d) (r : ℕ) (A : ℤ) (hA : 0 ≤ A)
    (h : r ^ d < 2 ^ A.toNat) : (r : ℝ) < (2 : ℝ) ^ ((A : ℝ) / d) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ ((A : ℝ) / d) := by positivity
  by_contra hle
  push Not at hle
  have h1 : ((2 : ℝ) ^ ((A : ℝ) / d)) ^ d ≤ (r : ℝ) ^ d := pow_le_pow_left₀ hpos hle d
  have h2 : ((2 : ℝ) ^ ((A : ℝ) / d)) ^ d = (2 : ℝ) ^ (A.toNat : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hd0.ne',
      ← Real.rpow_natCast]
    congr 1
    have : ((A.toNat : ℕ) : ℤ) = A := Int.toNat_of_nonneg hA
    exact_mod_cast this.symm
  have h3 : ((r ^ d : ℕ) : ℝ) < ((2 ^ A.toNat : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h3
  linarith

/-- **Theorem 186 with leaf groups from closed data**: as `s186g_present_of_data` for the frame
`𝓕̂` with the groups merged, together with the groups (`π`, `idx`, `r`) and the restriction
`r^d < 2^{A_Y}` (that is `r < 2^{a_Y}`) at every group source, every group a leaf other than the
remainder. -/
theorem s186b_present_of_data {m' : ℕ} (RF' : Option (Fin m') → Option (Fin m') → Prop)
    (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (π : Fin m' → Fin m) (idx : Fin m' → ℕ) (r : Fin m → ℕ)
    (hbl : ∀ a b, RF' a b ↔ RF (a.map π) (b.map π))
    (hidx : ∀ a, idx a < r (π a)) (hinj : ∀ a b, π a = π b → idx a = idx b → a = b)
    (hsurj : ∀ g, ∀ j < r g, ∃ a, π a = g ∧ idx a = j) (hr1 : ∀ g, 1 ≤ r g)
    (ch : S186gScheme m) (hsc : S186gIs RF ch) (hc : ch.sc.Crit ch.c) (d : ℕ) (hd : 0 < d)
    (A : Fin m → ℤ)
    (hr : ∀ g, 2 ≤ r g → ¬ ch.sc.Crit g ∧ ch.u ≠ some g ∧ 0 ≤ A (ch.sc.par g) ∧
      r g ^ d < 2 ^ (A (ch.sc.par g)).toNat) (u : ℕ → ℚ) (hu : s184rTab d u) (ξ : ℚ) (hξ : 1 < ξ)
    (hξ2 : ch.u ≠ none → 2 ≤ ξ) (k₁ k₂ : ℤ) (N : ℕ) (hx1 : |1 - ξ / 2 ^ k₁| ≤ 1 / 2)
    (hx2 : |1 - (ξ - 1) / 2 ^ k₂| ≤ 1 / 2) (φ₀ : ℚ) (hφ₀ : 0 < φ₀)
    (hD : ∀ J : Fin d, φ₀ ≤ s186gLowD ch d u (s184rE d A J) ξ (s186gLnHi ξ k₁ N) ∧
      φ₀ ≤ s186gLowD ch d u (fun t => s184rE d A J t + 1) ξ (s186gLnHi ξ k₁ N))
    (hS : ∀ J : Fin d, φ₀ ≤ ξ * s186gLnLo ξ k₁ N - (ξ - 1) * s186gLnHi (ξ - 1) k₂ N +
        s186gLowS ch d u (s184rE d A J) ∧
      φ₀ ≤ ξ * s186gLnLo ξ k₁ N - (ξ - 1) * s186gLnHi (ξ - 1) k₂ N +
        s186gLowS ch d u (fun t => s184rE d A J t + 1))
    (h3 : ∀ J : Fin d, φ₀ ≤ s184rLo + s186gLowD ch d u (s184rE d A J) ξ (s186gLnHi ξ k₁ N) +
        s186gLowS ch d u (s184rE d A J) ∧
      φ₀ ≤ s184rLo + s186gLowD ch d u (fun t => s184rE d A J t + 1) ξ (s186gLnHi ξ k₁ N) +
        s186gLowS ch d u (fun t => s184rE d A J t + 1))
    (κN : Fin (m + 1) → ℕ) (κD : ℕ) (hκD : 0 < κD) (hκ : ∀ i, s186gκOK ch d u A ξ κN κD i)
    (τN τD : ℕ) (hτD : 0 < τD) (hτ1 : τN < τD) (wL gL : List (List ℕ)) (DN : ℕ) (hDN : 0 < DN)
    (hw : ∀ ab ∈ s184F (s186gRF RF ch), ∀ ab' ∈ s184F (s186gRF RF ch),
      ¬ ((ab.1 = ch.sc.s.castSucc ∧ ab'.1 = ch.sc.s.castSucc) ∨
        (ab.2 = ch.sc.s.castSucc ∧ ab'.2 = ch.sc.s.castSucc)) →
        ∑ i, s184wf wL ab ab' i = DN ∧
        s184wf wL ab ab' 0 ≤ s184gf gL 0 (ab.1, ab'.1) ab.2 ∧
        s184wf wL ab ab' 1 ≤ s184gf gL 1 (ab.1, ab'.1) ab'.2 ∧
        s184wf wL ab ab' 2 ≤ s184gf gL 2 (ab.2, ab'.2) ab.1 ∧
        s184wf wL ab ab' 3 ≤ s184gf gL 3 (ab.2, ab'.2) ab'.1)
    (hcell : ∀ C, (∑ i, ∑ l, s184gf gL i C l * κN l) * τD ≤ τN * DN * κD) :
    Modal.Present (1 / 2) RF' := by
  have hξr : (1 : ℝ) < ξ := by exact_mod_cast hξ
  have hξ0 : (0 : ℚ) ≤ ξ := by linarith
  have hln1 := s186g_ln_bounds ξ k₁ N (by linarith) hx1
  have hln2 := s186g_ln_bounds (ξ - 1) k₂ N (by linarith) hx2
  push_cast at hln2
  have hYc : ch.sc.Crit ch.Y := Or.inr ⟨ch.c, hsc.c_ne, rfl⟩
  -- the three exponents
  have hH := s186g_H_ge hξr hln1.1 hln2.2
  have hC1 := s186g_ev_chord ch.sc d hd A (s186gPhiD ch ξ)
    (fun β β' h => s186g_PhiD_congr hYc h)
    (fun c μ hc hμ0 hμ1 => s186g_chordD ch (by positivity) c (by positivity) hc hμ0 hμ1)
    (φ₀ := (φ₀ : ℝ)) fun J => ⟨le_trans (by exact_mod_cast (hD J).1)
      (s186g_lowD_le ch hd hu _ hξ0 hln1.2), le_trans (by exact_mod_cast (hD J).2)
      (s186g_lowD_le ch hd hu _ hξ0 hln1.2)⟩
  have hC2 := s186g_ev_chord ch.sc d hd A (fun β => s186gH ξ + s186gPhiS ch β)
    (fun β β' h => by beta_reduce; rw [s186g_PhiS_congr hc h])
    (fun c μ hc hμ0 hμ1 => by
      have := s186g_chordS ch c (by positivity) hc hμ0 hμ1; nlinarith)
    (φ₀ := (φ₀ : ℝ)) fun J => ⟨by
      have := s186g_lowS_le ch hd hu (s184rE d A J)
      have h' : (φ₀ : ℝ) ≤ ((ξ * s186gLnLo ξ k₁ N - (ξ - 1) * s186gLnHi (ξ - 1) k₂ N : ℚ) : ℝ) +
          s186gLowS ch d u (s184rE d A J) := by exact_mod_cast (hS J).1
      push_cast at h' this
      linarith, by
      have := s186g_lowS_le ch hd hu (fun t => s184rE d A J t + 1)
      have h' : (φ₀ : ℝ) ≤ ((ξ * s186gLnLo ξ k₁ N - (ξ - 1) * s186gLnHi (ξ - 1) k₂ N : ℚ) : ℝ) +
          s186gLowS ch d u (fun t => s184rE d A J t + 1) := by exact_mod_cast (hS J).2
      rw [Rat.cast_sub, Rat.cast_mul, Rat.cast_mul, Rat.cast_sub, Rat.cast_one] at h'
      linarith⟩
  have hl2 : ((s184rLo : ℚ) : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; unfold s184rLo; push_cast; linarith
  have hC3 := s186g_ev_chord ch.sc d hd A
    (fun β => Real.log 2 + s186gPhiD ch ξ β + s186gPhiS ch β)
    (fun β β' h => by beta_reduce; rw [s186g_PhiD_congr hYc h, s186g_PhiS_congr hc h])
    (fun c μ hc hμ0 hμ1 => by
      have h1 := s186g_chordD ch (ξ := ξ) (by positivity) c (by positivity) hc hμ0 hμ1
      have h2 := s186g_chordS ch c (by positivity) hc hμ0 hμ1
      nlinarith)
    (φ₀ := (φ₀ : ℝ)) fun J => ⟨by
      have a1 := s186g_lowD_le ch hd hu (s184rE d A J) hξ0 hln1.2
      have a2 := s186g_lowS_le ch hd hu (s184rE d A J)
      have h' : (φ₀ : ℝ) ≤ (s184rLo : ℝ) +
          s186gLowD ch d u (s184rE d A J) ξ (s186gLnHi ξ k₁ N) +
          s186gLowS ch d u (s184rE d A J) := by exact_mod_cast (h3 J).1
      push_cast at h' a1 a2
      linarith, by
      have a1 := s186g_lowD_le ch hd hu (fun t => s184rE d A J t + 1) hξ0 hln1.2
      have a2 := s186g_lowS_le ch hd hu (fun t => s184rE d A J t + 1)
      have h' : (φ₀ : ℝ) ≤ (s184rLo : ℝ) +
          s186gLowD ch d u (fun t => s184rE d A J t + 1) ξ (s186gLnHi ξ k₁ N) +
          s186gLowS ch d u (fun t => s184rE d A J t + 1) := by exact_mod_cast (h3 J).2
      linarith⟩
  -- the overlap constant
  have hcert := s184_overlap_certN (s186gRF RF ch) ch.sc.s.castSucc κN κD hκD τN τD hτD
    (s184wf wL) (s184gf gL) DN hDN hw hcell
  have hτD' : (0 : ℝ) < τD := by exact_mod_cast hτD
  refine S186Bgen RF' RF π idx r hbl hidx hinj hsurj hr1 ch hsc hc (fun t => (A t : ℝ) / d)
    (fun g hg => ⟨(hr g hg).1, (hr g hg).2.1,
      s186b_lt_rpow d hd (r g) (A (ch.sc.par g)) (hr g hg).2.2.1 (hr g hg).2.2.2⟩)
    (ξ := (ξ : ℝ)) hξr
    (fun h => by exact_mod_cast hξ2 h) (φ₀ := (φ₀ : ℝ)) (by exact_mod_cast hφ₀) hC1 hC2 hC3
    (τ := (τN : ℝ) / τD) (by positivity) ?_
    (s184_overlap_mono hcert fun i => s186g_κ_le ch hd hu A ξ κN κD hκ i)
  rw [div_lt_one hτD']; exact_mod_cast hτ1

end Modal.GenSM
