import Maths.Statements.S100
import Maths.Statements.S052

/-!
# Lemma 100(a) for frame 215 at `p = 1/2`: frame 215 satisfies (X)

Statement files `100-join-lemma.md` ("When the hypotheses hold", (a), frame 215),
`101-three-joins-present.md` (Theorem 101 uses (X) for frame 215); monograph chapter 7.

The configurations are the triples `ω = (S, C, P)` of disjoint sets of sizes `k, c, j` of S045
(`Modal.S045.Good`: `S` independent and (g1)–(g5)). `G_ω` splits as `A_ω ∧ I_ω`
(`s100f215_good_iff`):
`A_ω` is the part on the arrows inside `U_ω = S ∪ C ∪ P` and `I_ω` asks every point outside
`U_ω` to send arrows into `S`, `C`, `P` and to receive one from `C` — cross arrows, required
present (X1). On `G_ω` the clusters `(P, C, S)` satisfy the set equations of frame 215 (X2;
`D` is not needed). The count `W` is S045's `Wc` (`s100f215_W_eq`), so (X3) follows from S045's
second moment (`ratio_half_le`) by Chebyshev (`s100_cheb_lower`): `Pr(W < E[W]/2) ≤ 4 ratio → 0`.

* `s100f215X k c j`: the data (X1), (X2) for sizes `k, c, j`.
* `s100f215_X3`: at `p = 1/2` with the sizes `kk, cc, jj` of S045,
  `Pr(W < E[W]/2) → 0` and `E[W] = ∑_ω Pr(G_ω)`.
-/

namespace Modal

open Modal.Random Modal.S045 Finset Filter Topology Real

variable {n : ℕ} {p : ℝ}

/-- An event that is increasing in all coordinates is increasing in those of any `K`. -/
lemma s100_incr_of_mono {ι : Type*} [DecidableEq ι] {A : (ι → Bool) → Prop}
    (h : ∀ x y, (∀ i, x i = true → y i = true) → A x → A y) (K : Finset ι) :
    s100Incr K A := fun x i _ hx => h _ _ (fun j hj => by
      by_cases hji : j = i
      · subst hji; simp
      · rw [Function.update_of_ne hji] at hj ⊢; exact hj) hx

/-- The configurations: triples `(S, C, P)`. -/
abbrev s100Ω (n : ℕ) := Σ _ : Finset (Fin n), Σ _ : Finset (Fin n), Finset (Fin n)

/-- The family `Ω`: disjoint triples of sizes `k, c, j` (as in S045's `Wc`). -/
def s100Ωs (n k c j : ℕ) : Finset (s100Ω n) :=
  (powersetCard k univ).sigma fun S => (powersetCard c (univ \ S)).sigma fun C =>
    powersetCard j (univ \ (S ∪ C))

/-- `U_ω = S ∪ C ∪ P`. -/
def s100U (ω : s100Ω n) : Finset (Fin n) := ω.1 ∪ ω.2.1 ∪ ω.2.2

/-- The clusters of `y₁, y₂, y₃` of frame 215: `P`, `C`, `S`. -/
def s100P215 (ω : s100Ω n) (t : Fin 3) : Finset (Fin n) :=
  if t = 0 then ω.2.2 else if t = 1 then ω.2.1 else ω.1

/-- The part of `G_ω` on the arrows inside `U_ω`. -/
def s100A215 (ω : s100Ω n) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ u ∈ ω.1, ∀ v ∈ ω.1, x (u, v) = false) ∧
  (∀ u ∈ ω.2.1, ∀ v ∈ ω.1 ∪ ω.2.2, x (u, v) = false) ∧
  (∀ u ∈ s100U ω, u ∉ ω.1 → u ∉ ω.2.1 → ∃ v ∈ ω.1, x (u, v) = true) ∧
  (∀ u ∈ s100U ω, ∃ v ∈ ω.2.1, x (u, v) = true) ∧
  (∀ u ∈ s100U ω, u ∉ ω.2.1 → ∃ v ∈ ω.2.2, x (u, v) = true)

/-- The part of `G_ω` on the arrows with one end in `U_ω`. -/
def s100I215 (ω : s100Ω n) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ u ∉ s100U ω, (∃ v ∈ ω.1, x (u, v) = true) ∧ (∃ v ∈ ω.2.1, x (u, v) = true) ∧
    (∃ v ∈ ω.2.1, x (v, u) = true) ∧ (∃ v ∈ ω.2.2, x (u, v) = true)

lemma s100_mem_Ωs {k c j : ℕ} {ω : s100Ω n} (h : ω ∈ s100Ωs n k c j) :
    ω.1.card = k ∧ ω.2.1.card = c ∧ ω.2.2.card = j ∧ Disjoint ω.1 ω.2.1 ∧
      Disjoint ω.1 ω.2.2 ∧ Disjoint ω.2.1 ω.2.2 := by
  obtain ⟨S, C, P⟩ := ω
  simp only [s100Ωs, mem_sigma] at h
  obtain ⟨hS, hC, hP⟩ := h
  obtain ⟨hSC, hCc⟩ := mem_range_C hC
  obtain ⟨hSP, hCP, hPc⟩ := mem_range_P hP
  exact ⟨(mem_powersetCard.1 hS).2, hCc, hPc, hSC, hSP, hCP⟩

/-- `G_ω = A_ω ∧ I_ω`. -/
lemma s100f215_good_iff {ω : s100Ω n} (x : Fin n × Fin n → Bool) :
    Good ω.1 ω.2.1 ω.2.2 x ↔ s100A215 ω x ∧ s100I215 ω x := by
  obtain ⟨S, C, P⟩ := ω
  simp only [Good, s100A215, s100I215, s100U, mem_union, not_or]
  constructor
  · rintro ⟨g1, g2, g3, g4, g5, g6⟩
    exact ⟨⟨g1, g2, fun u _ h1 h2 => g3 u h1 h2, fun u _ => g4 u, fun u _ h => g6 u h⟩,
      fun u ⟨⟨h1, h2⟩, h3⟩ => ⟨g3 u h1 h2, g4 u, g5 u h1 h2 h3, g6 u h2⟩⟩
  · rintro ⟨⟨a1, a2, a3, a4, a5⟩, i⟩
    refine ⟨a1, a2, fun u h1 h2 => ?_, fun u => ?_, fun u h1 h2 h3 => (i u ⟨⟨h1, h2⟩, h3⟩).2.2.1,
      fun u h => ?_⟩
    · by_cases hP : u ∈ P
      · exact a3 u (Or.inr hP) h1 h2
      · exact (i u ⟨⟨h1, h2⟩, hP⟩).1
    · by_cases hU : (u ∈ S ∨ u ∈ C) ∨ u ∈ P
      · exact a4 u hU
      · simp only [not_or] at hU; exact (i u hU).2.1
    · by_cases hU : (u ∈ S ∨ u ∈ C) ∨ u ∈ P
      · exact a5 u hU h
      · simp only [not_or] at hU; exact (i u hU).2.2.2

lemma s100_frame215_nR (c t : Fin 3) :
    ¬ frame215 (some c) (some t) ↔ (c = 1 ∧ t = 0) ∨ (c = 1 ∧ t = 2) ∨ (c = 2 ∧ t = 2) := by
  fin_cases c <;> fin_cases t <;> simp [frame215, s017codeFrame, s017codeB] <;> decide

/-- **(X1), (X2) for frame 215** with sizes `k, c, j ≥ 1`. -/
def s100f215X (k c j : ℕ) (hk : 1 ≤ k) (hc : 1 ≤ c) (hj : 1 ≤ j) :
    s100X frame215 p n (k + c + j) where
  Ω := s100Ω n
  Ωs := s100Ωs n k c j
  U := s100U
  P := s100P215
  A := s100A215
  I := s100I215
  card_U ω hω := by
    obtain ⟨h1, h2, h3, -⟩ := s100_mem_Ωs hω
    refine (card_union_le _ _).trans ?_
    have := card_union_le ω.1 ω.2.1
    omega
  fam ω hω := by
    obtain ⟨h1, h2, h3, d1, d2, d3⟩ := s100_mem_Ωs hω
    refine ⟨fun t => ?_, fun t t' htt => ?_⟩
    · fin_cases t <;> simp [s100P215] <;> apply card_pos.1 <;> omega
    · fin_cases t <;> fin_cases t' <;> simp_all [s100P215, disjoint_comm]
  sub ω hω t := by
    fin_cases t <;> simp [s100P215, s100U] <;> intro v hv <;> simp [hv]
  depA ω hω := by
    intro x y hxy
    have e : ∀ u ∈ s100U ω, ∀ v ∈ s100U ω, x (u, v) = y (u, v) := fun u hu v hv =>
      hxy (u, v) ⟨hu, hv⟩
    have hS : ∀ u ∈ ω.1, u ∈ s100U ω := fun u hu => by simp [s100U, hu]
    have hC : ∀ u ∈ ω.2.1, u ∈ s100U ω := fun u hu => by simp [s100U, hu]
    have hP : ∀ u ∈ ω.2.2, u ∈ s100U ω := fun u hu => by simp [s100U, hu]
    have hSP : ∀ u ∈ ω.1 ∪ ω.2.2, u ∈ s100U ω := fun u hu => by
      rcases mem_union.1 hu with h | h
      · exact hS u h
      · exact hP u h
    simp only [s100A215]
    refine and_congr (forall₂_congr fun u hu => forall₂_congr fun v hv => by
        rw [e u (hS u hu) v (hS v hv)])
      (and_congr (forall₂_congr fun u hu => forall₂_congr fun v hv => by
        rw [e u (hC u hu) v (hSP v hv)])
      (and_congr (forall₂_congr fun u hu => forall_congr' fun _ => forall_congr' fun _ =>
        exists_congr fun v => and_congr_right fun hv => by rw [e u hu v (hS v hv)])
      (and_congr (forall₂_congr fun u hu => exists_congr fun v => and_congr_right fun hv => by
        rw [e u hu v (hC v hv)])
      (forall₂_congr fun u hu => forall_congr' fun _ => exists_congr fun v =>
        and_congr_right fun hv => by rw [e u hu v (hP v hv)]))))
  depI ω hω := by
    intro x y hxy
    have hcr : ∀ u ∉ s100U ω, ∀ v ∈ s100U ω, x (u, v) = y (u, v) ∧ x (v, u) = y (v, u) := by
      intro u hu v hv
      exact ⟨hxy (u, v) (by simp [s100cross, hu, hv]), hxy (v, u) (by simp [s100cross, hu, hv])⟩
    have hS : ∀ u ∈ ω.1, u ∈ s100U ω := fun u hu => by simp [s100U, hu]
    have hC : ∀ u ∈ ω.2.1, u ∈ s100U ω := fun u hu => by simp [s100U, hu]
    have hP : ∀ u ∈ ω.2.2, u ∈ s100U ω := fun u hu => by simp [s100U, hu]
    simp only [s100I215]
    refine forall₂_congr fun u hu => and_congr (exists_congr fun v => and_congr_right fun hv => by
        rw [(hcr u hu v (hS v hv)).1])
      (and_congr (exists_congr fun v => and_congr_right fun hv => by rw [(hcr u hu v (hC v hv)).1])
      (and_congr (exists_congr fun v => and_congr_right fun hv => by rw [(hcr u hu v (hC v hv)).2])
        (exists_congr fun v => and_congr_right fun hv => by rw [(hcr u hu v (hP v hv)).1])))
  incI ω hω := s100_incr_of_mono (fun x y hxy h u hu => by
    obtain ⟨⟨v1, h1, e1⟩, ⟨v2, h2, e2⟩, ⟨v3, h3, e3⟩, ⟨v4, h4, e4⟩⟩ := h u hu
    exact ⟨⟨v1, h1, hxy _ e1⟩, ⟨v2, h2, hxy _ e2⟩, ⟨v3, h3, hxy _ e3⟩, ⟨v4, h4, hxy _ e4⟩⟩) _
  eqs ω hω x hA hI _ := by
    obtain ⟨-, -, -, d1, d2, d3⟩ := s100_mem_Ωs hω
    obtain ⟨g1, g2, g3, g4, -, g6⟩ := (s100f215_good_iff (ω := ω) x).2 ⟨hA, hI⟩
    intro t w
    simp only [s100_frame215_nR, s100InZ]
    fin_cases t
    · -- `Z(P) = C`
      simp only [s100P215, Fin.zero_eta, Fin.isValue, ↓reduceIte, and_true, or_false,
        exists_eq_left, one_ne_zero, Fin.reduceEq, and_false]
      constructor
      · intro hz
        by_contra hw
        obtain ⟨v, hv, hx⟩ := g6 w hw
        rw [hz v hv] at hx; exact Bool.false_ne_true hx
      · intro hw v hv
        exact g2 w hw v (mem_union_right _ hv)
    · -- `Z(C) = ∅`
      simp only [s100P215, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, Fin.reduceEq,
        and_false, false_and, or_self, exists_false, iff_false, not_forall]
      obtain ⟨v, hv, hx⟩ := g4 w
      exact ⟨v, hv, by rw [hx]; simp⟩
    · -- `Z(S) = C ∪ S`
      constructor
      · intro hz
        by_cases hwS : w ∈ ω.1
        · exact ⟨2, by decide, by simp [s100P215, hwS]⟩
        by_cases hwC : w ∈ ω.2.1
        · exact ⟨1, by decide, by simp [s100P215, hwC]⟩
        obtain ⟨v, hv, hx⟩ := g3 w hwS hwC
        have := hz v (by simpa [s100P215] using hv)
        rw [this] at hx; exact absurd hx (by simp)
      · rintro ⟨c, hc, hw⟩ v hv
        have hv' : v ∈ ω.1 := by simpa [s100P215] using hv
        fin_cases c
        · simp at hc
        · simp only [s100P215] at hw; simp at hw
          exact g2 w hw v (mem_union_left _ hv')
        · simp only [s100P215] at hw; simp at hw
          exact g1 w hw v hv'

/-! ## (X3) at `p = 1/2` -/

/-- **Chebyshev, the lower tail**: `Pr(f < E f/2) ≤ 4 (E[f²]/E[f]² - 1)`. -/
theorem s100_cheb_lower {ι : Type*} [Fintype ι] [DecidableEq ι] (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (f : (ι → Bool) → ℝ) (hμ : 0 < ex p f) :
    pr p (fun x => f x < ex p f / 2) ≤ 4 * (ex p (fun x => f x ^ 2) / ex p f ^ 2 - 1) := by
  classical
  set μ := ex p f with hμdef
  have h1 : ∑ x, wt p x * (f x - μ) ^ 2 = ex p (fun x => f x ^ 2) - μ ^ 2 := by
    have e : ∑ x, wt p x * (f x - μ) ^ 2 =
        ex p (fun x => f x ^ 2) - 2 * μ * μ + μ ^ 2 * ∑ x : ι → Bool, wt p x := by
      have e2 : 2 * μ * μ = 2 * μ * ∑ x, wt p x * f x := rfl
      rw [e2, ex, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e, sum_wt]; ring
  have key : μ ^ 2 / 4 * pr p (fun x => f x < μ / 2) ≤ ex p (fun x => f x ^ 2) - μ ^ 2 := by
    rw [← h1, pr, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hw := wt_nonneg hp hp1 x
    split_ifs with h
    · have : μ ^ 2 / 4 ≤ (f x - μ) ^ 2 := by nlinarith
      nlinarith
    · simp only [mul_zero]; exact mul_nonneg hw (sq_nonneg _)
  have hμ2 : 0 < μ ^ 2 := by positivity
  rw [mul_sub, mul_div_assoc', le_sub_iff_add_le, mul_one, le_div_iff₀ hμ2]
  nlinarith

/-- `W` is S045's count `Wc`. -/
lemma s100f215_W_eq (k c j : ℕ) (hk : 1 ≤ k) (hc : 1 ≤ c) (hj : 1 ≤ j)
    (x : Fin n × Fin n → Bool) :
    (s100f215X (p := p) (n := n) k c j hk hc hj).W x = Wc k c j x := by
  classical
  unfold s100X.W Wc NS
  change ∑ ω ∈ s100Ωs n k c j, _ = _
  rw [s100Ωs, Finset.sum_sigma]
  refine sum_congr rfl fun S _ => ?_
  rw [Finset.sum_sigma]
  refine sum_congr rfl fun C _ => sum_congr rfl fun P _ => ?_
  change (if s100A215 ⟨S, C, P⟩ x ∧ s100I215 ⟨S, C, P⟩ x then (1 : ℝ) else 0) = ind _ x
  unfold ind
  have := s100f215_good_iff (ω := ⟨S, C, P⟩) x
  by_cases h : Good S C P x
  · have h' := this.1 h
    simp only [h', h, and_self, ↓reduceIte]
  · have h' : ¬ (s100A215 ⟨S, C, P⟩ x ∧ s100I215 ⟨S, C, P⟩ x) := fun h' => h (this.2 h')
    simp only [h', h, ↓reduceIte]

/-- The sizes of S045, at least `1`. -/
noncomputable def s100k (n : ℕ) : ℕ := max (kk n) 1
noncomputable def s100c (n : ℕ) : ℕ := max (cc n) 1
noncomputable def s100j (n : ℕ) : ℕ := max (jj n) 1

/-- **(X) for frame 215 at `p = 1/2`**: the configurations of S045. -/
noncomputable def s100d215 (n : ℕ) : s100X frame215 (1 / 2) n (s100k n + s100c n + s100j n) :=
  s100f215X (s100k n) (s100c n) (s100j n) (le_max_right _ _) (le_max_right _ _)
    (le_max_right _ _)

/-- `M_n = E[W] = ∑_ω Pr(G_ω)`. -/
noncomputable def s100M215 (n : ℕ) : ℝ :=
  ∑ ω ∈ (s100d215 n).Ωs, pr (1 / 2) (fun x => (s100d215 n).A ω x ∧ (s100d215 n).I ω x)

lemma s100M215_eq (n : ℕ) :
    s100M215 n = ex (1 / 2) (Wc (n := n) (s100k n) (s100c n) (s100j n)) := by
  classical
  rw [s100M215, ← s100_ex_count]
  congr 1; funext x
  exact s100f215_W_eq (s100k n) (s100c n) (s100j n) _ _ _ x

/-- **(X3) for frame 215 at `p = 1/2`**: `M_n > 0` eventually and `Pr(W < M_n/2) → 0`. -/
theorem s100f215_X3 :
    (∀ᶠ n in atTop, 0 < s100M215 n) ∧
    Tendsto (fun n => pr (1 / 2) (fun x => (s100d215 n).W x < 1 / 2 * s100M215 n)) atTop
      (𝓝 0) := by
  classical
  obtain ⟨R, hle, hR⟩ := S052.ratio_half_le
  have hsizes : ∀ᶠ n in atTop, s100k n = kk n ∧ s100c n = cc n ∧ s100j n = jj n ∧
      1 ≤ kk n ∧ 1 ≤ cc n ∧ 1 ≤ jj n ∧ kk n + cc n + jj n < n := by
    filter_upwards [facts_eventually] with n F
    have h1 := F.hk
    have h2 := F.hk.trans F.hkc
    have h3 := F.hk.trans F.hkj
    have h4 := F.hnt
    refine ⟨max_eq_left h1, max_eq_left h2, max_eq_left h3, h1, h2, h3, by omega⟩
  have hpos : ∀ᶠ n in atTop, 0 < s100M215 n := by
    filter_upwards [hsizes] with n ⟨e1, e2, e3, h1, h2, h3, h4⟩
    rw [s100M215_eq, e1, e2, e3, ex_W]
    exact ex_W_pos (by norm_num) (by norm_num) h1 h2 h3 h4.le
  refine ⟨hpos, ?_⟩
  have hb : ∀ᶠ n in atTop, pr (1 / 2) (fun x => (s100d215 n).W x < 1 / 2 * s100M215 n) ≤
      4 * R n := by
    filter_upwards [hsizes, hle, hpos] with n ⟨e1, e2, e3, h1, h2, h3, h4⟩ hRn hMn
    have hW : ∀ x, (s100d215 n).W x = Wc (n := n) (kk n) (cc n) (jj n) x := fun x => by
      rw [← e1, ← e2, ← e3]; exact s100f215_W_eq _ _ _ _ _ _ x
    have hM : s100M215 n = ex (1 / 2) (Wc (n := n) (kk n) (cc n) (jj n)) := by
      rw [s100M215_eq, e1, e2, e3]
    rw [hM] at hMn ⊢
    simp_rw [hW, one_div_mul_eq_div]
    refine (s100_cheb_lower (by norm_num) (by norm_num) _ hMn).trans ?_
    have he : 0 < e0 (1 - 1 / 2) (kk n) (cc n) (jj n) :=
      e0_pos (by norm_num) (by norm_num) h1 h2 h3
    have h2le := ex_W_sq_le (n := n) (l1 := ll1 n) (l2 := ll2 n) (l3 := ll3 n)
      (θ := (2 : ℝ) ^ ll1 n) (θ' := (2 : ℝ) ^ ll3 n) (p := 1 / 2) (by norm_num) (by norm_num)
      (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)) he
    have hEW := ex_W (p := 1 / 2) (n := n) (kk n) (cc n) (jj n)
    unfold S052.ratio at hRn
    rw [← hEW] at hRn
    have hsq : 0 < ex (1 / 2) (Wc (n := n) (kk n) (cc n) (jj n)) ^ 2 := by positivity
    have := div_le_div_of_nonneg_right h2le hsq.le
    linarith
  have h4R : Tendsto (fun n => 4 * R n) atTop (𝓝 0) := by simpa using hR.const_mul 4
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4R
    (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _) hb

end Modal
