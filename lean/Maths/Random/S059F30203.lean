import Maths.Random.S059Tools

/-!
# S59, frame 30203

Frame 30203 (absent arrows `y₁ ↛ y₃`, `y₃ ↛ y₂`, `y₃ ↛ y₄`, `y₄ ↛ y₄`): `S = P₄`,
`C = P₃ = Z(S) \ S`, `P₁ = Z(C)`, `P₂` the points outside `S ∪ C ∪ P₁` that receive no arrow
from `C`. Lemma 38 for these clusters (`s059_mapsOnto_30203`), the failure event given `S` and
`C` with its explicit bound (`s059_pr_fail30203`), the reduction to the second moment of `W''`
(`s059_present30203_of`) and the analysis at `p = 1/2` (`s059_eps30203_le`).
-/

namespace Modal.Random

open Finset Filter Topology Real

variable {n : ℕ}

abbrev frame30203 : Option (Fin 4) → Option (Fin 4) → Prop := s017codeFrame 4 30203

lemma frame30203_iff (a b : Option (Fin 4)) :
    frame30203 a b ↔ ¬ ((a = some 0 ∧ b = some 2) ∨ (a = some 2 ∧ b = some 1) ∨
      (a = some 2 ∧ b = some 3) ∨ (a = some 3 ∧ b = some 3)) := by
  revert a b; decide

/-- Frame 30203: `P_2`, the points outside `S ∪ C ∪ P_1` that receive no arrow from `C`. -/
def s059P2a (x : Fin n × Fin n → Bool) (S : Finset (Fin n)) : Finset (Fin n) :=
  s059NoFrom x (s055cls x S) (S ∪ s055cls x S ∪ s059P1 x S)ᶜ

def s059Xa (x : Fin n × Fin n → Bool) (S : Finset (Fin n)) : Fin 4 → Finset (Fin n) :=
  ![s059P1 x S, s059P2a x S, s055cls x S, S]

def s059Good30203 (x : Fin n × Fin n → Bool) (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ s055Ind S x ∧ (s055cls x S).Nonempty ∧
    (∀ u ∈ S ∪ s055cls x S, s055Sees x u (s055cls x S)) ∧ (s059P1 x S).Nonempty ∧
    (∀ u, s055Sees x u (s059P1 x S)) ∧ (s059P2a x S).Nonempty ∧
    (∀ u ∉ s055cls x S, s055Sees x u (s059P2a x S)) ∧
    ∀ u, s055Sees x u (S ∪ s055cls x S ∪ s059P1 x S ∪ s059P2a x S)ᶜ

theorem s059_mapsOnto_30203 {x : Fin n × Fin n → Bool} {S : Finset (Fin n)}
    (h : s059Good30203 x S) : MapsOnto (fun u v : Fin n => x (u, v) = true) frame30203 := by
  classical
  obtain ⟨hS, hind, hC, hSC, hP1, hP1all, hP2, hP2all, hAall⟩ := h
  have d1 := s059_disj_cls x S
  have d2 := s059_disj_P1 x S
  have d3 := s059_disj_noFrom x (s055cls x S) (S ∪ s055cls x S ∪ s059P1 x S)ᶜ
  rw [compl_compl] at d3
  change Disjoint _ (s059P2a x S) at d3
  simp only [Finset.disjoint_union_left] at d2 d3
  obtain ⟨d2a, d2b⟩ := d2
  obtain ⟨⟨d3a, d3b⟩, d3c⟩ := d3
  have hX : ∀ i j, i ≠ j → Disjoint (s059Xa x S i) (s059Xa x S j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [s059Xa] at hij ⊢ <;>
      first | assumption | exact Disjoint.symm ‹_›
  have e : ∀ v i, s059toF (s059Xa x S) v = some i ↔ v ∈ s059Xa x S i := s059toF_eq_some hX
  have e0 : ∀ v, s059toF (s059Xa x S) v = some 0 ↔ v ∈ s059P1 x S := fun v => e v 0
  have e1 : ∀ v, s059toF (s059Xa x S) v = some 1 ↔ v ∈ s059P2a x S := fun v => e v 1
  have e2 : ∀ v, s059toF (s059Xa x S) v = some 2 ↔ v ∈ s055cls x S := fun v => e v 2
  have e3 : ∀ v, s059toF (s059Xa x S) v = some 3 ↔ v ∈ S := fun v => e v 3
  have eA : ∀ v, v ∈ (S ∪ s055cls x S ∪ s059P1 x S ∪ s059P2a x S)ᶜ →
      s059toF (s059Xa x S) v = none := fun v hv => by
    refine s059toF_none fun i => ?_
    simp only [Finset.mem_compl, Finset.mem_union, not_or] at hv
    fin_cases i <;> simp [s059Xa, hv]
  have see : ∀ u (T : Finset (Fin n)) t, s055Sees x u T →
      (∀ v ∈ T, s059toF (s059Xa x S) v = t) →
      ∃ v, s059toF (s059Xa x S) v = t ∧ x (u, v) = true := fun u T t ⟨v, hv, hx⟩ hT =>
    ⟨v, hT v hv, hx⟩
  refine s059_mapsOnto_toF _ x (s059Xa x S) hX (fun i => ?_) ?_ ?_ ?_
  · fin_cases i
    · exact hP1
    · exact hP2
    · exact hC
    · exact hS
  · obtain ⟨u⟩ : Nonempty (Fin n) := ⟨hS.choose⟩
    obtain ⟨v, hv, -⟩ := hAall u
    exact ⟨v, (s059toF_eq_none hX v).1 (eA v hv)⟩
  · intro u v h
    rw [frame30203_iff, not_not] at h
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [e0] at hu; rw [e2] at hv
      exact s055_mem_Z.1 (Finset.mem_sdiff.1 hu).1 v hv
    · rw [e2] at hu; rw [e1] at hv
      exact (Finset.mem_filter.1 hv).2 u hu
    · rw [e2] at hu; rw [e3] at hv
      exact s055_mem_Z.1 (s055_mem_cls.1 hu).1 v hv
    · rw [e3] at hu hv; exact hind u hu v hv
  · intro u t ht
    rcases t with _ | i
    · exact see u _ _ (hAall u) eA
    · fin_cases i
      · exact see u _ _ (hP1all u) fun v hv => (e0 v).2 hv
      · have hu : u ∉ s055cls x S := fun hu => by
          rw [(e2 u).2 hu] at ht; exact absurd ht (by decide)
        exact see u _ _ (hP2all u hu) fun v hv => (e1 v).2 hv
      · have hu : u ∉ s059P1 x S := fun hu => by
          rw [(e0 u).2 hu] at ht; exact absurd ht (by decide)
        refine see u _ _ ?_ fun v hv => (e2 v).2 hv
        by_cases hSC' : u ∈ S ∪ s055cls x S
        · exact hSC u hSC'
        · refine s055_not_mem_Z.1 fun hZ => hu ?_
          exact Finset.mem_sdiff.2 ⟨hZ, hSC'⟩
      · have hu1 : u ∉ S := fun hu => by
          rw [(e3 u).2 hu] at ht; exact absurd ht (by decide)
        have hu2 : u ∉ s055cls x S := fun hu => by
          rw [(e2 u).2 hu] at ht; exact absurd ht (by decide)
        refine see u _ _ ?_ fun v hv => (e3 v).2 hv
        exact s055_not_mem_Z.1 fun hZ => hu2 (s055_mem_cls.2 ⟨hZ, hu1⟩)

/-! ### Frame 30203: given `S` and its class `a`, the rest works -/

section Fail30203

variable {p : ℝ}

/-- Stage 3 failure (given `b = P_1` and `r`, the points outside `S ∪ a ∪ b` that receive no
arrow from `T`; `T = a` for frame 30203, `T = S` for frame 16253). -/
def s059FrG (S a T b r : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∃ u ∈ Tᶜ, ¬ s055Sees x u r) ∨ (∃ u ∈ Tᶜ, ¬ s055Sees x u ((S ∪ a ∪ b)ᶜ \ r))

/-- Stage 2 failure (given `b = P_1`). -/
def s059FbG (p : ℝ) (S a T b : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∃ u ∈ (univ : Finset (Fin n)), ¬ s055Sees x u b) ∨
    (∃ u ∈ T, ¬ s055Sees x u (S ∪ a ∪ b)ᶜ) ∨
    (1 / 4 * ((S ∪ a ∪ b)ᶜ.card * (1 - p) ^ T.card) ≤
      |((s059NoFrom x T (S ∪ a ∪ b)ᶜ).card : ℝ) - (S ∪ a ∪ b)ᶜ.card * (1 - p) ^ T.card|) ∨
    s059FrG S a T b (s059NoFrom x T (S ∪ a ∪ b)ᶜ) x

/-- The failure event for frame 30203, given `S` and its class `a`. -/
def s059FailG (p : ℝ) (S a T : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∃ u ∈ S ∪ a, ¬ s055Sees x u a) ∨
    1 / 4 * s055mu p S a ≤ |((s055Qa S a x).card : ℝ) - s055mu p S a| ∨
    s059FbG p S a T (s055Qa S a x) x

/-- The failure event for frame 30203. -/
abbrev s059Fail30203 (p : ℝ) (S a : Finset (Fin n)) : (Fin n × Fin n → Bool) → Prop :=
  s059FailG p S a a

lemma s059_dep_FrG (S a T b r : Finset (Fin n)) (hr : r ⊆ (S ∪ a ∪ b)ᶜ) :
    DependsOn (s059FrG S a T b r) {i | i.1 ∉ T ∧ i.2 ∈ (S ∪ a ∪ b)ᶜ} := by
  refine s059_dep_or ((s059_dep_exNoSee _ _).mono ?_) ((s059_dep_exNoSee _ _).mono ?_)
  · rintro i ⟨h1, h2⟩; exact ⟨Finset.mem_compl.1 h1, hr h2⟩
  · rintro i ⟨h1, h2⟩; exact ⟨Finset.mem_compl.1 h1, (Finset.mem_sdiff.1 h2).1⟩

lemma s059_dep_FbG (S a T b : Finset (Fin n)) (hb : b ⊆ (S ∪ a)ᶜ) :
    DependsOn (s059FbG p S a T b) {i : Fin n × Fin n | i.2 ∉ S ∪ a} := by
  have hR : ∀ v ∈ (S ∪ a ∪ b)ᶜ, v ∉ S ∪ a := fun v hv h =>
    Finset.mem_compl.1 hv (Finset.mem_union_left _ h)
  refine s059_dep_or ((s059_dep_exNoSee _ _).mono ?_)
    (s059_dep_or ((s059_dep_exNoSee _ _).mono ?_) (s059_dep_or ?_ ?_))
  · rintro i ⟨-, h2⟩; exact Finset.mem_compl.1 (hb h2)
  · rintro i ⟨-, h2⟩; exact hR _ h2
  · intro x y h
    beta_reduce
    rw [s059_dep_noFrom T _ fun i hi => h i (hR _ hi.2)]
  · intro x y h
    beta_reduce
    rw [s059_dep_noFrom T _ fun i hi => h i (hR _ hi.2)]
    exact s059_dep_FrG S a T b _ (Finset.filter_subset _ _) x y fun i hi => h i (hR _ hi.2)

lemma s059_dep_FailG (S a T : Finset (Fin n)) (had : Disjoint a S) :
    DependsOn (s059FailG p S a T) {i : Fin n × Fin n | i.2 ∈ S}ᶜ := by
  intro x y h
  have ha : ∀ i ∈ {i : Fin n × Fin n | i.2 ∈ a}, x i = y i := fun i hi =>
    h i fun hiS => Finset.disjoint_left.1 had hi hiS
  have hQ : s055Qa S a x = s055Qa S a y := s055_dep_Qa S a ha
  unfold s059FailG
  rw [hQ]
  refine or_congr ?_ (or_congr Iff.rfl ?_)
  · exact (s059_dep_exNoSee _ _) x y fun i hi => ha i hi.2
  · exact s059_dep_FbG S a T _ (Finset.filter_subset _ _) x y fun i hi => h i fun hiS =>
      hi (Finset.mem_union_left _ hiS)

/-- Outside the failure event, `S` (independent, with class `a`) is good. -/
lemma s059_good_of_not_fail30203 {x : Fin n × Fin n → Bool} {S : Finset (Fin n)}
    (hS : S.Nonempty) (hind : s055Ind S x) (hc : (s055cls x S).Nonempty)
    (hF : ¬ s059Fail30203 p S (s055cls x S) x) : s059Good30203 x S := by
  classical
  set a := s055cls x S with ha
  simp only [s059Fail30203, s059FailG, s059FbG, s059FrG, not_or, not_exists, not_and,
    not_not] at hF
  obtain ⟨h1, -, h3, h7, -, h5, h6⟩ := hF
  have hP1 : s059P1 x S = s055Qa S a x := by
    ext u; simp [s059P1, s055Qa, s055_mem_Z, ha, and_comm]
  have hP2 : s059P2a x S = s059NoFrom x a (S ∪ a ∪ s055Qa S a x)ᶜ := by
    rw [s059P2a, hP1]
  obtain ⟨s, hs⟩ := hS
  have hsa : s ∉ a := fun h => (s055_mem_cls.1 h).2 hs
  have hA : (S ∪ a ∪ s059P1 x S ∪ s059P2a x S)ᶜ =
      (S ∪ a ∪ s055Qa S a x)ᶜ \ s059NoFrom x a (S ∪ a ∪ s055Qa S a x)ᶜ := by
    rw [hP1, hP2]; ext v; simp [s059NoFrom]; tauto
  refine ⟨⟨s, hs⟩, hind, hc, h1, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨v, hv, -⟩ := h3 s (Finset.mem_univ _); rw [hP1]; exact ⟨v, hv⟩
  · intro u; rw [hP1]; exact h3 u (Finset.mem_univ _)
  · obtain ⟨v, hv, -⟩ := h5 s (Finset.mem_compl.2 hsa); rw [hP2]; exact ⟨v, hv⟩
  · intro u hu; rw [hP2]; exact h5 u (Finset.mem_compl.2 hu)
  · intro u
    rw [hA]
    by_cases hu : u ∈ a
    · obtain ⟨v, hv, hx⟩ := h7 u hu
      refine ⟨v, Finset.mem_sdiff.2 ⟨hv, fun hvr => ?_⟩, hx⟩
      rw [(Finset.mem_filter.1 hvr).2 u hu] at hx; exact Bool.false_ne_true hx
    · exact h6 u (Finset.mem_compl.2 hu)

/-- The explicit bound for frame 30203 (`k = |S|`, `c = |a|`, `q = 1 - p`, `M = n - k - c`,
`μ = M q^c`, `N = M - 5μ/4`, `μ₂ = N q^c`). -/
noncomputable def s059epsG (q : ℝ) (n k c m : ℕ) : ℝ :=
  let M : ℝ := n - k - c
  let μ := M * q ^ c
  let N := M - 5 / 4 * μ
  let μ₂ := N * q ^ m
  (k + c) * q ^ c + 16 / μ + n * q ^ (3 / 4 * μ) + m * q ^ N + 16 / μ₂ +
    n * q ^ (3 / 4 * μ₂) + n * q ^ (N * (1 - 5 / 4 * q ^ m))

/-- The bound for the failure event (`m = |T|`). -/
theorem s059_pr_failG (hp : 0 ≤ p) (hp1 : p < 1) (S a T : Finset (Fin n))
    (had : Disjoint a S) (hqc' : 5 / 4 * (1 - p) ^ a.card ≤ 1)
    (hq : 5 / 4 * (1 - p) ^ T.card ≤ 1)
    (hμ₂ : 0 < (((n : ℝ) - S.card - a.card) - 5 / 4 * (((n : ℝ) - S.card - a.card) *
      (1 - p) ^ a.card)) * (1 - p) ^ T.card) :
    pr p (s059FailG p S a T) ≤ s059epsG (1 - p) n S.card a.card T.card := by
  classical
  have hp1' : p ≤ 1 := hp1.le
  set q := 1 - p with hqdef
  have hq0 : 0 < q := by linarith
  set k := S.card
  set c := a.card
  set m := T.card
  set M : ℝ := (n : ℝ) - k - c with hM
  set μ := M * q ^ c with hμdef
  set N := M - 5 / 4 * μ with hN
  set μ₂ := N * q ^ m with hμ₂def
  have hqc : 0 < q ^ c := pow_pos hq0 c
  have hqm : 0 < q ^ m := pow_pos hq0 m
  have hN0 : 0 < N := by
    by_contra h; push Not at h; nlinarith
  have hM0 : 0 < M := by
    by_contra h; push Not at h
    have : N = M * (1 - 5 / 4 * q ^ c) := by rw [hN, hμdef]; ring
    nlinarith
  have hμ0 : 0 < μ := mul_pos hM0 hqc
  have hRc : ((S ∪ a)ᶜ.card : ℝ) = M := s059_card_compl_union had
  have hmu : s055mu p S a = μ := by rw [s055mu, hRc]
  -- the inclusion
  let G : Finset (Fin n) → Prop := fun b => b ⊆ (S ∪ a)ᶜ ∧ 3 / 4 * μ < b.card ∧
    (b.card : ℝ) < 5 / 4 * μ
  have hincl : ∀ x, s059FailG p S a T x →
      (∃ u ∈ S ∪ a, ¬ s055Sees x u a) ∨
      (1 / 4 * s055mu p S a ≤ |((s055Qa S a x).card : ℝ) - s055mu p S a| ∨
      (G (s055Qa S a x) ∧ s059FbG p S a T (s055Qa S a x) x)) := by
    intro x hx
    rcases hx with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · by_cases h2 : 1 / 4 * s055mu p S a ≤ |((s055Qa S a x).card : ℝ) - s055mu p S a|
      · exact Or.inr (Or.inl h2)
      · rw [hmu] at h2
        have := s059_dev_le h2
        refine Or.inr (Or.inr ⟨⟨Finset.filter_subset _ _, ?_, ?_⟩, h⟩) <;> linarith [this.1, this.2]
  have hor1 := pr_or_le (p := p) hp hp1' (fun x => ∃ u ∈ S ∪ a, ¬ s055Sees x u a)
    (fun x => 1 / 4 * s055mu p S a ≤ |((s055Qa S a x).card : ℝ) - s055mu p S a| ∨
      (G (s055Qa S a x) ∧ s059FbG p S a T (s055Qa S a x) x))
  have hor2 := pr_or_le (p := p) hp hp1'
    (fun x => 1 / 4 * s055mu p S a ≤ |((s055Qa S a x).card : ℝ) - s055mu p S a|)
    (fun x => G (s055Qa S a x) ∧ s059FbG p S a T (s055Qa S a x) x)
  have hmono := pr_mono hp hp1' hincl
  -- E1
  have hE1 : pr p (fun x => ∃ u ∈ S ∪ a, ¬ s055Sees x u a) ≤ (k + c) * q ^ c := by
    refine (s055_pr_exists_noSee hp hp1' (S ∪ a) a).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hqc.le
    exact_mod_cast Finset.card_union_le S a
  -- E2
  have hE2 : pr p (fun x => 1 / 4 * s055mu p S a ≤
      |((s055Qa S a x).card : ℝ) - s055mu p S a|) ≤ 16 / μ := by
    have := s059_dev_rows (p := p) hp hp1' (S ∪ a)ᶜ a (δ := 1 / 4) (by norm_num)
      (by rw [hRc]; exact hμ0)
    rw [hRc] at this
    rw [hmu]
    refine this.trans (le_of_eq ?_)
    rw [hμdef]; field_simp; norm_num; ring
  -- stage 2
  set εb : ℝ := n * q ^ (3 / 4 * μ) + m * q ^ N + 16 / μ₂ + n * q ^ (3 / 4 * μ₂) +
    n * q ^ (N * (1 - 5 / 4 * q ^ m)) with hεb
  have hεb0 : 0 ≤ εb := by
    have : 0 < μ₂ := hμ₂
    positivity
  have hstage : pr p (fun x => G (s055Qa S a x) ∧ s059FbG p S a T (s055Qa S a x) x) ≤ εb := by
    refine s059_stage hp hp1' (K := {i : Fin n × Fin n | i.2 ∈ a}) (s055Qa S a)
      (fun x y h => s055_dep_Qa S a h) G (s059FbG p S a T)
      (fun b hb => (s059_dep_FbG S a T b hb.1).mono fun i hi hia =>
        hi (Finset.mem_union_right _ hia)) hεb0 ?_
    rintro b ⟨hbsub, hb1, hb2⟩
    set R := (S ∪ a ∪ b)ᶜ with hRdef
    have hRcard : (R.card : ℝ) = M - b.card := by
      rw [hRdef, s059_card_compl_union3 had hbsub]
    have hRN : N < R.card := by rw [hRcard]; linarith
    set μb := (R.card : ℝ) * q ^ m with hμbdef
    have hμb : μ₂ ≤ μb := mul_le_mul_of_nonneg_right hRN.le hqm.le
    have hμb0 : 0 < μb := lt_of_lt_of_le hμ₂ hμb
    let G' : Finset (Fin n) → Prop := fun r => r ⊆ R ∧ 3 / 4 * μb < r.card ∧
      (r.card : ℝ) < 5 / 4 * μb
    have hincl2 : ∀ x, s059FbG p S a T b x →
        ((∃ u ∈ (univ : Finset (Fin n)), ¬ s055Sees x u b) ∨
          (∃ u ∈ T, ¬ s055Sees x u R)) ∨
        (1 / 4 * μb ≤ |((s059NoFrom x T R).card : ℝ) - μb| ∨
          (G' (s059NoFrom x T R) ∧ s059FrG S a T b (s059NoFrom x T R) x)) := by
      intro x hx
      rcases hx with h | h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl h)
      · by_cases h2 : 1 / 4 * μb ≤ |((s059NoFrom x T R).card : ℝ) - μb|
        · exact Or.inr (Or.inl h2)
        · have := s059_dev_le h2
          refine Or.inr (Or.inr ⟨⟨Finset.filter_subset _ _, ?_, ?_⟩, h⟩) <;>
            linarith [this.1, this.2]
    have hm2 := pr_mono hp hp1' hincl2
    have ho1 := pr_or_le (p := p) hp hp1'
      (fun x => (∃ u ∈ (univ : Finset (Fin n)), ¬ s055Sees x u b) ∨
          (∃ u ∈ T, ¬ s055Sees x u R))
      (fun x => 1 / 4 * μb ≤ |((s059NoFrom x T R).card : ℝ) - μb| ∨
          (G' (s059NoFrom x T R) ∧ s059FrG S a T b (s059NoFrom x T R) x))
    have ho2 := pr_or_le (p := p) hp hp1'
      (fun x => ∃ u ∈ (univ : Finset (Fin n)), ¬ s055Sees x u b)
      (fun x => ∃ u ∈ T, ¬ s055Sees x u R)
    have ho3 := pr_or_le (p := p) hp hp1'
      (fun x => 1 / 4 * μb ≤ |((s059NoFrom x T R).card : ℝ) - μb|)
      (fun x => G' (s059NoFrom x T R) ∧ s059FrG S a T b (s059NoFrom x T R) x)
    have hE3 : pr p (fun x => ∃ u ∈ (univ : Finset (Fin n)), ¬ s055Sees x u b) ≤
        n * q ^ (3 / 4 * μ) := by
      have := s059_pr_exists_noSee hp hp1 univ b (t := 3 / 4 * μ) hb1.le
      rwa [Finset.card_univ, Fintype.card_fin] at this
    have hE7 : pr p (fun x => ∃ u ∈ T, ¬ s055Sees x u R) ≤ m * q ^ N :=
      s059_pr_exists_noSee hp hp1 T R hRN.le
    have hE4 : pr p (fun x => 1 / 4 * μb ≤ |((s059NoFrom x T R).card : ℝ) - μb|) ≤
        16 / μ₂ := by
      have := s059_dev_cols (p := p) hp hp1' R T (δ := 1 / 4) (by norm_num) hμb0
      refine this.trans ?_
      rw [show 1 / ((1 / 4 : ℝ) ^ 2 * μb) = 16 / μb by field_simp; norm_num]
      exact div_le_div_of_nonneg_left (by norm_num) hμ₂ hμb
    set εr : ℝ := n * q ^ (3 / 4 * μ₂) + n * q ^ (N * (1 - 5 / 4 * q ^ m)) with hεr
    have hεr0 : 0 ≤ εr := by positivity
    have hst : pr p (fun x => G' (s059NoFrom x T R) ∧ s059FrG S a T b (s059NoFrom x T R) x) ≤
        εr := by
      refine s059_stage hp hp1' (K := {i : Fin n × Fin n | i.1 ∈ T ∧ i.2 ∈ R})
        (fun x => s059NoFrom x T R) (fun x y h => s059_dep_noFrom T R h) G'
        (s059FrG S a T b) (fun r hr => (s059_dep_FrG S a T b r hr.1).mono
          fun i hi hi' => hi.1 hi'.1) hεr0 ?_
      rintro r ⟨hrsub, hr1, hr2⟩
      have hac : (Tᶜ.card : ℝ) ≤ n := by
        have := Finset.card_le_univ Tᶜ; rw [Fintype.card_fin] at this; exact_mod_cast this
      have h5 := s059_pr_exists_noSee hp hp1 Tᶜ r (t := 3 / 4 * μ₂) (by
        have : 3 / 4 * μ₂ ≤ 3 / 4 * μb := by linarith
        linarith)
      have hRr : ((R \ r).card : ℝ) = R.card - r.card := by
        rw [Finset.card_sdiff_of_subset hrsub, Nat.cast_sub (Finset.card_le_card hrsub)]
      have h6 := s059_pr_exists_noSee hp hp1 Tᶜ (R \ r) (t := N * (1 - 5 / 4 * q ^ m)) (by
        rw [hRr]
        have h1 : N * (1 - 5 / 4 * q ^ m) ≤ R.card * (1 - 5 / 4 * q ^ m) :=
          mul_le_mul_of_nonneg_right hRN.le (by linarith)
        have h2 : (r.card : ℝ) < 5 / 4 * (R.card * q ^ m) := hr2
        linarith only [h1, h2])
      have hq1 : 0 ≤ q ^ (3 / 4 * μ₂) := Real.rpow_nonneg hq0.le _
      have hq2 : 0 ≤ q ^ (N * (1 - 5 / 4 * q ^ m)) := Real.rpow_nonneg hq0.le _
      have hor := pr_or_le (p := p) hp hp1' (fun x => ∃ u ∈ Tᶜ, ¬ s055Sees x u r)
        (fun x => ∃ u ∈ Tᶜ, ¬ s055Sees x u (R \ r))
      have heq : pr p (s059FrG S a T b r) = pr p (fun x => (∃ u ∈ Tᶜ, ¬ s055Sees x u r) ∨
          (∃ u ∈ Tᶜ, ¬ s055Sees x u (R \ r))) := rfl
      have h7 := mul_le_mul_of_nonneg_right hac hq1
      have h8 := mul_le_mul_of_nonneg_right hac hq2
      rw [heq]
      linarith only [hor, h5, h6, h7, h8]
    rw [hεb]
    rw [hεr] at hst
    linarith only [hm2, ho1, ho2, ho3, hE3, hE7, hE4, hst]
  have hfin : s059epsG (1 - p) n k c m = (k + c) * q ^ c + 16 / μ + (n * q ^ (3 / 4 * μ) +
      m * q ^ N + 16 / μ₂ + n * q ^ (3 / 4 * μ₂) + n * q ^ (N * (1 - 5 / 4 * q ^ m))) := by
    simp only [s059epsG]; ring
  rw [hfin, ← hεb]
  linarith only [hmono, hor1, hor2, hE1, hE2, hstage]

/-- The bound for frame 30203 (`T = a`). -/
noncomputable abbrev s059eps30203 (q : ℝ) (n k c : ℕ) : ℝ := s059epsG q n k c c

lemma s059_dep_Fail30203 (S a : Finset (Fin n)) (had : Disjoint a S) :
    DependsOn (s059Fail30203 p S a) {i : Fin n × Fin n | i.2 ∈ S}ᶜ :=
  s059_dep_FailG S a a had

theorem s059_pr_fail30203 (hp : 0 ≤ p) (hp1 : p < 1) (S a : Finset (Fin n))
    (had : Disjoint a S) (hq : 5 / 4 * (1 - p) ^ a.card ≤ 1)
    (hμ₂ : 0 < (((n : ℝ) - S.card - a.card) - 5 / 4 * (((n : ℝ) - S.card - a.card) *
      (1 - p) ^ a.card)) * (1 - p) ^ a.card) :
    pr p (s059Fail30203 p S a) ≤ s059eps30203 (1 - p) n S.card a.card :=
  s059_pr_failG hp hp1 S a a had hq hq hμ₂

end Fail30203

open Filter Topology in
/-- **Frame 30203, reduced to the second moment of `W''`** (any `p`): for sizes `k(n)`,
`c(n)` with the explicit bound `s059eps30203 → 0`, if `E W'' > 0` and `E[W''²]/E[W'']² → 1`,
frame 30203 is present. -/
theorem s059_present30203_of {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k c : ℕ → ℕ)
    (hsz : ∀ᶠ n : ℕ in atTop, 1 ≤ k n ∧ 1 ≤ c n ∧ 5 / 4 * (1 - p) ^ c n ≤ 1 ∧
      0 < (((n : ℝ) - k n - c n) - 5 / 4 * (((n : ℝ) - k n - c n) * (1 - p) ^ c n)) *
        (1 - p) ^ c n)
    (hε : Tendsto (fun n => s059eps30203 (1 - p) n (k n) (c n)) atTop (𝓝 0))
    (hpos : ∀ᶠ n : ℕ in atTop,
      0 < ∑ S ∈ (univ : Finset (Fin n)).powersetCard (k n), pr p (s055F'' (c n) S))
    (hsm : Tendsto (fun n => s059ratio p n (k n) (c n)) atTop (𝓝 1)) :
    Modal.Present p frame30203 := by
  refine s059_present_of_W'' hp0 hp1 frame30203 (fun n x S => s059Good30203 x S)
    (fun n x S h => s059_mapsOnto_30203 h) (fun n S a x => s059Fail30203 p S a x) k c
    (fun n => s059eps30203 (1 - p) n (k n) (c n)) (fun n S a had => s059_dep_Fail30203 S a had)
    ?_ ?_ hε hpos hsm
  · filter_upwards [hsz] with n h x S hSk hF hnf
    refine s059_good_of_not_fail30203 ?_ hF.1 ?_ hnf
    · rw [← Finset.card_pos]; omega
    · rw [← Finset.card_pos, hF.2]; omega
  · filter_upwards [hsz] with n h S a hSk had hac
    obtain ⟨-, -, hq, hμ⟩ := h
    have := s059_pr_fail30203 hp0.le hp1 S a had (by rw [hac]; exact hq)
      (by rw [hSk, hac]; exact hμ)
    rwa [hSk, hac] at this


set_option maxHeartbeats 1000000 in
/-- The analysis for frame 30203 at `p = 1/2`. -/
lemma s059_eps30203_le {n k : ℕ} (hn : 1 ≤ n) (hL : 8 ≤ s059L n)
    (hnL : 128 * s059L n ≤ n) (hk : (k : ℝ) ≤ s059L n) :
    1 ≤ s059cw n (4 * s059L n) ∧
    5 / 4 * (1 / 2 : ℝ) ^ s059cw n (4 * s059L n) ≤ 1 ∧
    0 < (((n : ℝ) - k - s059cw n (4 * s059L n)) - 5 / 4 * (((n : ℝ) - k -
      s059cw n (4 * s059L n)) * (1 / 2) ^ s059cw n (4 * s059L n))) *
        (1 / 2) ^ s059cw n (4 * s059L n) ∧
    s059eps30203 (1 / 2) n k (s059cw n (4 * s059L n)) ≤
      12 * s059L n ^ 2 * (2 : ℝ) ^ (-(s059L n / 4)) + 32 / s059L n := by
  set L := s059L n with hLdef
  set c := s059cw n (4 * L) with hcdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL0 : 0 < L := by linarith
  have h4L : Real.logb 2 (4 * L) < L := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity), hLdef, s059_two_pow_L hn]
    linarith
  obtain ⟨hw1, hw2⟩ := s059_window hn (by positivity : 0 < 4 * L) h4L
  obtain ⟨hc1, hcL⟩ := s059_cw_bounds (by linarith : (2 : ℝ) ≤ 4 * L) h4L
  rw [← hcdef] at hw1 hw2 hc1 hcL
  have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  set t := (1 / 2 : ℝ) ^ c with htdef
  have ht0 : 0 < t := by positivity
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  -- `2L/n < t ≤ 4L/n`
  have htl : 2 * L < n * t := by
    have := mul_lt_mul_of_pos_left hw1 hn0
    rw [show (n : ℝ) * (4 * L / (2 * n)) = 2 * L by field_simp; ring] at this; exact this
  have htu : n * t ≤ 4 * L := by
    have := mul_le_mul_of_nonneg_left hw2 hn0.le
    rwa [show (n : ℝ) * (4 * L / n) = 4 * L by field_simp] at this
  set M : ℝ := (n : ℝ) - k - c with hM
  set μ := M * t with hμ
  set N := M - 5 / 4 * μ with hN
  set μ₂ := N * t with hμ₂
  have hnt : n * t ≤ n / 16 := by nlinarith
  have hμ_lo : 5 / 3 * L ≤ μ := by
    have : μ = n * t - (k + c) * t := by rw [hμ, hM]; ring
    rw [this]
    have : (k + c) * t ≤ 2 * L * t := mul_le_mul_of_nonneg_right (by linarith) ht0.le
    have : 2 * L * t * n ≤ 2 * L * (4 * L) := by nlinarith
    have : 2 * L * t ≤ L / 8 := by
      rw [← mul_le_mul_iff_of_pos_right hn0]; nlinarith
    linarith
  have hμ_up : μ ≤ 4 * L := by
    have : μ ≤ n * t := by rw [hμ, hM]; nlinarith
    linarith
  have hN_lo : (n : ℝ) / 2 ≤ N := by rw [hN, hM]; nlinarith
  have hμ₂_lo : 5 / 3 * L ≤ μ₂ := by
    have hNn : (n : ℝ) - 7 * L ≤ N := by rw [hN, hM]; nlinarith
    have : ((n : ℝ) - 7 * L) * t ≤ μ₂ := mul_le_mul_of_nonneg_right hNn ht0.le
    have : 7 * L * t ≤ L / 3 := by
      rw [← mul_le_mul_iff_of_pos_right hn0]; nlinarith
    nlinarith
  have hfac : 3 / 8 ≤ 1 - 5 / 4 * t := by
    have : t ≤ 1 / 16 := by rw [← mul_le_mul_iff_of_pos_left hn0]; nlinarith
    linarith
  refine ⟨hc1, ?_, ?_, ?_⟩
  · have : t ≤ 1 / 16 := by rw [← mul_le_mul_iff_of_pos_left hn0]; nlinarith
    linarith
  · linarith
  · change (k + c) * t + 16 / μ + n * (1 / 2 : ℝ) ^ (3 / 4 * μ) + c * (1 / 2 : ℝ) ^ N +
      16 / μ₂ + n * (1 / 2 : ℝ) ^ (3 / 4 * μ₂) + n * (1 / 2 : ℝ) ^ (N * (1 - 5 / 4 * t)) ≤ _
    set u := (2 : ℝ) ^ (-(L / 4)) with hu
    have hu0 : 0 < u := by positivity
    have hnu : 1 ≤ n * u := by
      rw [hu, ← s059_two_pow_L hn, ← hLdef, ← Real.rpow_add (by norm_num)]
      exact Real.one_le_rpow (by norm_num) (by linarith only [hL])
    have T3 : (n : ℝ) * (1 / 2 : ℝ) ^ (3 / 4 * μ) ≤ u :=
      s059_n_half_le hn (by rw [← hLdef]; linarith only [hμ_lo])
    have T6 : (n : ℝ) * (1 / 2 : ℝ) ^ (3 / 4 * μ₂) ≤ u :=
      s059_n_half_le hn (by rw [← hLdef]; linarith only [hμ₂_lo])
    have T7 : (n : ℝ) * (1 / 2 : ℝ) ^ (N * (1 - 5 / 4 * t)) ≤ u := by
      refine s059_n_half_le hn ?_
      have : (n : ℝ) / 2 * (3 / 8) ≤ N * (1 - 5 / 4 * t) :=
        mul_le_mul hN_lo hfac (by norm_num) (by linarith only [hN_lo, hn0])
      rw [← hLdef]; linarith only [this, hnL, hL]
    have h1N : (1 / 2 : ℝ) ^ N ≤ u := by
      rw [s059_half_rpow, hu]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hN_lo, hnL, hL])
    rw [← hLdef] at hcL
    clear_value L c t M μ N μ₂ u
    have T1 : (k + c) * t ≤ 8 * L ^ 2 * u := by
      have h1 : (k + c) * t ≤ 2 * L * t :=
        mul_le_mul_of_nonneg_right (by linarith only [hk, hcL]) ht0.le
      have h2 := mul_le_mul_of_nonneg_left htu (by positivity : (0 : ℝ) ≤ 2 * L)
      have h3 := mul_le_mul_of_nonneg_left hnu (by positivity : (0 : ℝ) ≤ 8 * L ^ 2)
      have : 2 * L * t ≤ 8 * L ^ 2 * u := by
        rw [← mul_le_mul_iff_of_pos_right hn0]; linarith only [h2, h3]
      linarith only [h1, this]
    have T2 : 16 / μ ≤ 16 / L :=
      div_le_div_of_nonneg_left (by norm_num) hL0 (by linarith only [hμ_lo, hL0])
    have T5 : 16 / μ₂ ≤ 16 / L :=
      div_le_div_of_nonneg_left (by norm_num) hL0 (by linarith only [hμ₂_lo, hL0])
    have T4 : (c : ℝ) * (1 / 2 : ℝ) ^ N ≤ L ^ 2 * u := by
      have h2 : (c : ℝ) * (1 / 2 : ℝ) ^ N ≤ L * u :=
        mul_le_mul hcL h1N (by positivity) hL0.le
      have h3 : L * u ≤ L ^ 2 * u := by
        have : L ≤ L ^ 2 := by nlinarith only [hL]
        exact mul_le_mul_of_nonneg_right this hu0.le
      linarith only [h2, h3]
    have hLu : 3 * u ≤ 3 * L ^ 2 * u := by
      have : 1 ≤ L ^ 2 := by nlinarith only [hL]
      nlinarith only [this, hu0]
    have hs1 := add_le_add T1 T2
    have hs2 := add_le_add hs1 T3
    have hs3 : (↑k + ↑c) * t + 16 / μ + ↑n * (1 / 2 : ℝ) ^ (3 / 4 * μ) + ↑c * (1 / 2 : ℝ) ^ N ≤
        8 * L ^ 2 * u + 16 / L + u + L ^ 2 * u := add_le_add hs2 T4
    have hs4 := add_le_add hs3 T5
    have hs5 := add_le_add hs4 T6
    have hsum := add_le_add hs5 T7
    refine hsum.trans ?_
    have e : 32 / L = 16 / L + 16 / L := by ring
    rw [e]
    linarith only [hLu]

/-- The size of the class for frame 30203: `2L < n 2^{-c} ≤ 4L`. -/
noncomputable def s059c30203 (n : ℕ) : ℕ := s059cw n (4 * s059L n)

/-- **Frame 30203 at `p = 1/2`, reduced to the second moment of `W''`.** For any `k(n)` with
`1 ≤ k ≤ L`, with `c(n)` the book's size (`2L < n 2^{-c} ≤ 4L`): if `E W'' > 0` and
`E[W''²]/E[W'']² → 1`, then frame 30203 is present. -/
theorem s059_present30203_half (k : ℕ → ℕ)
    (hk : ∀ᶠ n : ℕ in atTop, 1 ≤ k n ∧ (k n : ℝ) ≤ s059L n)
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < ∑ S ∈ (univ : Finset (Fin n)).powersetCard (k n),
      pr (1 / 2) (s055F'' (s059c30203 n) S))
    (hsm : Tendsto (fun n => s059ratio (1 / 2) n (k n) (s059c30203 n)) atTop (𝓝 1)) :
    Modal.Present (1 / 2) frame30203 := by
  have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ k n ∧ 1 ≤ s059c30203 n ∧
      5 / 4 * (1 / 2 : ℝ) ^ s059c30203 n ≤ 1 ∧
      0 < (((n : ℝ) - k n - s059c30203 n) - 5 / 4 * (((n : ℝ) - k n - s059c30203 n) *
        (1 / 2) ^ s059c30203 n)) * (1 / 2) ^ s059c30203 n ∧
      s059eps30203 (1 / 2) n (k n) (s059c30203 n) ≤
        12 * s059L n ^ 2 * (2 : ℝ) ^ (-(s059L n / 4)) + 32 / s059L n := by
    filter_upwards [hk, s059_eventually_L] with n hkn hL
    obtain ⟨hn, hL8, -, hnL⟩ := hL
    exact ⟨hkn.1, s059_eps30203_le hn (by linarith) hnL hkn.2⟩
  refine s059_present_of_W'' (by norm_num) (by norm_num) frame30203
    (fun n x S => s059Good30203 x S) (fun n x S h => s059_mapsOnto_30203 h)
    (fun n S a x => s059Fail30203 (1 / 2) S a x) k s059c30203
    (fun n => 12 * s059L n ^ 2 * (2 : ℝ) ^ (-(s059L n / 4)) + 32 / s059L n)
    (fun n S a had => s059_dep_Fail30203 S a had) ?_ ?_
    (s059_tendsto_g.comp s059_tendsto_L) hpos hsm
  · filter_upwards [hev] with n h x S hSk hF hnf
    refine s059_good_of_not_fail30203 ?_ hF.1 ?_ hnf
    · rw [← Finset.card_pos]; omega
    · rw [← Finset.card_pos, hF.2]; omega
  · filter_upwards [hev] with n h S a hSk had hac
    obtain ⟨-, -, hq', hμ, hε⟩ := h
    have := s059_pr_fail30203 (p := 1 / 2) (by norm_num) (by norm_num) S a had
      (by rw [hq, hac]; exact hq') (by rw [hq, hSk, hac]; exact hμ)
    rw [hSk, hac, hq] at this
    exact this.trans hε

end Modal.Random
