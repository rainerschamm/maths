import Maths.Random.S059F30203

/-!
# S59, frame 30653

Frame 30653 (absent arrows `y₁ ↛ y₂`, `y₂ ↛ y₃`, `y₃ ↛ y₄`, `y₄ ↛ y₄`), the chain
`S ← C ← P₂ ← P₁`: `S = P₄`, `C = P₃ = Z(S) \ S`, `P₂ = Z(C)`, `P₁ = Z(P₂)`.
-/

namespace Modal.Random

open Finset Filter Topology Real

variable {n : ℕ}

abbrev frame30653 : Option (Fin 4) → Option (Fin 4) → Prop := s017codeFrame 4 30653

lemma frame30653_iff (a b : Option (Fin 4)) :
    frame30653 a b ↔ ¬ ((a = some 0 ∧ b = some 1) ∨ (a = some 1 ∧ b = some 2) ∨
      (a = some 2 ∧ b = some 3) ∨ (a = some 3 ∧ b = some 3)) := by
  revert a b; decide

/-- Frame 30653: `P₁ = Z(P₂) \ (S ∪ C ∪ P₂)` with `P₂ = Z(C) \ (S ∪ C)`. -/
def s059P1c (x : Fin n × Fin n → Bool) (S : Finset (Fin n)) : Finset (Fin n) :=
  s055Z x (s059P1 x S) \ (S ∪ s055cls x S ∪ s059P1 x S)

def s059Xc (x : Fin n × Fin n → Bool) (S : Finset (Fin n)) : Fin 4 → Finset (Fin n) :=
  ![s059P1c x S, s059P1 x S, s055cls x S, S]

/-- The conditions of Lemma 38 for frame 30653. -/
def s059Good30653 (x : Fin n × Fin n → Bool) (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ s055Ind S x ∧ (s055cls x S).Nonempty ∧
    (∀ u ∈ S ∪ s055cls x S, s055Sees x u (s055cls x S)) ∧ (s059P1 x S).Nonempty ∧
    (∀ u ∈ S ∪ s055cls x S ∪ s059P1 x S, s055Sees x u (s059P1 x S)) ∧
    (s059P1c x S).Nonempty ∧ (∀ u, s055Sees x u (s059P1c x S)) ∧
    ∀ u, s055Sees x u (S ∪ s055cls x S ∪ s059P1 x S ∪ s059P1c x S)ᶜ

/-- **Lemma 38 for frame 30653.** -/
theorem s059_mapsOnto_30653 {x : Fin n × Fin n → Bool} {S : Finset (Fin n)}
    (h : s059Good30653 x S) : MapsOnto (fun u v : Fin n => x (u, v) = true) frame30653 := by
  classical
  obtain ⟨hS, hind, hC, hSC, hP2, hP2all, hP1, hP1all, hAall⟩ := h
  have d1 := s059_disj_cls x S
  have d2 := s059_disj_P1 x S
  have d3 : Disjoint (S ∪ s055cls x S ∪ s059P1 x S) (s059P1c x S) :=
    Finset.disjoint_right.2 fun _ hu => (Finset.mem_sdiff.1 hu).2
  simp only [Finset.disjoint_union_left] at d2 d3
  obtain ⟨d2a, d2b⟩ := d2
  obtain ⟨⟨d3a, d3b⟩, d3c⟩ := d3
  have hX : ∀ i j, i ≠ j → Disjoint (s059Xc x S i) (s059Xc x S j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [s059Xc] at hij ⊢ <;>
      first | assumption | exact Disjoint.symm ‹_›
  have e : ∀ v i, s059toF (s059Xc x S) v = some i ↔ v ∈ s059Xc x S i := s059toF_eq_some hX
  have e0 : ∀ v, s059toF (s059Xc x S) v = some 0 ↔ v ∈ s059P1c x S := fun v => e v 0
  have e1 : ∀ v, s059toF (s059Xc x S) v = some 1 ↔ v ∈ s059P1 x S := fun v => e v 1
  have e2 : ∀ v, s059toF (s059Xc x S) v = some 2 ↔ v ∈ s055cls x S := fun v => e v 2
  have e3 : ∀ v, s059toF (s059Xc x S) v = some 3 ↔ v ∈ S := fun v => e v 3
  have eA : ∀ v, v ∈ (S ∪ s055cls x S ∪ s059P1 x S ∪ s059P1c x S)ᶜ →
      s059toF (s059Xc x S) v = none := fun v hv => by
    refine s059toF_none fun i => ?_
    simp only [Finset.mem_compl, Finset.mem_union, not_or] at hv
    fin_cases i <;> simp [s059Xc, hv]
  have see : ∀ u (T : Finset (Fin n)) t, s055Sees x u T →
      (∀ v ∈ T, s059toF (s059Xc x S) v = t) →
      ∃ v, s059toF (s059Xc x S) v = t ∧ x (u, v) = true := fun u T t ⟨v, hv, hx⟩ hT =>
    ⟨v, hT v hv, hx⟩
  refine s059_mapsOnto_toF _ x (s059Xc x S) hX (fun i => ?_) ?_ ?_ ?_
  · fin_cases i
    · exact hP1
    · exact hP2
    · exact hC
    · exact hS
  · obtain ⟨u⟩ : Nonempty (Fin n) := ⟨hS.choose⟩
    obtain ⟨v, hv, -⟩ := hAall u
    exact ⟨v, (s059toF_eq_none hX v).1 (eA v hv)⟩
  · intro u v h
    rw [frame30653_iff, not_not] at h
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [e0] at hu; rw [e1] at hv
      exact s055_mem_Z.1 (Finset.mem_sdiff.1 hu).1 v hv
    · rw [e1] at hu; rw [e2] at hv
      exact s055_mem_Z.1 (Finset.mem_sdiff.1 hu).1 v hv
    · rw [e2] at hu; rw [e3] at hv
      exact s055_mem_Z.1 (s055_mem_cls.1 hu).1 v hv
    · rw [e3] at hu hv; exact hind u hu v hv
  · intro u t ht
    rcases t with _ | i
    · exact see u _ _ (hAall u) eA
    · fin_cases i
      · exact see u _ _ (hP1all u) fun v hv => (e0 v).2 hv
      · have hu : u ∉ s059P1c x S := fun hu => by
          rw [(e0 u).2 hu] at ht; exact absurd ht (by decide)
        refine see u _ _ ?_ fun v hv => (e1 v).2 hv
        by_cases h' : u ∈ S ∪ s055cls x S ∪ s059P1 x S
        · exact hP2all u h'
        · exact s055_not_mem_Z.1 fun hZ => hu (Finset.mem_sdiff.2 ⟨hZ, h'⟩)
      · have hu : u ∉ s059P1 x S := fun hu => by
          rw [(e1 u).2 hu] at ht; exact absurd ht (by decide)
        refine see u _ _ ?_ fun v hv => (e2 v).2 hv
        by_cases hSC' : u ∈ S ∪ s055cls x S
        · exact hSC u hSC'
        · exact s055_not_mem_Z.1 fun hZ => hu (Finset.mem_sdiff.2 ⟨hZ, hSC'⟩)
      · have hu1 : u ∉ S := fun hu => by
          rw [(e3 u).2 hu] at ht; exact absurd ht (by decide)
        have hu2 : u ∉ s055cls x S := fun hu => by
          rw [(e2 u).2 hu] at ht; exact absurd ht (by decide)
        refine see u _ _ ?_ fun v hv => (e3 v).2 hv
        exact s055_not_mem_Z.1 fun hZ => hu2 (s055_mem_cls.2 ⟨hZ, hu1⟩)

section Fail30653

variable {p : ℝ}

/-- The points of `R` that send no arrow into `T`. -/
def s059NoInto (x : Fin n × Fin n → Bool) (T R : Finset (Fin n)) : Finset (Fin n) :=
  R.filter fun u => ∀ v ∈ T, x (u, v) = false

lemma s059_dep_noInto (T R : Finset (Fin n)) {x y : Fin n × Fin n → Bool}
    (h : ∀ i ∈ {i : Fin n × Fin n | i.2 ∈ T}, x i = y i) :
    s059NoInto x T R = s059NoInto y T R :=
  Finset.filter_congr fun u _ => forall₂_congr fun v hv => by rw [h (u, v) hv]

/-- Stage 3 failure (given `b = P₂` and `d = P₁`). -/
def s059Fd30653 (S a b d : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∃ u ∈ (univ : Finset (Fin n)), ¬ s055Sees x u d) ∨
    (∃ u ∈ (univ : Finset (Fin n)), ¬ s055Sees x u ((S ∪ a ∪ b)ᶜ \ d))

/-- Stage 2 failure (given `b = P₂`). -/
def s059Fb30653 (p : ℝ) (S a b : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∃ u ∈ S ∪ a ∪ b, ¬ s055Sees x u b) ∨
    (1 / 2 * ((S ∪ a ∪ b)ᶜ.card * (1 - p) ^ b.card) ≤
      |((s059NoInto x b (S ∪ a ∪ b)ᶜ).card : ℝ) - (S ∪ a ∪ b)ᶜ.card * (1 - p) ^ b.card|) ∨
    s059Fd30653 S a b (s059NoInto x b (S ∪ a ∪ b)ᶜ) x

/-- The failure event for frame 30653, given `S` and its class `a`. -/
def s059Fail30653 (p : ℝ) (S a : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∃ u ∈ S ∪ a, ¬ s055Sees x u a) ∨
    1 / 2 * s055mu p S a ≤ |((s055Qa S a x).card : ℝ) - s055mu p S a| ∨
    s059Fb30653 p S a (s055Qa S a x) x

lemma s059_dep_Fd30653 (S a b d : Finset (Fin n)) (hd : d ⊆ (S ∪ a ∪ b)ᶜ) :
    DependsOn (s059Fd30653 S a b d) {i | i.2 ∈ (S ∪ a ∪ b)ᶜ} := by
  refine s059_dep_or ((s059_dep_exNoSee _ _).mono ?_) ((s059_dep_exNoSee _ _).mono ?_)
  · rintro i ⟨-, h2⟩; exact hd h2
  · rintro i ⟨-, h2⟩; exact (Finset.mem_sdiff.1 h2).1

lemma s059_dep_Fb30653 (S a b : Finset (Fin n)) (hb : b ⊆ (S ∪ a)ᶜ) :
    DependsOn (s059Fb30653 p S a b) {i : Fin n × Fin n | i.2 ∉ S ∪ a} := by
  have hR : ∀ v ∈ (S ∪ a ∪ b)ᶜ, v ∉ S ∪ a := fun v hv h =>
    Finset.mem_compl.1 hv (Finset.mem_union_left _ h)
  have hb' : ∀ v ∈ b, v ∉ S ∪ a := fun v hv => Finset.mem_compl.1 (hb hv)
  refine s059_dep_or ((s059_dep_exNoSee _ _).mono ?_) (s059_dep_or ?_ ?_)
  · rintro i ⟨-, h2⟩; exact hb' _ h2
  · intro x y h
    beta_reduce
    rw [s059_dep_noInto b _ fun i hi => h i (hb' _ hi)]
  · intro x y h
    beta_reduce
    rw [s059_dep_noInto b _ fun i hi => h i (hb' _ hi)]
    exact s059_dep_Fd30653 S a b _ (Finset.filter_subset _ _) x y fun i hi => h i (hR _ hi)

lemma s059_dep_Fail30653 (S a : Finset (Fin n)) (had : Disjoint a S) :
    DependsOn (s059Fail30653 p S a) {i : Fin n × Fin n | i.2 ∈ S}ᶜ := by
  intro x y h
  have ha : ∀ i ∈ {i : Fin n × Fin n | i.2 ∈ a}, x i = y i := fun i hi =>
    h i fun hiS => Finset.disjoint_left.1 had hi hiS
  have hQ : s055Qa S a x = s055Qa S a y := s055_dep_Qa S a ha
  unfold s059Fail30653
  rw [hQ]
  refine or_congr ?_ (or_congr Iff.rfl ?_)
  · exact (s059_dep_exNoSee _ _) x y fun i hi => ha i hi.2
  · exact s059_dep_Fb30653 S a _ (Finset.filter_subset _ _) x y fun i hi => h i fun hiS =>
      hi (Finset.mem_union_left _ hiS)

/-- Outside the failure event, `S` (independent, with class `a`) is good for frame 30653. -/
lemma s059_good_of_not_fail30653 {x : Fin n × Fin n → Bool} {S : Finset (Fin n)}
    (hS : S.Nonempty) (hind : s055Ind S x) (hc : (s055cls x S).Nonempty)
    (hF : ¬ s059Fail30653 p S (s055cls x S) x) : s059Good30653 x S := by
  classical
  set a := s055cls x S with ha
  simp only [s059Fail30653, s059Fb30653, s059Fd30653, not_or, not_exists, not_and,
    not_not] at hF
  obtain ⟨h1, -, h3, -, h5, h6⟩ := hF
  have hP2 : s059P1 x S = s055Qa S a x := by
    ext u; simp [s059P1, s055Qa, s055_mem_Z, ha, and_comm]
  have hP1 : s059P1c x S = s059NoInto x (s055Qa S a x) (S ∪ a ∪ s055Qa S a x)ᶜ := by
    rw [s059P1c, hP2]; ext u; simp [s059NoInto, s055_mem_Z, ← ha, and_comm]
  obtain ⟨s, hs⟩ := hS
  have hA : (S ∪ a ∪ s059P1 x S ∪ s059P1c x S)ᶜ =
      (S ∪ a ∪ s055Qa S a x)ᶜ \ s059NoInto x (s055Qa S a x) (S ∪ a ∪ s055Qa S a x)ᶜ := by
    rw [hP2, hP1]; ext v; simp [s059NoInto]; tauto
  refine ⟨⟨s, hs⟩, hind, hc, h1, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨v, hv, -⟩ := h3 s (by simp [hs]); rw [hP2]; exact ⟨v, hv⟩
  · intro u hu; rw [hP2]; rw [hP2] at hu; exact h3 u hu
  · obtain ⟨v, hv, -⟩ := h5 s (Finset.mem_univ _); rw [hP1]; exact ⟨v, hv⟩
  · intro u; rw [hP1]; exact h5 u (Finset.mem_univ _)
  · intro u; rw [hA]; exact h6 u (Finset.mem_univ _)

/-- The explicit bound for frame 30653 (`M = n - k - c`, `μ = M q^c`, `N = M - 3μ/2`,
`μ₂ = N q^{3μ/2}`). -/
noncomputable def s059eps30653 (q : ℝ) (n k c : ℕ) : ℝ :=
  let M : ℝ := n - k - c
  let μ := M * q ^ c
  let N := M - 3 / 2 * μ
  let μ₂ := N * q ^ (3 / 2 * μ)
  (k + c) * q ^ c + 4 / μ + (k + c + 3 / 2 * μ) * q ^ (μ / 2) + 4 / μ₂ +
    n * q ^ (μ₂ / 2) + n * q ^ (N * (1 - 3 / 2 * q ^ (μ / 2)))

set_option maxHeartbeats 1000000 in
theorem s059_pr_fail30653 (hp : 0 ≤ p) (hp1 : p < 1) (S a : Finset (Fin n))
    (had : Disjoint a S) (hqc' : 3 / 2 * (1 - p) ^ a.card ≤ 1)
    (hqμ : 3 / 2 * (1 - p) ^ ((((n : ℝ) - S.card - a.card) * (1 - p) ^ a.card) / 2) ≤ 1)
    (hμ₂ : 0 < (((n : ℝ) - S.card - a.card) - 3 / 2 * (((n : ℝ) - S.card - a.card) *
      (1 - p) ^ a.card)) * (1 - p) ^ (3 / 2 * (((n : ℝ) - S.card - a.card) *
      (1 - p) ^ a.card))) :
    pr p (s059Fail30653 p S a) ≤ s059eps30653 (1 - p) n S.card a.card := by
  classical
  have hp1' : p ≤ 1 := hp1.le
  set q := 1 - p with hqdef
  have hq0 : 0 < q := by linarith
  set k := S.card
  set c := a.card
  set M : ℝ := (n : ℝ) - k - c with hM
  set μ := M * q ^ c with hμdef
  set N := M - 3 / 2 * μ with hN
  set μ₂ := N * q ^ (3 / 2 * μ) with hμ₂def
  have hqc : 0 < q ^ c := pow_pos hq0 c
  have hq3 : 0 < q ^ (3 / 2 * μ) := Real.rpow_pos_of_pos hq0 _
  have hN0 : 0 < N := by
    by_contra h; push Not at h; nlinarith
  have hM0 : 0 < M := by
    by_contra h; push Not at h
    have : N = M * (1 - 3 / 2 * q ^ c) := by rw [hN, hμdef]; ring
    nlinarith
  have hμ0 : 0 < μ := mul_pos hM0 hqc
  have hRc : ((S ∪ a)ᶜ.card : ℝ) = M := s059_card_compl_union had
  have hmu : s055mu p S a = μ := by rw [s055mu, hRc]
  let G : Finset (Fin n) → Prop := fun b => b ⊆ (S ∪ a)ᶜ ∧ 1 / 2 * μ < b.card ∧
    (b.card : ℝ) < 3 / 2 * μ
  have hincl : ∀ x, s059Fail30653 p S a x →
      (∃ u ∈ S ∪ a, ¬ s055Sees x u a) ∨
      (1 / 2 * s055mu p S a ≤ |((s055Qa S a x).card : ℝ) - s055mu p S a| ∨
      (G (s055Qa S a x) ∧ s059Fb30653 p S a (s055Qa S a x) x)) := by
    intro x hx
    rcases hx with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · by_cases h2 : 1 / 2 * s055mu p S a ≤ |((s055Qa S a x).card : ℝ) - s055mu p S a|
      · exact Or.inr (Or.inl h2)
      · rw [hmu] at h2
        have := s059_dev_le h2
        refine Or.inr (Or.inr ⟨⟨Finset.filter_subset _ _, ?_, ?_⟩, h⟩) <;> linarith [this.1, this.2]
  have hor1 := pr_or_le (p := p) hp hp1' (fun x => ∃ u ∈ S ∪ a, ¬ s055Sees x u a)
    (fun x => 1 / 2 * s055mu p S a ≤ |((s055Qa S a x).card : ℝ) - s055mu p S a| ∨
      (G (s055Qa S a x) ∧ s059Fb30653 p S a (s055Qa S a x) x))
  have hor2 := pr_or_le (p := p) hp hp1'
    (fun x => 1 / 2 * s055mu p S a ≤ |((s055Qa S a x).card : ℝ) - s055mu p S a|)
    (fun x => G (s055Qa S a x) ∧ s059Fb30653 p S a (s055Qa S a x) x)
  have hmono := pr_mono hp hp1' hincl
  have hE1 : pr p (fun x => ∃ u ∈ S ∪ a, ¬ s055Sees x u a) ≤ (k + c) * q ^ c := by
    refine (s055_pr_exists_noSee hp hp1' (S ∪ a) a).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hqc.le
    exact_mod_cast Finset.card_union_le S a
  have hE2 : pr p (fun x => 1 / 2 * s055mu p S a ≤
      |((s055Qa S a x).card : ℝ) - s055mu p S a|) ≤ 4 / μ := by
    have := s059_dev_rows (p := p) hp hp1' (S ∪ a)ᶜ a (δ := 1 / 2) (by norm_num)
      (by rw [hRc]; exact hμ0)
    rw [hRc] at this
    rw [hmu]
    refine this.trans (le_of_eq ?_)
    rw [hμdef]; field_simp; norm_num; ring
  set εb : ℝ := (k + c + 3 / 2 * μ) * q ^ (μ / 2) + 4 / μ₂ + n * q ^ (μ₂ / 2) +
    n * q ^ (N * (1 - 3 / 2 * q ^ (μ / 2))) with hεb
  have hεb0 : 0 ≤ εb := by
    have : 0 < μ₂ := hμ₂
    have : 0 ≤ q ^ (μ / 2) := Real.rpow_nonneg hq0.le _
    positivity
  have hstage : pr p (fun x => G (s055Qa S a x) ∧ s059Fb30653 p S a (s055Qa S a x) x) ≤
      εb := by
    refine s059_stage hp hp1' (K := {i : Fin n × Fin n | i.2 ∈ a}) (s055Qa S a)
      (fun x y h => s055_dep_Qa S a h) G (s059Fb30653 p S a)
      (fun b hb => (s059_dep_Fb30653 S a b hb.1).mono fun i hi hia =>
        hi (Finset.mem_union_right _ hia)) hεb0 ?_
    rintro b ⟨hbsub, hb1, hb2⟩
    set R := (S ∪ a ∪ b)ᶜ with hRdef
    have hRcard : (R.card : ℝ) = M - b.card := by
      rw [hRdef, s059_card_compl_union3 had hbsub]
    have hRN : N < R.card := by rw [hRcard]; linarith
    have hqb : q ^ b.card = q ^ ((b.card : ℕ) : ℝ) := (Real.rpow_natCast q b.card).symm
    have hqb1 : q ^ (3 / 2 * μ) ≤ q ^ b.card := by
      rw [hqb]; exact s059_qpow_anti hp hp1 hb2.le
    have hqb2 : q ^ b.card ≤ q ^ (μ / 2) := by
      rw [hqb]; exact s059_qpow_anti hp hp1 (by linarith)
    set μb := (R.card : ℝ) * q ^ b.card with hμbdef
    have hμb : μ₂ ≤ μb := mul_le_mul hRN.le hqb1 hq3.le (by linarith)
    have hμb0 : 0 < μb := lt_of_lt_of_le hμ₂ hμb
    let G' : Finset (Fin n) → Prop := fun d => d ⊆ R ∧ 1 / 2 * μb < d.card ∧
      (d.card : ℝ) < 3 / 2 * μb
    have hincl2 : ∀ x, s059Fb30653 p S a b x →
        (∃ u ∈ S ∪ a ∪ b, ¬ s055Sees x u b) ∨
        (1 / 2 * μb ≤ |((s059NoInto x b R).card : ℝ) - μb| ∨
          (G' (s059NoInto x b R) ∧ s059Fd30653 S a b (s059NoInto x b R) x)) := by
      intro x hx
      rcases hx with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · by_cases h2 : 1 / 2 * μb ≤ |((s059NoInto x b R).card : ℝ) - μb|
        · exact Or.inr (Or.inl h2)
        · have := s059_dev_le h2
          refine Or.inr (Or.inr ⟨⟨Finset.filter_subset _ _, ?_, ?_⟩, h⟩) <;>
            linarith [this.1, this.2]
    have hm2 := pr_mono hp hp1' hincl2
    have ho1 := pr_or_le (p := p) hp hp1' (fun x => ∃ u ∈ S ∪ a ∪ b, ¬ s055Sees x u b)
      (fun x => 1 / 2 * μb ≤ |((s059NoInto x b R).card : ℝ) - μb| ∨
          (G' (s059NoInto x b R) ∧ s059Fd30653 S a b (s059NoInto x b R) x))
    have ho3 := pr_or_le (p := p) hp hp1'
      (fun x => 1 / 2 * μb ≤ |((s059NoInto x b R).card : ℝ) - μb|)
      (fun x => G' (s059NoInto x b R) ∧ s059Fd30653 S a b (s059NoInto x b R) x)
    have hE3 : pr p (fun x => ∃ u ∈ S ∪ a ∪ b, ¬ s055Sees x u b) ≤
        (k + c + 3 / 2 * μ) * q ^ (μ / 2) := by
      refine (s055_pr_exists_noSee hp hp1' (S ∪ a ∪ b) b).trans ?_
      have h1 : ((S ∪ a ∪ b).card : ℝ) ≤ k + c + 3 / 2 * μ := by
        have : (S ∪ a ∪ b).card ≤ k + c + b.card :=
          (Finset.card_union_le _ _).trans (by linarith [Finset.card_union_le S a])
        have : ((S ∪ a ∪ b).card : ℝ) ≤ k + c + b.card := by exact_mod_cast this
        linarith
      exact mul_le_mul h1 hqb2 (pow_nonneg hq0.le _) (by positivity)
    have hE4 : pr p (fun x => 1 / 2 * μb ≤ |((s059NoInto x b R).card : ℝ) - μb|) ≤
        4 / μ₂ := by
      have := s059_dev_rows (p := p) hp hp1' R b (δ := 1 / 2) (by norm_num) hμb0
      refine this.trans ?_
      rw [show 1 / ((1 / 2 : ℝ) ^ 2 * μb) = 4 / μb by field_simp; norm_num]
      exact div_le_div_of_nonneg_left (by norm_num) hμ₂ hμb
    set εr : ℝ := n * q ^ (μ₂ / 2) + n * q ^ (N * (1 - 3 / 2 * q ^ (μ / 2))) with hεr
    have hεr0 : 0 ≤ εr := by positivity
    have hst : pr p (fun x => G' (s059NoInto x b R) ∧
        s059Fd30653 S a b (s059NoInto x b R) x) ≤ εr := by
      refine s059_stage hp hp1' (K := {i : Fin n × Fin n | i.2 ∈ b})
        (fun x => s059NoInto x b R) (fun x y h => s059_dep_noInto b R h) G'
        (s059Fd30653 S a b) (fun d hd => (s059_dep_Fd30653 S a b d hd.1).mono
          fun i hi hi' => Finset.mem_compl.1 hi (Finset.mem_union_right _ hi')) hεr0 ?_
      rintro d ⟨hdsub, hd1, hd2⟩
      have h5 := s059_pr_exists_noSee hp hp1 univ d (t := μ₂ / 2) (by linarith)
      have hRd : ((R \ d).card : ℝ) = R.card - d.card := by
        rw [Finset.card_sdiff_of_subset hdsub, Nat.cast_sub (Finset.card_le_card hdsub)]
      have h6 := s059_pr_exists_noSee hp hp1 univ (R \ d)
        (t := N * (1 - 3 / 2 * q ^ (μ / 2))) (by
        rw [hRd]
        have h1 : N * (1 - 3 / 2 * q ^ (μ / 2)) ≤ R.card * (1 - 3 / 2 * q ^ (μ / 2)) :=
          mul_le_mul_of_nonneg_right hRN.le (by linarith)
        have h2 : (d.card : ℝ) < 3 / 2 * (R.card * q ^ b.card) := hd2
        have h3 : (R.card : ℝ) * q ^ b.card ≤ R.card * q ^ (μ / 2) :=
          mul_le_mul_of_nonneg_left hqb2 (Nat.cast_nonneg _)
        linarith only [h1, h2, h3])
      rw [Finset.card_univ, Fintype.card_fin] at h5 h6
      have heq : pr p (s059Fd30653 S a b d) = pr p (fun x =>
          (∃ u ∈ (univ : Finset (Fin n)), ¬ s055Sees x u d) ∨
          (∃ u ∈ (univ : Finset (Fin n)), ¬ s055Sees x u (R \ d))) := rfl
      rw [heq]
      exact (pr_or_le hp hp1' _ _).trans (add_le_add h5 h6)
    rw [hεb]
    rw [hεr] at hst
    linarith only [hm2, ho1, ho3, hE3, hE4, hst]
  have hfin : s059eps30653 (1 - p) n k c = (k + c) * q ^ c + 4 / μ + εb := by
    simp only [s059eps30653, hεb]; ring
  rw [hfin]
  linarith only [hmono, hor1, hor2, hE1, hE2, hstage]

end Fail30653

end Modal.Random

namespace Modal.Random

open Finset Filter Topology Real

set_option maxHeartbeats 1000000 in
/-- The analysis for frame 30653 at `p = 1/2`: `c` with `√L/2 < n 2^{-c} ≤ √L`. -/
lemma s059_eps30653_le {n k : ℕ} (hn : 1 ≤ n) (hL : 144 ≤ s059L n)
    (hnL3 : 64 * s059L n ^ 3 ≤ n) (hL8 : 64 * s059L n ^ 3 ≤ (2 : ℝ) ^ (1 / 8 * s059L n))
    (hk : (k : ℝ) ≤ s059L n) :
    1 ≤ s059cw n (√(s059L n)) ∧
    3 / 2 * (1 / 2 : ℝ) ^ s059cw n (√(s059L n)) ≤ 1 ∧
    3 / 2 * (1 / 2 : ℝ) ^ ((((n : ℝ) - k - s059cw n (√(s059L n))) *
      (1 / 2) ^ s059cw n (√(s059L n))) / 2) ≤ 1 ∧
    0 < (((n : ℝ) - k - s059cw n (√(s059L n))) - 3 / 2 * (((n : ℝ) - k -
      s059cw n (√(s059L n))) * (1 / 2) ^ s059cw n (√(s059L n)))) *
      (1 / 2 : ℝ) ^ (3 / 2 * (((n : ℝ) - k - s059cw n (√(s059L n))) *
        (1 / 2) ^ s059cw n (√(s059L n)))) ∧
    s059eps30653 (1 / 2) n k (s059cw n (√(s059L n))) ≤
      4 * s059L n ^ 2 * (2 : ℝ) ^ (-(1 / 8 * s059L n)) + 16 / √(s059L n) +
        4 * √(s059L n) ^ 2 * (2 : ℝ) ^ (-(1 / 6 * √(s059L n))) := by
  set L := s059L n with hLdef
  set sL := √L with hsLdef
  set c := s059cw n sL with hcdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL0 : 0 < L := by linarith
  have hsq : sL ^ 2 = L := Real.sq_sqrt hL0.le
  have hs12 : 12 ≤ sL := by
    rw [hsLdef, Real.le_sqrt (by norm_num) hL0.le]; linarith
  have hsL : 12 * sL ≤ L := by nlinarith
  have hLsq : 144 * L ≤ L ^ 2 := by nlinarith
  have hLL3 : 144 * L ^ 2 ≤ L ^ 3 := by nlinarith
  have hL128 : 128 * L ≤ n := by nlinarith
  have hL2 : sL < n := by linarith
  have h4L : Real.logb 2 sL < L := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity), hLdef, s059_two_pow_L hn]
    exact hL2
  obtain ⟨hw1, hw2⟩ := s059_window hn (by positivity : 0 < sL) h4L
  obtain ⟨hc1, hcL⟩ := s059_cw_bounds (by linarith : (2 : ℝ) ≤ sL) h4L
  rw [← hcdef] at hw1 hw2 hc1 hcL
  set t := (1 / 2 : ℝ) ^ c with htdef
  have ht0 : 0 < t := by positivity
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have htl : sL / 2 < n * t := by
    have := mul_lt_mul_of_pos_left hw1 hn0
    rw [show (n : ℝ) * (sL / (2 * n)) = sL / 2 by field_simp] at this; exact this
  have htu : n * t ≤ sL := by
    have := mul_le_mul_of_nonneg_left hw2 hn0.le
    rwa [show (n : ℝ) * (sL / n) = sL by field_simp] at this
  set M : ℝ := (n : ℝ) - k - c with hM
  set μ := M * t with hμ
  set N := M - 3 / 2 * μ with hN
  have h2Lt : 2 * L * t ≤ sL / 6 := by
    rw [← mul_le_mul_iff_of_pos_right hn0]
    have := mul_le_mul_of_nonneg_left htu (by positivity : (0 : ℝ) ≤ 2 * L)
    nlinarith
  have hμ_lo : sL / 3 ≤ μ := by
    have e : μ = n * t - (k + c) * t := by rw [hμ, hM]; ring
    rw [e]
    have : (k + c) * t ≤ 2 * L * t := mul_le_mul_of_nonneg_right (by linarith) ht0.le
    linarith
  have hμ_up : μ ≤ sL := by
    have : μ ≤ n * t := by rw [hμ, hM]; nlinarith
    linarith
  have hN_lo : (n : ℝ) / 2 ≤ N := by rw [hN, hM]; nlinarith
  have hhalf : (1 / 2 : ℝ) ^ (μ / 2) ≤ 1 / 2 := by
    rw [s059_half_rpow]
    calc (2 : ℝ) ^ (-(μ / 2)) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by norm_num
  have hq3 : (2 : ℝ) ^ (-(1 / 8 * L)) ≤ (1 / 2 : ℝ) ^ (3 / 2 * μ) := by
    rw [s059_half_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hnu : 1 / 2 * (2 : ℝ) ^ (7 / 8 * L) ≤ N * (2 : ℝ) ^ (-(1 / 8 * L)) := by
    have e : (n : ℝ) * (2 : ℝ) ^ (-(1 / 8 * L)) = (2 : ℝ) ^ (7 / 8 * L) := by
      rw [← s059_two_pow_L hn, ← hLdef, ← Real.rpow_add (by norm_num)]; ring_nf
    have := mul_le_mul_of_nonneg_right hN_lo (by positivity : (0 : ℝ) ≤ 2 ^ (-(1 / 8 * L)))
    linarith
  have h78 : (2 : ℝ) ^ (1 / 8 * L) ≤ (2 : ℝ) ^ (7 / 8 * L) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  set μ₂ := N * (1 / 2 : ℝ) ^ (3 / 2 * μ) with hμ₂
  have hμ₂_lo : 32 * L ^ 3 ≤ μ₂ := by
    have := mul_le_mul_of_nonneg_left hq3 (by linarith : (0 : ℝ) ≤ N)
    linarith only [this, hnu, h78, hL8]
  have hL3 : 9 / 4 * L ≤ μ₂ := by nlinarith only [hμ₂_lo, hLsq, hLL3, hL]
  refine ⟨hc1, ?_, by linarith, by nlinarith, ?_⟩
  · have : t ≤ 1 / 2 := by rw [← mul_le_mul_iff_of_pos_left hn0]; nlinarith
    linarith
  · change (k + c) * t + 4 / μ + (k + c + 3 / 2 * μ) * (1 / 2 : ℝ) ^ (μ / 2) + 4 / μ₂ +
      n * (1 / 2 : ℝ) ^ (μ₂ / 2) + n * (1 / 2 : ℝ) ^ (N * (1 - 3 / 2 * (1 / 2) ^ (μ / 2))) ≤ _
    set u := (2 : ℝ) ^ (-(1 / 8 * L)) with hu
    have hu0 : 0 < u := by positivity
    have hnu1 : 1 ≤ n * u := by
      rw [hu, ← s059_two_pow_L hn, ← hLdef, ← Real.rpow_add (by norm_num)]
      exact Real.one_le_rpow (by norm_num) (by linarith only [hL])
    have T5 : (n : ℝ) * (1 / 2 : ℝ) ^ (μ₂ / 2) ≤ u :=
      s059_n_half_le' hn (by rw [← hLdef]; linarith only [hL3])
    have T6 : (n : ℝ) * (1 / 2 : ℝ) ^ (N * (1 - 3 / 2 * (1 / 2) ^ (μ / 2))) ≤ u := by
      refine s059_n_half_le' hn ?_
      have : (n : ℝ) / 2 * (1 / 4) ≤ N * (1 - 3 / 2 * (1 / 2) ^ (μ / 2)) :=
        mul_le_mul hN_lo (by linarith only [hhalf]) (by norm_num) (by linarith only [hN_lo, hn0])
      rw [← hLdef]; linarith only [this, hL128, hL]
    have h3 : (1 / 2 : ℝ) ^ (μ / 2) ≤ (2 : ℝ) ^ (-(1 / 6 * sL)) := by
      rw [s059_half_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hμ_lo])
    rw [← hLdef] at hcL
    clear_value L sL c t M μ N μ₂ u
    have T1 : (k + c) * t ≤ 2 * L ^ 2 * u := by
      have h1 : (k + c) * t ≤ 2 * L * t :=
        mul_le_mul_of_nonneg_right (by linarith only [hk, hcL]) ht0.le
      have h2 := mul_le_mul_of_nonneg_left htu (by positivity : (0 : ℝ) ≤ 2 * L)
      have h3 := mul_le_mul_of_nonneg_left hnu1 (by positivity : (0 : ℝ) ≤ 2 * L ^ 2)
      have : 2 * L * t ≤ 2 * L ^ 2 * u := by
        rw [← mul_le_mul_iff_of_pos_right hn0]; nlinarith only [h2, h3, hsL, hs12]
      linarith only [h1, this]
    have T2 : 4 / μ ≤ 12 / sL := by
      rw [div_le_div_iff₀ (by linarith only [hμ_lo, hs12]) (by linarith only [hs12])]
      linarith only [hμ_lo]
    have T4 : 4 / μ₂ ≤ 4 / sL :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith only [hs12])
        (by nlinarith only [hL3, hsL, hs12])
    have T3 : (k + c + 3 / 2 * μ) * (1 / 2 : ℝ) ^ (μ / 2) ≤
        4 * sL ^ 2 * (2 : ℝ) ^ (-(1 / 6 * sL)) := by
      have h1 : k + c + 3 / 2 * μ ≤ 4 * sL ^ 2 := by
        nlinarith only [hk, hcL, hμ_up, hsq, hsL, hs12]
      exact mul_le_mul h1 h3 (Real.rpow_nonneg (by norm_num) _) (by positivity)
    have hLu : 2 * L ^ 2 * u + 2 * u ≤ 4 * L ^ 2 * u := by
      have : 1 ≤ L ^ 2 := by nlinarith only [hL]
      nlinarith only [this, hu0]
    have hs1 := add_le_add T1 T2
    have hs2 := add_le_add hs1 T3
    have hs3 := add_le_add hs2 T4
    have hs4 := add_le_add hs3 T5
    have hsum := add_le_add hs4 T6
    refine hsum.trans ?_
    have e : 16 / sL = 12 / sL + 4 / sL := by ring
    rw [e]
    linarith only [hLu]

/-- The size of the class for frame 30653: `√L/2 < n 2^{-c} ≤ √L`. -/
noncomputable def s059c30653 (n : ℕ) : ℕ := s059cw n (√(s059L n))

/-- **Frame 30653 at `p = 1/2`, reduced to the second moment of `W''`.** For any `k(n)` with
`1 ≤ k ≤ L`, with `c(n)` the book's size (`√L/2 < n 2^{-c} ≤ √L`): if `E W'' > 0` and
`E[W''²]/E[W'']² → 1`, then frame 30653 is present. -/
theorem s059_present30653_half (k : ℕ → ℕ)
    (hk : ∀ᶠ n : ℕ in atTop, 1 ≤ k n ∧ (k n : ℝ) ≤ s059L n)
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < ∑ S ∈ (univ : Finset (Fin n)).powersetCard (k n),
      pr (1 / 2) (s055F'' (s059c30653 n) S))
    (hsm : Tendsto (fun n => s059ratio (1 / 2) n (k n) (s059c30653 n)) atTop (𝓝 1)) :
    Modal.Present (1 / 2) frame30653 := by
  have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ k n ∧ 1 ≤ s059c30653 n ∧
      3 / 2 * (1 / 2 : ℝ) ^ s059c30653 n ≤ 1 ∧
      3 / 2 * (1 / 2 : ℝ) ^ ((((n : ℝ) - k n - s059c30653 n) *
        (1 / 2) ^ s059c30653 n) / 2) ≤ 1 ∧
      0 < (((n : ℝ) - k n - s059c30653 n) - 3 / 2 * (((n : ℝ) - k n - s059c30653 n) *
        (1 / 2) ^ s059c30653 n)) * (1 / 2 : ℝ) ^ (3 / 2 * (((n : ℝ) - k n - s059c30653 n) *
        (1 / 2) ^ s059c30653 n)) ∧
      s059eps30653 (1 / 2) n (k n) (s059c30653 n) ≤
        4 * s059L n ^ 2 * (2 : ℝ) ^ (-(1 / 8 * s059L n)) + 16 / √(s059L n) +
          4 * √(s059L n) ^ 2 * (2 : ℝ) ^ (-(1 / 6 * √(s059L n))) := by
    filter_upwards [hk, s059_eventually_L3, s059_tendsto_L.eventually_ge_atTop 144]
      with n h1 h2 h3
    obtain ⟨hn, -, hL3, -, hL8⟩ := h2
    exact ⟨h1.1, s059_eps30653_le hn h3 hL3 hL8 h1.2⟩
  refine s059_present_of_W'' (by norm_num) (by norm_num) frame30653
    (fun n x S => s059Good30653 x S) (fun n x S h => s059_mapsOnto_30653 h)
    (fun n S a x => s059Fail30653 (1 / 2) S a x) k s059c30653
    (fun n => 4 * s059L n ^ 2 * (2 : ℝ) ^ (-(1 / 8 * s059L n)) + 16 / √(s059L n) +
      4 * √(s059L n) ^ 2 * (2 : ℝ) ^ (-(1 / 6 * √(s059L n))))
    (fun n S a had => s059_dep_Fail30653 S a had) ?_ ?_ ?_ hpos hsm
  · filter_upwards [hev] with n h x S hSk hF hnf
    refine s059_good_of_not_fail30653 ?_ hF.1 ?_ hnf
    · rw [← Finset.card_pos]; omega
    · rw [← Finset.card_pos, hF.2]; exact h.2.1
  · filter_upwards [hev] with n h S a hSk had hac
    obtain ⟨-, -, hqc, hqμ, hμ, hε⟩ := h
    have := s059_pr_fail30653 (p := 1 / 2) (by norm_num) (by norm_num) S a had
      (by rw [hq, hac]; exact hqc) (by rw [hq, hSk, hac]; exact hqμ)
      (by rw [hq, hSk, hac]; exact hμ)
    rw [hSk, hac, hq] at this
    exact this.trans hε
  · have hs : Tendsto (fun n => √(s059L n)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp s059_tendsto_L
    have h1 := ((s059_tendsto_pow_two 2 (by norm_num : (0 : ℝ) < 1 / 8)).const_mul 4).comp
      s059_tendsto_L
    have h2 : Tendsto (fun n => 16 / √(s059L n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hs
    have h3 := ((s059_tendsto_pow_two 2 (by norm_num : (0 : ℝ) < 1 / 6)).const_mul 4).comp hs
    have := (h1.add h2).add h3
    rw [mul_zero, zero_add, zero_add] at this
    refine this.congr fun n => ?_
    simp only [Function.comp, mul_assoc]

end Modal.Random
