import Maths.Random.S059F30653

/-!
# S59, frame 30139

Frame 30139 (absent arrows `y₁ ↛ y₃`, `y₂ ↛ y₃`, `y₃ ↛ y₂`, `y₃ ↛ y₄`, `y₄ ↛ y₄`): `S = P₄`,
`T = P₃ = Z(S) \ S`, `Z_T = Z(T) \ (S ∪ T)`, `Q = P₂` the points of `Z_T` that receive no arrow
from `T`, `P₁ = Z_T \ Q`.

**Difference from the book.** The book takes for `Q` the first `2L` points of `Z_T` that
receive no arrow from `T`; here `Q` is all of them (as in the simulation
`chain_frames_sim.py 30139`). The argument is the same: the arrows into `Q` from points outside
`T` are unexamined, and a point of `T` sends an arrow into `P₁` as soon as it has a successor
in `Z_T`.
-/

namespace Modal.Random

open Finset Filter Topology Real

variable {n : ℕ}

abbrev frame30139 : Option (Fin 4) → Option (Fin 4) → Prop := s017codeFrame 4 30139

lemma frame30139_iff (a b : Option (Fin 4)) :
    frame30139 a b ↔ ¬ ((a = some 0 ∧ b = some 2) ∨ (a = some 1 ∧ b = some 2) ∨
      (a = some 2 ∧ b = some 1) ∨ (a = some 2 ∧ b = some 3) ∨ (a = some 3 ∧ b = some 3)) := by
  revert a b; decide

/-- Frame 30139: `Q`, the points of `Z_T` that receive no arrow from `T`. -/
def s059Qe (x : Fin n × Fin n → Bool) (S : Finset (Fin n)) : Finset (Fin n) :=
  s059NoFrom x (s055cls x S) (s059P1 x S)

/-- Frame 30139: `P₁ = Z_T \ Q`. -/
def s059P1e (x : Fin n × Fin n → Bool) (S : Finset (Fin n)) : Finset (Fin n) :=
  s059P1 x S \ s059Qe x S

def s059Xe (x : Fin n × Fin n → Bool) (S : Finset (Fin n)) : Fin 4 → Finset (Fin n) :=
  ![s059P1e x S, s059Qe x S, s055cls x S, S]

/-- The conditions of Lemma 38 for frame 30139. -/
def s059Good30139 (x : Fin n × Fin n → Bool) (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ s055Ind S x ∧ (s055cls x S).Nonempty ∧
    (∀ u ∈ S ∪ s055cls x S, s055Sees x u (s055cls x S)) ∧ (s059Qe x S).Nonempty ∧
    (∀ u ∉ s055cls x S, s055Sees x u (s059Qe x S)) ∧ (s059P1e x S).Nonempty ∧
    (∀ u, s055Sees x u (s059P1e x S)) ∧
    ∀ u, s055Sees x u (S ∪ s055cls x S ∪ s059P1e x S ∪ s059Qe x S)ᶜ

/-- **Lemma 38 for frame 30139.** -/
theorem s059_mapsOnto_30139 {x : Fin n × Fin n → Bool} {S : Finset (Fin n)}
    (h : s059Good30139 x S) : MapsOnto (fun u v : Fin n => x (u, v) = true) frame30139 := by
  classical
  obtain ⟨hS, hind, hC, hSC, hQ, hQall, hP1, hP1all, hAall⟩ := h
  have d1 := s059_disj_cls x S
  have d2 := s059_disj_P1 x S
  have hQsub : s059Qe x S ⊆ s059P1 x S := Finset.filter_subset _ _
  have hPsub : s059P1e x S ⊆ s059P1 x S := Finset.sdiff_subset
  have d3 : Disjoint (s059P1e x S) (s059Qe x S) := Finset.sdiff_disjoint
  simp only [Finset.disjoint_union_left] at d2
  obtain ⟨d2a, d2b⟩ := d2
  have d4 := d2a.mono_right hQsub
  have d5 := d2b.mono_right hQsub
  have d6 := d2a.mono_right hPsub
  have d7 := d2b.mono_right hPsub
  have hX : ∀ i j, i ≠ j → Disjoint (s059Xe x S i) (s059Xe x S j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [s059Xe] at hij ⊢ <;>
      first | assumption | exact Disjoint.symm ‹_›
  have e : ∀ v i, s059toF (s059Xe x S) v = some i ↔ v ∈ s059Xe x S i := s059toF_eq_some hX
  have e0 : ∀ v, s059toF (s059Xe x S) v = some 0 ↔ v ∈ s059P1e x S := fun v => e v 0
  have e1 : ∀ v, s059toF (s059Xe x S) v = some 1 ↔ v ∈ s059Qe x S := fun v => e v 1
  have e2 : ∀ v, s059toF (s059Xe x S) v = some 2 ↔ v ∈ s055cls x S := fun v => e v 2
  have e3 : ∀ v, s059toF (s059Xe x S) v = some 3 ↔ v ∈ S := fun v => e v 3
  have eA : ∀ v, v ∈ (S ∪ s055cls x S ∪ s059P1e x S ∪ s059Qe x S)ᶜ →
      s059toF (s059Xe x S) v = none := fun v hv => by
    refine s059toF_none fun i => ?_
    simp only [Finset.mem_compl, Finset.mem_union, not_or] at hv
    fin_cases i <;> simp [s059Xe, hv]
  have see : ∀ u (T : Finset (Fin n)) t, s055Sees x u T →
      (∀ v ∈ T, s059toF (s059Xe x S) v = t) →
      ∃ v, s059toF (s059Xe x S) v = t ∧ x (u, v) = true := fun u T t ⟨v, hv, hx⟩ hT =>
    ⟨v, hT v hv, hx⟩
  refine s059_mapsOnto_toF _ x (s059Xe x S) hX (fun i => ?_) ?_ ?_ ?_
  · fin_cases i
    · exact hP1
    · exact hQ
    · exact hC
    · exact hS
  · obtain ⟨u⟩ : Nonempty (Fin n) := ⟨hS.choose⟩
    obtain ⟨v, hv, -⟩ := hAall u
    exact ⟨v, (s059toF_eq_none hX v).1 (eA v hv)⟩
  · intro u v h
    rw [frame30139_iff, not_not] at h
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [e0] at hu; rw [e2] at hv
      exact s055_mem_Z.1 (Finset.mem_sdiff.1 (hPsub hu)).1 v hv
    · rw [e1] at hu; rw [e2] at hv
      exact s055_mem_Z.1 (Finset.mem_sdiff.1 (hQsub hu)).1 v hv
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
        exact see u _ _ (hQall u hu) fun v hv => (e1 v).2 hv
      · have hu0 : u ∉ s059P1e x S := fun hu => by
          rw [(e0 u).2 hu] at ht; exact absurd ht (by decide)
        have hu1 : u ∉ s059Qe x S := fun hu => by
          rw [(e1 u).2 hu] at ht; exact absurd ht (by decide)
        have hu : u ∉ s059P1 x S := fun hu =>
          hu0 (Finset.mem_sdiff.2 ⟨hu, hu1⟩)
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

section Fail30139

variable {p : ℝ}

/-- Stage 3 failure (given `b = Z_T` and `r = Q`). -/
def s059Fr30139 (a b r : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∃ u ∈ aᶜ, ¬ s055Sees x u r) ∨ (∃ u ∈ aᶜ, ¬ s055Sees x u (b \ r))

/-- Stage 2 failure (given `b = Z_T`). -/
def s059Fb30139 (p : ℝ) (S a b : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∃ u ∈ (univ : Finset (Fin n)), ¬ s055Sees x u (S ∪ a ∪ b)ᶜ) ∨
    (∃ u ∈ a, ¬ s055Sees x u b) ∨
    (1 / 2 * (b.card * (1 - p) ^ a.card) ≤
      |((s059NoFrom x a b).card : ℝ) - b.card * (1 - p) ^ a.card|) ∨
    s059Fr30139 a b (s059NoFrom x a b) x

/-- The failure event for frame 30139, given `S` and its class `a`. -/
def s059Fail30139 (p : ℝ) (S a : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∃ u ∈ S ∪ a, ¬ s055Sees x u a) ∨
    1 / 2 * s055mu p S a ≤ |((s055Qa S a x).card : ℝ) - s055mu p S a| ∨
    s059Fb30139 p S a (s055Qa S a x) x

lemma s059_dep_Fr30139 (a b r : Finset (Fin n)) (hr : r ⊆ b) :
    DependsOn (s059Fr30139 a b r) {i | i.1 ∉ a ∧ i.2 ∈ b} := by
  refine s059_dep_or ((s059_dep_exNoSee _ _).mono ?_) ((s059_dep_exNoSee _ _).mono ?_)
  · rintro i ⟨h1, h2⟩; exact ⟨Finset.mem_compl.1 h1, hr h2⟩
  · rintro i ⟨h1, h2⟩; exact ⟨Finset.mem_compl.1 h1, (Finset.mem_sdiff.1 h2).1⟩

lemma s059_dep_Fb30139 (S a b : Finset (Fin n)) (hb : b ⊆ (S ∪ a)ᶜ) :
    DependsOn (s059Fb30139 p S a b) {i : Fin n × Fin n | i.2 ∉ S ∪ a} := by
  have hR : ∀ v ∈ (S ∪ a ∪ b)ᶜ, v ∉ S ∪ a := fun v hv h =>
    Finset.mem_compl.1 hv (Finset.mem_union_left _ h)
  have hb' : ∀ v ∈ b, v ∉ S ∪ a := fun v hv => Finset.mem_compl.1 (hb hv)
  refine s059_dep_or ((s059_dep_exNoSee _ _).mono ?_)
    (s059_dep_or ((s059_dep_exNoSee _ _).mono ?_) (s059_dep_or ?_ ?_))
  · rintro i ⟨-, h2⟩; exact hR _ h2
  · rintro i ⟨-, h2⟩; exact hb' _ h2
  · intro x y h
    beta_reduce
    rw [s059_dep_noFrom a b fun i hi => h i (hb' _ hi.2)]
  · intro x y h
    beta_reduce
    rw [s059_dep_noFrom a b fun i hi => h i (hb' _ hi.2)]
    exact s059_dep_Fr30139 a b _ (Finset.filter_subset _ _) x y fun i hi => h i (hb' _ hi.2)

lemma s059_dep_Fail30139 (S a : Finset (Fin n)) (had : Disjoint a S) :
    DependsOn (s059Fail30139 p S a) {i : Fin n × Fin n | i.2 ∈ S}ᶜ := by
  intro x y h
  have ha : ∀ i ∈ {i : Fin n × Fin n | i.2 ∈ a}, x i = y i := fun i hi =>
    h i fun hiS => Finset.disjoint_left.1 had hi hiS
  have hQ : s055Qa S a x = s055Qa S a y := s055_dep_Qa S a ha
  unfold s059Fail30139
  rw [hQ]
  refine or_congr ?_ (or_congr Iff.rfl ?_)
  · exact (s059_dep_exNoSee _ _) x y fun i hi => ha i hi.2
  · exact s059_dep_Fb30139 S a _ (Finset.filter_subset _ _) x y fun i hi => h i fun hiS =>
      hi (Finset.mem_union_left _ hiS)

/-- Outside the failure event, `S` (independent, with class `a`) is good for frame 30139. -/
lemma s059_good_of_not_fail30139 {x : Fin n × Fin n → Bool} {S : Finset (Fin n)}
    (hS : S.Nonempty) (hind : s055Ind S x) (hc : (s055cls x S).Nonempty)
    (hF : ¬ s059Fail30139 p S (s055cls x S) x) : s059Good30139 x S := by
  classical
  set a := s055cls x S with ha
  simp only [s059Fail30139, s059Fb30139, s059Fr30139, not_or, not_exists, not_and,
    not_not] at hF
  obtain ⟨h1, -, h3, h7, -, h5, h6⟩ := hF
  have hZ : s059P1 x S = s055Qa S a x := by
    ext u; simp [s059P1, s055Qa, s055_mem_Z, ha, and_comm]
  have hQ : s059Qe x S = s059NoFrom x a (s055Qa S a x) := by rw [s059Qe, hZ]
  have hP : s059P1e x S = s055Qa S a x \ s059NoFrom x a (s055Qa S a x) := by
    rw [s059P1e, hQ, hZ]
  obtain ⟨s, hs⟩ := hS
  have hsa : s ∉ a := fun h => (s055_mem_cls.1 h).2 hs
  have hA : (S ∪ a ∪ s059P1e x S ∪ s059Qe x S)ᶜ = (S ∪ a ∪ s055Qa S a x)ᶜ := by
    rw [hP, hQ]; ext v; simp [s059NoFrom]
  have hPall : ∀ u, s055Sees x u (s059P1e x S) := by
    intro u; rw [hP]
    by_cases hu : u ∈ a
    · obtain ⟨v, hv, hx⟩ := h7 u hu
      refine ⟨v, Finset.mem_sdiff.2 ⟨hv, fun hvr => ?_⟩, hx⟩
      rw [(Finset.mem_filter.1 hvr).2 u hu] at hx; exact Bool.false_ne_true hx
    · exact h6 u (Finset.mem_compl.2 hu)
  refine ⟨⟨s, hs⟩, hind, hc, h1, ?_, ?_, ?_, hPall, ?_⟩
  · obtain ⟨v, hv, -⟩ := h5 s (Finset.mem_compl.2 hsa); rw [hQ]; exact ⟨v, hv⟩
  · intro u hu; rw [hQ]; exact h5 u (Finset.mem_compl.2 hu)
  · obtain ⟨v, hv, -⟩ := hPall s; exact ⟨v, hv⟩
  · intro u; rw [hA]; exact h3 u (Finset.mem_univ _)

/-- The explicit bound for frame 30139 (`M = n - k - c`, `μ = M q^c`, `N = M - 3μ/2`,
`μ₂ = (μ/2) q^c`). -/
noncomputable def s059eps30139 (q : ℝ) (n k c : ℕ) : ℝ :=
  let M : ℝ := n - k - c
  let μ := M * q ^ c
  let N := M - 3 / 2 * μ
  let μ₂ := μ / 2 * q ^ c
  (k + c) * q ^ c + 4 / μ + n * q ^ N + c * q ^ (μ / 2) + 4 / μ₂ + n * q ^ (μ₂ / 2) +
    n * q ^ (μ / 2 * (1 - 3 / 2 * q ^ c))

set_option maxHeartbeats 1000000 in
theorem s059_pr_fail30139 (hp : 0 ≤ p) (hp1 : p < 1) (S a : Finset (Fin n))
    (had : Disjoint a S) (hqc' : 3 / 2 * (1 - p) ^ a.card ≤ 1)
    (hN : 0 < ((n : ℝ) - S.card - a.card) - 3 / 2 * (((n : ℝ) - S.card - a.card) *
      (1 - p) ^ a.card)) :
    pr p (s059Fail30139 p S a) ≤ s059eps30139 (1 - p) n S.card a.card := by
  classical
  have hp1' : p ≤ 1 := hp1.le
  set q := 1 - p with hqdef
  have hq0 : 0 < q := by linarith
  set k := S.card
  set c := a.card
  set M : ℝ := (n : ℝ) - k - c with hM
  set μ := M * q ^ c with hμdef
  set N := M - 3 / 2 * μ with hNdef
  set μ₂ := μ / 2 * q ^ c with hμ₂def
  have hqc : 0 < q ^ c := pow_pos hq0 c
  have hM0 : 0 < M := by
    by_contra h; push Not at h
    have : N = M * (1 - 3 / 2 * q ^ c) := by rw [hNdef, hμdef]; ring
    nlinarith
  have hμ0 : 0 < μ := mul_pos hM0 hqc
  have hμ₂0 : 0 < μ₂ := by positivity
  have hRc : ((S ∪ a)ᶜ.card : ℝ) = M := s059_card_compl_union had
  have hmu : s055mu p S a = μ := by rw [s055mu, hRc]
  let G : Finset (Fin n) → Prop := fun b => b ⊆ (S ∪ a)ᶜ ∧ 1 / 2 * μ < b.card ∧
    (b.card : ℝ) < 3 / 2 * μ
  have hincl : ∀ x, s059Fail30139 p S a x →
      (∃ u ∈ S ∪ a, ¬ s055Sees x u a) ∨
      (1 / 2 * s055mu p S a ≤ |((s055Qa S a x).card : ℝ) - s055mu p S a| ∨
      (G (s055Qa S a x) ∧ s059Fb30139 p S a (s055Qa S a x) x)) := by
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
      (G (s055Qa S a x) ∧ s059Fb30139 p S a (s055Qa S a x) x))
  have hor2 := pr_or_le (p := p) hp hp1'
    (fun x => 1 / 2 * s055mu p S a ≤ |((s055Qa S a x).card : ℝ) - s055mu p S a|)
    (fun x => G (s055Qa S a x) ∧ s059Fb30139 p S a (s055Qa S a x) x)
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
  set εb : ℝ := n * q ^ N + c * q ^ (μ / 2) + 4 / μ₂ + n * q ^ (μ₂ / 2) +
    n * q ^ (μ / 2 * (1 - 3 / 2 * q ^ c)) with hεb
  have hεb0 : 0 ≤ εb := by positivity
  have hstage : pr p (fun x => G (s055Qa S a x) ∧ s059Fb30139 p S a (s055Qa S a x) x) ≤
      εb := by
    refine s059_stage hp hp1' (K := {i : Fin n × Fin n | i.2 ∈ a}) (s055Qa S a)
      (fun x y h => s055_dep_Qa S a h) G (s059Fb30139 p S a)
      (fun b hb => (s059_dep_Fb30139 S a b hb.1).mono fun i hi hia =>
        hi (Finset.mem_union_right _ hia)) hεb0 ?_
    rintro b ⟨hbsub, hb1, hb2⟩
    set R := (S ∪ a ∪ b)ᶜ with hRdef
    have hRcard : (R.card : ℝ) = M - b.card := by
      rw [hRdef, s059_card_compl_union3 had hbsub]
    have hRN : N < R.card := by rw [hRcard]; linarith
    set μb := (b.card : ℝ) * q ^ c with hμbdef
    have hμb : μ₂ ≤ μb := mul_le_mul_of_nonneg_right (by linarith) hqc.le
    have hμb0 : 0 < μb := lt_of_lt_of_le hμ₂0 hμb
    let G' : Finset (Fin n) → Prop := fun r => r ⊆ b ∧ 1 / 2 * μb < r.card ∧
      (r.card : ℝ) < 3 / 2 * μb
    have hincl2 : ∀ x, s059Fb30139 p S a b x →
        ((∃ u ∈ (univ : Finset (Fin n)), ¬ s055Sees x u R) ∨
          (∃ u ∈ a, ¬ s055Sees x u b)) ∨
        (1 / 2 * μb ≤ |((s059NoFrom x a b).card : ℝ) - μb| ∨
          (G' (s059NoFrom x a b) ∧ s059Fr30139 a b (s059NoFrom x a b) x)) := by
      intro x hx
      rcases hx with h | h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl h)
      · by_cases h2 : 1 / 2 * μb ≤ |((s059NoFrom x a b).card : ℝ) - μb|
        · exact Or.inr (Or.inl h2)
        · have := s059_dev_le h2
          refine Or.inr (Or.inr ⟨⟨Finset.filter_subset _ _, ?_, ?_⟩, h⟩) <;>
            linarith [this.1, this.2]
    have hm2 := pr_mono hp hp1' hincl2
    have ho1 := pr_or_le (p := p) hp hp1'
      (fun x => (∃ u ∈ (univ : Finset (Fin n)), ¬ s055Sees x u R) ∨
          (∃ u ∈ a, ¬ s055Sees x u b))
      (fun x => 1 / 2 * μb ≤ |((s059NoFrom x a b).card : ℝ) - μb| ∨
          (G' (s059NoFrom x a b) ∧ s059Fr30139 a b (s059NoFrom x a b) x))
    have ho2 := pr_or_le (p := p) hp hp1'
      (fun x => ∃ u ∈ (univ : Finset (Fin n)), ¬ s055Sees x u R)
      (fun x => ∃ u ∈ a, ¬ s055Sees x u b)
    have ho3 := pr_or_le (p := p) hp hp1'
      (fun x => 1 / 2 * μb ≤ |((s059NoFrom x a b).card : ℝ) - μb|)
      (fun x => G' (s059NoFrom x a b) ∧ s059Fr30139 a b (s059NoFrom x a b) x)
    have hE3 : pr p (fun x => ∃ u ∈ (univ : Finset (Fin n)), ¬ s055Sees x u R) ≤
        n * q ^ N := by
      have := s059_pr_exists_noSee hp hp1 univ R hRN.le
      rwa [Finset.card_univ, Fintype.card_fin] at this
    have hE7 : pr p (fun x => ∃ u ∈ a, ¬ s055Sees x u b) ≤ c * q ^ (μ / 2) :=
      s059_pr_exists_noSee hp hp1 a b (by linarith)
    have hE4 : pr p (fun x => 1 / 2 * μb ≤ |((s059NoFrom x a b).card : ℝ) - μb|) ≤
        4 / μ₂ := by
      have := s059_dev_cols (p := p) hp hp1' b a (δ := 1 / 2) (by norm_num) hμb0
      refine this.trans ?_
      rw [show 1 / ((1 / 2 : ℝ) ^ 2 * μb) = 4 / μb by field_simp; norm_num]
      exact div_le_div_of_nonneg_left (by norm_num) hμ₂0 hμb
    set εr : ℝ := n * q ^ (μ₂ / 2) + n * q ^ (μ / 2 * (1 - 3 / 2 * q ^ c)) with hεr
    have hεr0 : 0 ≤ εr := by positivity
    have hst : pr p (fun x => G' (s059NoFrom x a b) ∧
        s059Fr30139 a b (s059NoFrom x a b) x) ≤ εr := by
      refine s059_stage hp hp1' (K := {i : Fin n × Fin n | i.1 ∈ a ∧ i.2 ∈ b})
        (fun x => s059NoFrom x a b) (fun x y h => s059_dep_noFrom a b h) G'
        (s059Fr30139 a b) (fun r hr => (s059_dep_Fr30139 a b r hr.1).mono
          fun i hi hi' => hi.1 hi'.1) hεr0 ?_
      rintro r ⟨hrsub, hr1, hr2⟩
      have hac : (aᶜ.card : ℝ) ≤ n := by
        have := Finset.card_le_univ aᶜ; rw [Fintype.card_fin] at this; exact_mod_cast this
      have h5 := s059_pr_exists_noSee hp hp1 aᶜ r (t := μ₂ / 2) (by linarith)
      have hbr : ((b \ r).card : ℝ) = b.card - r.card := by
        rw [Finset.card_sdiff_of_subset hrsub, Nat.cast_sub (Finset.card_le_card hrsub)]
      have h6 := s059_pr_exists_noSee hp hp1 aᶜ (b \ r) (t := μ / 2 * (1 - 3 / 2 * q ^ c)) (by
        rw [hbr]
        have h1 : μ / 2 * (1 - 3 / 2 * q ^ c) ≤ b.card * (1 - 3 / 2 * q ^ c) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        have h2 : (r.card : ℝ) < 3 / 2 * (b.card * q ^ c) := hr2
        linarith only [h1, h2])
      have hq1 : 0 ≤ q ^ (μ₂ / 2) := Real.rpow_nonneg hq0.le _
      have hq2 : 0 ≤ q ^ (μ / 2 * (1 - 3 / 2 * q ^ c)) := Real.rpow_nonneg hq0.le _
      have hor := pr_or_le (p := p) hp hp1' (fun x => ∃ u ∈ aᶜ, ¬ s055Sees x u r)
        (fun x => ∃ u ∈ aᶜ, ¬ s055Sees x u (b \ r))
      have heq : pr p (s059Fr30139 a b r) = pr p (fun x => (∃ u ∈ aᶜ, ¬ s055Sees x u r) ∨
          (∃ u ∈ aᶜ, ¬ s055Sees x u (b \ r))) := rfl
      have h7 := mul_le_mul_of_nonneg_right hac hq1
      have h8 := mul_le_mul_of_nonneg_right hac hq2
      rw [heq]
      linarith only [hor, h5, h6, h7, h8]
    rw [hεb]
    rw [hεr] at hst
    linarith only [hm2, ho1, ho2, ho3, hE3, hE7, hE4, hst]
  have hfin : s059eps30139 (1 - p) n k c = (k + c) * q ^ c + 4 / μ + εb := by
    simp only [s059eps30139, hεb]; ring
  rw [hfin]
  linarith only [hmono, hor1, hor2, hE1, hE2, hstage]

end Fail30139

end Modal.Random

namespace Modal.Random

open Finset Filter Topology Real

/-- The size of the class for frame 30139: `c = ⌊0.45 L⌋`. (The book's
`c = min(⌊U⌋, ⌊0.45 L⌋)` with `U = n 2^{-k} = γL`, `γ ∈ (1/2, 1]`; since `U > L/2`, this is
`⌊0.45 L⌋`.) -/
noncomputable def s059c30139 (n : ℕ) : ℕ := ⌊9 / 20 * s059L n⌋₊

set_option maxHeartbeats 1000000 in
/-- The analysis for frame 30139 at `p = 1/2`. -/
lemma s059_eps30139_le {n k : ℕ} (hn : 1 ≤ n) (hL : 128 ≤ s059L n)
    (hnL : 128 * s059L n ≤ n) (hw : 64 * s059L n ≤ (2 : ℝ) ^ (1 / 10 * s059L n))
    (hk : (k : ℝ) ≤ s059L n) :
    1 ≤ s059c30139 n ∧ 3 / 2 * (1 / 2 : ℝ) ^ s059c30139 n ≤ 1 ∧
    0 < ((n : ℝ) - k - s059c30139 n) - 3 / 2 * (((n : ℝ) - k - s059c30139 n) *
      (1 / 2) ^ s059c30139 n) ∧
    s059eps30139 (1 / 2) n k (s059c30139 n) ≤
      8 * s059L n * (2 : ℝ) ^ (-(1 / 10 * s059L n)) + 8 / s059L n := by
  set L := s059L n with hLdef
  set c := s059c30139 n with hcdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL0 : 0 < L := by linarith
  have hc1 : (c : ℝ) ≤ 9 / 20 * L := Nat.floor_le (by positivity)
  have hc2 : 9 / 20 * L - 1 < c := by
    have := Nat.lt_floor_add_one (9 / 20 * L)
    have e : (c : ℝ) = (⌊9 / 20 * L⌋₊ : ℝ) := rfl
    rw [e]; linarith
  have hcL : (c : ℝ) ≤ L := by linarith
  have hc1' : 1 ≤ c := by
    have : (0 : ℝ) < c := by linarith
    exact_mod_cast this
  set t := (1 / 2 : ℝ) ^ c with htdef
  set v := (2 : ℝ) ^ (-(9 / 20 * L)) with hv
  set u := (2 : ℝ) ^ (-(1 / 10 * L)) with hu
  set w := (2 : ℝ) ^ (1 / 10 * L) with hwdef
  have ht : t = (2 : ℝ) ^ (-(c : ℝ)) := s059_half_pow c
  have hvt : v ≤ t := by
    rw [ht]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have htv : t ≤ 2 * v := by
    rw [ht, hv]
    have : (2 : ℝ) ^ (-(c : ℝ)) ≤ (2 : ℝ) ^ (1 + -(9 / 20 * L)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rwa [Real.rpow_add (by norm_num), Real.rpow_one] at this
  have hv0 : 0 < v := by positivity
  have hu0 : 0 < u := by positivity
  have hvu : v ≤ u := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have huw : u * w = 1 := by
    rw [hu, hwdef, ← Real.rpow_add (by norm_num)]; simp
  have hnv : n * v ≥ w := by
    rw [hv, hwdef, ← s059_two_pow_L hn, ← hLdef, ← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hnvv : n * v * v = w := by
    rw [hv, hwdef, ← s059_two_pow_L hn, ← hLdef, ← Real.rpow_add (by norm_num),
      ← Real.rpow_add (by norm_num)]
    ring_nf
  have hv64 : v ≤ 1 / 64 := by
    have : u ≤ 1 / 64 := by
      have : 64 ≤ w := by nlinarith
      rw [← mul_le_mul_iff_of_pos_right (by linarith : (0 : ℝ) < w)]; nlinarith
    linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set M : ℝ := (n : ℝ) - k - c with hM
  set μ := M * t with hμ
  set N := M - 3 / 2 * μ with hN
  set μ₂ := μ / 2 * t with hμ₂
  have hM2 : (n : ℝ) / 2 ≤ M := by rw [hM]; linarith
  have hμ_lo : n * v / 2 ≤ μ := by
    have := mul_le_mul hM2 hvt hv0.le (by linarith)
    rw [hμ]; nlinarith
  have hμ_up : μ ≤ 2 * n * v := by
    have : M ≤ n := by rw [hM]; linarith
    have := mul_le_mul this htv (by positivity) hn0.le
    rw [hμ]; linarith
  have hN_lo : (n : ℝ) / 2 ≤ N := by
    have : 3 * n * v ≤ 3 * n / 64 := by nlinarith
    rw [hN]; nlinarith
  have hμ₂_lo : w / 4 ≤ μ₂ := by
    have := mul_le_mul hμ_lo hvt hv0.le (by linarith)
    rw [hμ₂]; nlinarith
  have hfac : 1 / 2 ≤ 1 - 3 / 2 * t := by linarith
  refine ⟨hc1', by linarith, by linarith, ?_⟩
  change (k + c) * t + 4 / μ + n * (1 / 2 : ℝ) ^ N + c * (1 / 2 : ℝ) ^ (μ / 2) + 4 / μ₂ +
    n * (1 / 2 : ℝ) ^ (μ₂ / 2) + n * (1 / 2 : ℝ) ^ (μ / 2 * (1 - 3 / 2 * t)) ≤ _
  have T3 : (n : ℝ) * (1 / 2 : ℝ) ^ N ≤ u :=
    s059_n_half_le' hn (by rw [← hLdef]; linarith only [hN_lo, hnL, hL])
  have T6 : (n : ℝ) * (1 / 2 : ℝ) ^ (μ₂ / 2) ≤ u :=
    s059_n_half_le' hn (by rw [← hLdef]; linarith only [hμ₂_lo, hw, hL])
  have T7 : (n : ℝ) * (1 / 2 : ℝ) ^ (μ / 2 * (1 - 3 / 2 * t)) ≤ u := by
    refine s059_n_half_le' hn ?_
    have : μ / 2 * (1 / 2) ≤ μ / 2 * (1 - 3 / 2 * t) :=
      mul_le_mul_of_nonneg_left hfac (by linarith only [hμ_lo, hnv, hw, hL])
    rw [← hLdef]; linarith only [this, hμ_lo, hnv, hw, hL]
  have h4 : (1 / 2 : ℝ) ^ (μ / 2) ≤ u := by
    rw [s059_half_rpow, hu]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith only [hμ_lo, hnv, hw, hL])
  clear_value L c t v u w M μ N μ₂
  have T1 : (k + c) * t ≤ 4 * L * u := by
    have h1 : (k + c) * t ≤ 2 * L * t :=
      mul_le_mul_of_nonneg_right (by linarith only [hk, hcL]) (by linarith only [hvt, hv0])
    have h2 : 2 * L * t ≤ 2 * L * (2 * v) := mul_le_mul_of_nonneg_left htv (by positivity)
    have h3 : 2 * L * (2 * v) ≤ 4 * L * u := by nlinarith only [hvu, hL0]
    linarith only [h1, h2, h3]
  have T2 : 4 / μ ≤ 4 / L :=
    div_le_div_of_nonneg_left (by norm_num) hL0 (by linarith only [hμ_lo, hnv, hw, hL])
  have T5 : 4 / μ₂ ≤ 4 / L :=
    div_le_div_of_nonneg_left (by norm_num) hL0 (by linarith only [hμ₂_lo, hw, hL])
  have T4 : (c : ℝ) * (1 / 2 : ℝ) ^ (μ / 2) ≤ L * u :=
    mul_le_mul hcL h4 (by positivity) hL0.le
  have hLu : 3 * u ≤ 3 * L * u := by nlinarith only [hL, hu0]
  have hs1 := add_le_add T1 T2
  have hs2 := add_le_add hs1 T3
  have hs3 := add_le_add hs2 T4
  have hs4 := add_le_add hs3 T5
  have hs5 := add_le_add hs4 T6
  have hsum := add_le_add hs5 T7
  refine hsum.trans ?_
  have e : 8 / L = 4 / L + 4 / L := by ring
  rw [e]
  linarith only [hLu]

/-- **Frame 30139 at `p = 1/2`, reduced to the second moment of `W''`.** For any `k(n)` with
`1 ≤ k ≤ L`, with `c(n) = ⌊0.45 L⌋`: if `E W'' > 0` and `E[W''²]/E[W'']² → 1`, then frame
30139 is present. -/
theorem s059_present30139_half (k : ℕ → ℕ)
    (hk : ∀ᶠ n : ℕ in atTop, 1 ≤ k n ∧ (k n : ℝ) ≤ s059L n)
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < ∑ S ∈ (univ : Finset (Fin n)).powersetCard (k n),
      pr (1 / 2) (s055F'' (s059c30139 n) S))
    (hsm : Tendsto (fun n => s059ratio (1 / 2) n (k n) (s059c30139 n)) atTop (𝓝 1)) :
    Modal.Present (1 / 2) frame30139 := by
  have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  have hw : ∀ᶠ n : ℕ in atTop, 64 * s059L n ≤ (2 : ℝ) ^ (1 / 10 * s059L n) := by
    have h1 := s059_tendsto_pow_two 1 (by norm_num : (0 : ℝ) < 1 / 10)
    filter_upwards [s059_tendsto_L.eventually (h1.eventually (ge_mem_nhds
      (by norm_num : (0 : ℝ) < 1 / 64)))] with n h
    rw [pow_one, Real.rpow_neg (by norm_num), mul_inv_le_iff₀ (by positivity)] at h
    linarith
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ k n ∧ 1 ≤ s059c30139 n ∧
      3 / 2 * (1 / 2 : ℝ) ^ s059c30139 n ≤ 1 ∧
      0 < ((n : ℝ) - k n - s059c30139 n) - 3 / 2 * (((n : ℝ) - k n - s059c30139 n) *
        (1 / 2) ^ s059c30139 n) ∧
      s059eps30139 (1 / 2) n (k n) (s059c30139 n) ≤
        8 * s059L n * (2 : ℝ) ^ (-(1 / 10 * s059L n)) + 8 / s059L n := by
    filter_upwards [hk, s059_eventually_L3, hw] with n h1 h2 h3
    obtain ⟨hn, hL, -, hnL, -⟩ := h2
    exact ⟨h1.1, s059_eps30139_le hn hL hnL h3 h1.2⟩
  refine s059_present_of_W'' (by norm_num) (by norm_num) frame30139
    (fun n x S => s059Good30139 x S) (fun n x S h => s059_mapsOnto_30139 h)
    (fun n S a x => s059Fail30139 (1 / 2) S a x) k s059c30139
    (fun n => 8 * s059L n * (2 : ℝ) ^ (-(1 / 10 * s059L n)) + 8 / s059L n)
    (fun n S a had => s059_dep_Fail30139 S a had) ?_ ?_ ?_ hpos hsm
  · filter_upwards [hev] with n h x S hSk hF hnf
    refine s059_good_of_not_fail30139 ?_ hF.1 ?_ hnf
    · rw [← Finset.card_pos]; omega
    · rw [← Finset.card_pos, hF.2]; exact h.2.1
  · filter_upwards [hev] with n h S a hSk had hac
    obtain ⟨-, -, hqc, hN, hε⟩ := h
    have := s059_pr_fail30139 (p := 1 / 2) (by norm_num) (by norm_num) S a had
      (by rw [hq, hac]; exact hqc) (by rw [hq, hSk, hac]; exact hN)
    rw [hSk, hac, hq] at this
    exact this.trans hε
  · have h1 := ((s059_tendsto_pow_two 1 (by norm_num : (0 : ℝ) < 1 / 10)).const_mul 8).comp
      s059_tendsto_L
    have h2 : Tendsto (fun n => 8 / s059L n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop s059_tendsto_L
    have := h1.add h2
    rw [mul_zero, zero_add] at this
    refine this.congr fun n => ?_
    simp only [Function.comp, pow_one, mul_assoc]

end Modal.Random
