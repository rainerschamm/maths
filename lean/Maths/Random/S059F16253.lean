import Maths.Random.S059F30203

/-!
# S59, frame 16253

Frame 16253 (absent arrows `y₁ ↛ y₂`, `y₂ ↛ y₄`, `y₄ ↛ y₃`, `y₄ ↛ y₄`): `S = P₄`,
`C = P₂ = Z(S) \ S`, `P₁ = Z(C)`, `P₃` the points outside `S ∪ C ∪ P₁` that receive no arrow
from `S`. The failure event is that of frame 30203 with `T = S` in the last stage.
-/

namespace Modal.Random

open Finset Filter Topology Real

variable {n : ℕ}

abbrev frame16253 : Option (Fin 4) → Option (Fin 4) → Prop := s017codeFrame 4 16253

lemma frame16253_iff (a b : Option (Fin 4)) :
    frame16253 a b ↔ ¬ ((a = some 0 ∧ b = some 1) ∨ (a = some 1 ∧ b = some 3) ∨
      (a = some 3 ∧ b = some 2) ∨ (a = some 3 ∧ b = some 3)) := by
  revert a b; decide

/-- Frame 16253: `P₃`, the points outside `S ∪ C ∪ P₁` that receive no arrow from `S`. -/
def s059P3d (x : Fin n × Fin n → Bool) (S : Finset (Fin n)) : Finset (Fin n) :=
  s059NoFrom x S (S ∪ s055cls x S ∪ s059P1 x S)ᶜ

def s059Xd (x : Fin n × Fin n → Bool) (S : Finset (Fin n)) : Fin 4 → Finset (Fin n) :=
  ![s059P1 x S, s055cls x S, s059P3d x S, S]

/-- The conditions of Lemma 38 for frame 16253. -/
def s059Good16253 (x : Fin n × Fin n → Bool) (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ s055Ind S x ∧ (s055cls x S).Nonempty ∧
    (∀ u ∈ S ∪ s055cls x S, s055Sees x u (s055cls x S)) ∧ (s059P1 x S).Nonempty ∧
    (∀ u, s055Sees x u (s059P1 x S)) ∧ (s059P3d x S).Nonempty ∧
    (∀ u ∉ S, s055Sees x u (s059P3d x S)) ∧
    ∀ u, s055Sees x u (S ∪ s055cls x S ∪ s059P1 x S ∪ s059P3d x S)ᶜ

/-- **Lemma 38 for frame 16253.** -/
theorem s059_mapsOnto_16253 {x : Fin n × Fin n → Bool} {S : Finset (Fin n)}
    (h : s059Good16253 x S) : MapsOnto (fun u v : Fin n => x (u, v) = true) frame16253 := by
  classical
  obtain ⟨hS, hind, hC, hSC, hP1, hP1all, hP3, hP3all, hAall⟩ := h
  have d1 := s059_disj_cls x S
  have d2 := s059_disj_P1 x S
  have d3 := s059_disj_noFrom x S (S ∪ s055cls x S ∪ s059P1 x S)ᶜ
  rw [compl_compl] at d3
  change Disjoint _ (s059P3d x S) at d3
  simp only [Finset.disjoint_union_left] at d2 d3
  obtain ⟨d2a, d2b⟩ := d2
  obtain ⟨⟨d3a, d3b⟩, d3c⟩ := d3
  have hX : ∀ i j, i ≠ j → Disjoint (s059Xd x S i) (s059Xd x S j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [s059Xd] at hij ⊢ <;>
      first | assumption | exact Disjoint.symm ‹_›
  have e : ∀ v i, s059toF (s059Xd x S) v = some i ↔ v ∈ s059Xd x S i := s059toF_eq_some hX
  have e0 : ∀ v, s059toF (s059Xd x S) v = some 0 ↔ v ∈ s059P1 x S := fun v => e v 0
  have e1 : ∀ v, s059toF (s059Xd x S) v = some 1 ↔ v ∈ s055cls x S := fun v => e v 1
  have e2 : ∀ v, s059toF (s059Xd x S) v = some 2 ↔ v ∈ s059P3d x S := fun v => e v 2
  have e3 : ∀ v, s059toF (s059Xd x S) v = some 3 ↔ v ∈ S := fun v => e v 3
  have eA : ∀ v, v ∈ (S ∪ s055cls x S ∪ s059P1 x S ∪ s059P3d x S)ᶜ →
      s059toF (s059Xd x S) v = none := fun v hv => by
    refine s059toF_none fun i => ?_
    simp only [Finset.mem_compl, Finset.mem_union, not_or] at hv
    fin_cases i <;> simp [s059Xd, hv]
  have see : ∀ u (T : Finset (Fin n)) t, s055Sees x u T →
      (∀ v ∈ T, s059toF (s059Xd x S) v = t) →
      ∃ v, s059toF (s059Xd x S) v = t ∧ x (u, v) = true := fun u T t ⟨v, hv, hx⟩ hT =>
    ⟨v, hT v hv, hx⟩
  refine s059_mapsOnto_toF _ x (s059Xd x S) hX (fun i => ?_) ?_ ?_ ?_
  · fin_cases i
    · exact hP1
    · exact hC
    · exact hP3
    · exact hS
  · obtain ⟨u⟩ : Nonempty (Fin n) := ⟨hS.choose⟩
    obtain ⟨v, hv, -⟩ := hAall u
    exact ⟨v, (s059toF_eq_none hX v).1 (eA v hv)⟩
  · intro u v h
    rw [frame16253_iff, not_not] at h
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [e0] at hu; rw [e1] at hv
      exact s055_mem_Z.1 (Finset.mem_sdiff.1 hu).1 v hv
    · rw [e1] at hu; rw [e3] at hv
      exact s055_mem_Z.1 (s055_mem_cls.1 hu).1 v hv
    · rw [e3] at hu; rw [e2] at hv
      exact (Finset.mem_filter.1 hv).2 u hu
    · rw [e3] at hu hv; exact hind u hu v hv
  · intro u t ht
    rcases t with _ | i
    · exact see u _ _ (hAall u) eA
    · fin_cases i
      · exact see u _ _ (hP1all u) fun v hv => (e0 v).2 hv
      · have hu : u ∉ s059P1 x S := fun hu => by
          rw [(e0 u).2 hu] at ht; exact absurd ht (by decide)
        refine see u _ _ ?_ fun v hv => (e1 v).2 hv
        by_cases hSC' : u ∈ S ∪ s055cls x S
        · exact hSC u hSC'
        · refine s055_not_mem_Z.1 fun hZ => hu ?_
          exact Finset.mem_sdiff.2 ⟨hZ, hSC'⟩
      · have hu : u ∉ S := fun hu => by
          rw [(e3 u).2 hu] at ht; exact absurd ht (by decide)
        exact see u _ _ (hP3all u hu) fun v hv => (e2 v).2 hv
      · have hu1 : u ∉ S := fun hu => by
          rw [(e3 u).2 hu] at ht; exact absurd ht (by decide)
        have hu2 : u ∉ s055cls x S := fun hu => by
          rw [(e1 u).2 hu] at ht; exact absurd ht (by decide)
        refine see u _ _ ?_ fun v hv => (e3 v).2 hv
        exact s055_not_mem_Z.1 fun hZ => hu2 (s055_mem_cls.2 ⟨hZ, hu1⟩)

section Fail16253

variable {p : ℝ}

/-- The failure event for frame 16253: that of frame 30203 with `T = S`. -/
abbrev s059Fail16253 (p : ℝ) (S a : Finset (Fin n)) : (Fin n × Fin n → Bool) → Prop :=
  s059FailG p S a S

/-- Outside the failure event, `S` (independent, with class `a`) is good for frame 16253. -/
lemma s059_good_of_not_fail16253 {x : Fin n × Fin n → Bool} {S : Finset (Fin n)}
    (hS : S.Nonempty) (hind : s055Ind S x) (hc : (s055cls x S).Nonempty)
    (hF : ¬ s059Fail16253 p S (s055cls x S) x) : s059Good16253 x S := by
  classical
  set a := s055cls x S with ha
  simp only [s059Fail16253, s059FailG, s059FbG, s059FrG, not_or, not_exists, not_and,
    not_not] at hF
  obtain ⟨h1, -, h3, h7, -, h5, h6⟩ := hF
  have hP1 : s059P1 x S = s055Qa S a x := by
    ext u; simp [s059P1, s055Qa, s055_mem_Z, ha, and_comm]
  have hP3 : s059P3d x S = s059NoFrom x S (S ∪ a ∪ s055Qa S a x)ᶜ := by
    rw [s059P3d, hP1]
  obtain ⟨s, hs⟩ := hS
  have hA : (S ∪ a ∪ s059P1 x S ∪ s059P3d x S)ᶜ =
      (S ∪ a ∪ s055Qa S a x)ᶜ \ s059NoFrom x S (S ∪ a ∪ s055Qa S a x)ᶜ := by
    rw [hP1, hP3]; ext v; simp [s059NoFrom]; tauto
  obtain ⟨c0, hc0⟩ := hc
  have hc0S : c0 ∉ S := (s055_mem_cls.1 hc0).2
  refine ⟨⟨s, hs⟩, hind, ⟨c0, hc0⟩, h1, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨v, hv, -⟩ := h3 s (Finset.mem_univ _); rw [hP1]; exact ⟨v, hv⟩
  · intro u; rw [hP1]; exact h3 u (Finset.mem_univ _)
  · obtain ⟨v, hv, -⟩ := h5 c0 (Finset.mem_compl.2 hc0S); rw [hP3]; exact ⟨v, hv⟩
  · intro u hu; rw [hP3]; exact h5 u (Finset.mem_compl.2 hu)
  · intro u
    rw [hA]
    by_cases hu : u ∈ S
    · obtain ⟨v, hv, hx⟩ := h7 u hu
      refine ⟨v, Finset.mem_sdiff.2 ⟨hv, fun hvr => ?_⟩, hx⟩
      rw [(Finset.mem_filter.1 hvr).2 u hu] at hx; exact Bool.false_ne_true hx
    · exact h6 u (Finset.mem_compl.2 hu)

end Fail16253

end Modal.Random

namespace Modal.Random

open Finset Filter Topology Real

/-- The bound for frame 16253 (`T = S`). -/
noncomputable abbrev s059eps16253 (q : ℝ) (n k c : ℕ) : ℝ := s059epsG q n k c k

set_option maxHeartbeats 1000000 in
/-- The analysis for frame 16253 at `p = 1/2`: `c` with `L² < n 2^{-c} ≤ 2L²`, and `k` with
`1.6 L ≤ n 2^{-k} ≤ 4L`. -/
lemma s059_eps16253_le {n k : ℕ} (hn : 1 ≤ n) (hL : 8 ≤ s059L n)
    (hnL3 : 64 * s059L n ^ 3 ≤ n) (hk1 : 1 ≤ k) (hk : (k : ℝ) ≤ s059L n)
    (hU1 : 1.6 * s059L n ≤ n * (1 / 2 : ℝ) ^ k) (hU2 : n * (1 / 2 : ℝ) ^ k ≤ 4 * s059L n) :
    1 ≤ s059cw n (2 * s059L n ^ 2) ∧
    5 / 4 * (1 / 2 : ℝ) ^ s059cw n (2 * s059L n ^ 2) ≤ 1 ∧
    5 / 4 * (1 / 2 : ℝ) ^ k ≤ 1 ∧
    0 < (((n : ℝ) - k - s059cw n (2 * s059L n ^ 2)) - 5 / 4 * (((n : ℝ) - k -
      s059cw n (2 * s059L n ^ 2)) * (1 / 2) ^ s059cw n (2 * s059L n ^ 2))) *
        (1 / 2) ^ k ∧
    s059eps16253 (1 / 2) n k (s059cw n (2 * s059L n ^ 2)) ≤
      8 * s059L n ^ 3 * (2 : ℝ) ^ (-(1 / 8 * s059L n)) + 32 / s059L n := by
  set L := s059L n with hLdef
  set c := s059cw n (2 * L ^ 2) with hcdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL0 : 0 < L := by linarith
  have hL2 : 2 * L ^ 2 < n := by nlinarith
  have h4L : Real.logb 2 (2 * L ^ 2) < L := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity), hLdef, s059_two_pow_L hn]
    exact hL2
  obtain ⟨hw1, hw2⟩ := s059_window hn (by positivity : 0 < 2 * L ^ 2) h4L
  obtain ⟨hc1, hcL⟩ := s059_cw_bounds (by nlinarith : (2 : ℝ) ≤ 2 * L ^ 2) h4L
  rw [← hcdef] at hw1 hw2 hc1 hcL
  set t := (1 / 2 : ℝ) ^ c with htdef
  set s := (1 / 2 : ℝ) ^ k with hsdef
  have ht0 : 0 < t := by positivity
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 / 2 := by
    rw [hsdef]
    have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hk1
    simpa using this
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have htl : L ^ 2 < n * t := by
    have := mul_lt_mul_of_pos_left hw1 hn0
    rw [show (n : ℝ) * (2 * L ^ 2 / (2 * n)) = L ^ 2 by field_simp] at this; exact this
  have htu : n * t ≤ 2 * L ^ 2 := by
    have := mul_le_mul_of_nonneg_left hw2 hn0.le
    rwa [show (n : ℝ) * (2 * L ^ 2 / n) = 2 * L ^ 2 by field_simp] at this
  set M : ℝ := (n : ℝ) - k - c with hM
  set μ := M * t with hμ
  set N := M - 5 / 4 * μ with hN
  set μ₂ := N * s with hμ₂
  have hL3 : 4 * L ^ 3 ≤ n / 16 := by linarith
  have h2Lt : 2 * L * t ≤ 1 / 16 := by
    rw [← mul_le_mul_iff_of_pos_right hn0]
    have := mul_le_mul_of_nonneg_left htu (by positivity : (0 : ℝ) ≤ 2 * L)
    nlinarith
  have hμ_lo : L ^ 2 / 2 ≤ μ := by
    have e : μ = n * t - (k + c) * t := by rw [hμ, hM]; ring
    rw [e]
    have : (k + c) * t ≤ 2 * L * t := mul_le_mul_of_nonneg_right (by linarith) ht0.le
    nlinarith
  have hμ_up : μ ≤ 2 * L ^ 2 := by
    have : μ ≤ n * t := by rw [hμ, hM]; nlinarith
    linarith
  have hN3 : (n : ℝ) - 3 * L ^ 2 ≤ N := by rw [hN, hM]; nlinarith
  have hN_lo : (n : ℝ) / 2 ≤ N := by nlinarith
  have hμ₂_lo : 3 / 2 * L ≤ μ₂ := by
    have h1 : ((n : ℝ) - 3 * L ^ 2) * s ≤ μ₂ := mul_le_mul_of_nonneg_right hN3 hs0.le
    have h2 : 3 * L ^ 2 * s ≤ 1 / 4 := by
      rw [← mul_le_mul_iff_of_pos_right hn0]
      have := mul_le_mul_of_nonneg_left hU2 (by positivity : (0 : ℝ) ≤ 3 * L ^ 2)
      nlinarith
    nlinarith
  have hfac : 3 / 8 ≤ 1 - 5 / 4 * s := by linarith
  refine ⟨hc1, ?_, by linarith, ?_, ?_⟩
  · have : t ≤ 1 / 2 := by
      rw [← mul_le_mul_iff_of_pos_left hn0]; nlinarith
    linarith
  · linarith
  · change (k + c) * t + 16 / μ + n * (1 / 2 : ℝ) ^ (3 / 4 * μ) + k * (1 / 2 : ℝ) ^ N +
      16 / μ₂ + n * (1 / 2 : ℝ) ^ (3 / 4 * μ₂) + n * (1 / 2 : ℝ) ^ (N * (1 - 5 / 4 * s)) ≤ _
    set u := (2 : ℝ) ^ (-(1 / 8 * L)) with hu
    have hu0 : 0 < u := by positivity
    have hnu : 1 ≤ n * u := by
      rw [hu, ← s059_two_pow_L hn, ← hLdef, ← Real.rpow_add (by norm_num)]
      exact Real.one_le_rpow (by norm_num) (by linarith only [hL])
    have T3 : (n : ℝ) * (1 / 2 : ℝ) ^ (3 / 4 * μ) ≤ u :=
      s059_n_half_le' hn (by rw [← hLdef]; nlinarith only [hμ_lo, hL])
    have T6 : (n : ℝ) * (1 / 2 : ℝ) ^ (3 / 4 * μ₂) ≤ u :=
      s059_n_half_le' hn (by rw [← hLdef]; linarith only [hμ₂_lo])
    have T7 : (n : ℝ) * (1 / 2 : ℝ) ^ (N * (1 - 5 / 4 * s)) ≤ u := by
      refine s059_n_half_le' hn ?_
      have : (n : ℝ) / 2 * (3 / 8) ≤ N * (1 - 5 / 4 * s) :=
        mul_le_mul hN_lo hfac (by norm_num) (by linarith only [hN_lo, hn0])
      have h8 : 128 * L ≤ n := by nlinarith
      rw [← hLdef]; linarith only [this, h8, hL]
    have h1N : (1 / 2 : ℝ) ^ N ≤ u := by
      have h8 : 128 * L ≤ n := by nlinarith
      rw [s059_half_rpow, hu]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hN_lo, h8, hL])
    rw [← hLdef] at hcL
    clear_value L c t s M μ N μ₂ u
    have T1 : (k + c) * t ≤ 4 * L ^ 3 * u := by
      have h1 : (k + c) * t ≤ 2 * L * t :=
        mul_le_mul_of_nonneg_right (by linarith only [hk, hcL]) ht0.le
      have h2 := mul_le_mul_of_nonneg_left htu (by positivity : (0 : ℝ) ≤ 2 * L)
      have h3 := mul_le_mul_of_nonneg_left hnu (by positivity : (0 : ℝ) ≤ 4 * L ^ 3)
      have : 2 * L * t ≤ 4 * L ^ 3 * u := by
        rw [← mul_le_mul_iff_of_pos_right hn0]; linarith only [h2, h3]
      linarith only [h1, this]
    have T2 : 16 / μ ≤ 16 / L :=
      div_le_div_of_nonneg_left (by norm_num) hL0 (by nlinarith only [hμ_lo, hL])
    have T5 : 16 / μ₂ ≤ 16 / L :=
      div_le_div_of_nonneg_left (by norm_num) hL0 (by linarith only [hμ₂_lo, hL0])
    have T4 : (k : ℝ) * (1 / 2 : ℝ) ^ N ≤ L * u :=
      mul_le_mul hk h1N (by positivity) hL0.le
    have hLu : 3 * u + L * u ≤ 4 * L ^ 3 * u := by
      have hL2 : 1 ≤ L ^ 2 := by nlinarith only [hL]
      have h2 : L ≤ L ^ 3 := by
        have := mul_le_mul_of_nonneg_left hL2 hL0.le; nlinarith only [this]
      have h1 : 1 ≤ L ^ 3 := by linarith only [h2, hL]
      nlinarith only [h1, h2, hu0]
    have hs1 := add_le_add T1 T2
    have hs2 := add_le_add hs1 T3
    have hs3 : (↑k + ↑c) * t + 16 / μ + ↑n * (1 / 2 : ℝ) ^ (3 / 4 * μ) + ↑k * (1 / 2 : ℝ) ^ N ≤
        4 * L ^ 3 * u + 16 / L + u + L * u := add_le_add hs2 T4
    have hs4 := add_le_add hs3 T5
    have hs5 := add_le_add hs4 T6
    have hsum := add_le_add hs5 T7
    refine hsum.trans ?_
    have e : 32 / L = 16 / L + 16 / L := by ring
    rw [e]
    linarith only [hLu]

/-- The size of the class for frame 16253: `L² < n 2^{-c} ≤ 2L²`. -/
noncomputable def s059c16253 (n : ℕ) : ℕ := s059cw n (2 * s059L n ^ 2)

/-- **Frame 16253 at `p = 1/2`, reduced to the second moment of `W''`.** For any `k(n)` with
`1.6 L ≤ n 2^{-k} ≤ 4L` (the book takes `n 2^{-k} = γ L` with `γ ∈ [1.6, 3.2)`), with `c(n)` the
book's size (`L² < n 2^{-c} ≤ 2L²`): if `E W'' > 0` and `E[W''²]/E[W'']² → 1`, then frame
16253 is present. -/
theorem s059_present16253_half (k : ℕ → ℕ)
    (hk : ∀ᶠ n : ℕ in atTop, 1 ≤ k n ∧ (k n : ℝ) ≤ s059L n ∧
      1.6 * s059L n ≤ n * (1 / 2 : ℝ) ^ k n ∧ n * (1 / 2 : ℝ) ^ k n ≤ 4 * s059L n)
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < ∑ S ∈ (univ : Finset (Fin n)).powersetCard (k n),
      pr (1 / 2) (s055F'' (s059c16253 n) S))
    (hsm : Tendsto (fun n => s059ratio (1 / 2) n (k n) (s059c16253 n)) atTop (𝓝 1)) :
    Modal.Present (1 / 2) frame16253 := by
  have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ k n ∧ 1 ≤ s059c16253 n ∧
      5 / 4 * (1 / 2 : ℝ) ^ s059c16253 n ≤ 1 ∧ 5 / 4 * (1 / 2 : ℝ) ^ k n ≤ 1 ∧
      0 < (((n : ℝ) - k n - s059c16253 n) - 5 / 4 * (((n : ℝ) - k n - s059c16253 n) *
        (1 / 2) ^ s059c16253 n)) * (1 / 2) ^ k n ∧
      s059eps16253 (1 / 2) n (k n) (s059c16253 n) ≤
        8 * s059L n ^ 3 * (2 : ℝ) ^ (-(1 / 8 * s059L n)) + 32 / s059L n := by
    filter_upwards [hk, s059_eventually_L3] with n h1 h2
    obtain ⟨hk1, hkL, hU1, hU2⟩ := h1
    obtain ⟨hn, hL, hL3, -⟩ := h2
    exact ⟨hk1, s059_eps16253_le hn (by linarith) hL3 hk1 hkL hU1 hU2⟩
  refine s059_present_of_W'' (by norm_num) (by norm_num) frame16253
    (fun n x S => s059Good16253 x S) (fun n x S h => s059_mapsOnto_16253 h)
    (fun n S a x => s059Fail16253 (1 / 2) S a x) k s059c16253
    (fun n => 8 * s059L n ^ 3 * (2 : ℝ) ^ (-(1 / 8 * s059L n)) + 32 / s059L n)
    (fun n S a had => s059_dep_FailG S a S had) ?_ ?_ ?_ hpos hsm
  · filter_upwards [hev] with n h x S hSk hF hnf
    refine s059_good_of_not_fail16253 ?_ hF.1 ?_ hnf
    · rw [← Finset.card_pos]; omega
    · rw [← Finset.card_pos, hF.2]; exact h.2.1
  · filter_upwards [hev] with n h S a hSk had hac
    obtain ⟨-, -, hqc, hqk, hμ, hε⟩ := h
    have := s059_pr_failG (p := 1 / 2) (by norm_num) (by norm_num) S a S had
      (by rw [hq, hac]; exact hqc) (by rw [hq, hSk]; exact hqk) (by rw [hq, hSk, hac]; exact hμ)
    rw [hSk, hac, hq] at this
    exact this.trans hε
  · have h1 := (s059_tendsto_pow_two 3 (by norm_num : (0 : ℝ) < 1 / 8)).const_mul 8
    have h2 : Tendsto (fun L : ℝ => 32 / L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have := (h1.add h2).comp s059_tendsto_L
    rw [mul_zero, add_zero] at this
    refine this.congr fun n => ?_
    simp only [Function.comp, mul_assoc]

end Modal.Random
