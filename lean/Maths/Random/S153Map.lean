import Maths.Random.S153Close
import Maths.Random.S064Part

/-!
# S153, part 4: the frames, the event `E` and the partition (Lemma 38)

Theorem 153 (monograph Theorem A.31). The roles of the five non-central points are
`s, c₁, c₂, v₁, v₂ = 0, …, 4`; the absent arrows among them are exactly `s ↛ s`, `c₁ ↛ s`,
`c₂ ↛ s`, `c₁ ↛ v₁`, `c₂ ↛ v₂` (`s153Abs`, the forbidden pairs of Lemma 152), all other arrows
(loops included) are present (`S153Hyp inv RF`: the point `a` has role `inv a`).

* `s153_map`: on the event `s064Ev (t + 1)` (every point has more than `t = |U|` successors,
  among others), a good configuration gives a partition with clusters `S, C₁, C₂, V₁, V₂` and
  the central cluster `O`, the complement of `U` (Lemma 38, `s059_mapsOnto_toF`). The loops
  at `c₁` come from the prescribed loops at `C₁`; the points of `C₂` (no loops) reach `C₂`
  by their requirement (d2).
* `s153_notEv_tendsto`: `Pr(¬ E) → 0` for `M ≤ 6 L` (the proof of `s064_notEv_tendsto` with
  `6 L` for `4 L`).
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045 Modal.PatSM

variable {n : ℕ}

/-- The absent arrows among the roles `s, c₁, c₂, v₁, v₂ = 0, …, 4`. -/
def s153Abs : List (Fin 5 × Fin 5) := [(0, 0), (1, 0), (2, 0), (1, 3), (2, 4)]

/-- **The hypotheses**: the frame of Theorem 153, its point `a` in role `inv a`. -/
structure S153Hyp (inv : Fin 5 → Fin 5) (RF : Option (Fin 5) → Option (Fin 5) → Prop) :
    Prop where
  cen_out : ∀ a, RF none a
  cen_in : ∀ a, RF a none
  inv_inj : Function.Injective inv
  arr : ∀ a b : Fin 5, RF (some a) (some b) ↔ (inv a, inv b) ∉ s153Abs

lemma s153_abs_forb : ∀ p q : Fin 5, (p, q) ∈ s153Abs → ∃ e, s152P e = (p, q) := by decide

lemma s153_abs_req : ∀ c b : Fin 5, (c, b) ∉ s153Abs →
    (c = 1 ∧ b = 1) ∨ ∃ r, s153Rq r = (b, true) ∧ r ∈ s153ReqIn c := by decide

lemma s153_req_rq : ∀ b : Fin 5, ∃ r, s153Rq r = (b, true) := by decide

/-- **A good configuration gives a partition** (Lemma 38). -/
theorem s153_map {inv : Fin 5 → Fin 5} {RF : Option (Fin 5) → Option (Fin 5) → Prop}
    (H : S153Hyp inv RF) {k a m : ℕ} (hk : 1 ≤ k) (ha : 1 ≤ a) (hm : 1 ≤ m)
    {x : Fin n × Fin n → Bool} {ω : Fin 5 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s153S k a m)) (hG : s153Good ω x)
    (hE : s064Ev (k + 2 * a + 2 * m + 1) x) :
    Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RF := by
  classical
  have hdis : ∀ i j : Fin 5, i ≠ j → Disjoint (ω i) (ω j) := (s062_mem_cfg.1 hω).2
  set X' : Fin 5 → Finset (Fin n) := fun b => ω (inv b) with hX'
  have hX'd : ∀ i j, i ≠ j → Disjoint (X' i) (X' j) := fun i j h =>
    hdis _ _ fun h' => h (H.inv_inj h')
  have hmem : ∀ u (i : Fin 5), s059toF X' u = some i ↔ u ∈ X' i := fun u i =>
    s059toF_eq_some hX'd u i
  have hne : ∀ b, (ω b).Nonempty := by
    intro b
    rw [← Finset.card_pos, s153_card hω b]
    fin_cases b <;> simp [s153S] <;> omega
  -- a successor outside `U`
  have succA : ∀ u, ∃ v, v ∉ s062U ω ∧ x (u, v) = true := by
    intro u
    have h1 := (hE u u).1
    have hU : (s062U ω).card < k + 2 * a + 2 * m + 1 := by rw [s153_card_U hω]; omega
    obtain ⟨z, hz, hzU⟩ := s064_exists_out h1 hU
    exact ⟨z, hzU, (mem_filter.1 hz).2.2.1⟩
  have hout : ∀ v, v ∉ s062U ω → ∀ i, v ∉ X' i := fun v hv i h => hv (s062_sub_U ω _ h)
  -- the required arrows are present
  have hyes : ∀ u (b : Fin 5), (∀ c, u ∈ ω c → (c, b) ∉ s153Abs) →
      ∃ w ∈ ω b, x (u, w) = true := by
    intro u b hb
    by_cases hu : u ∈ s062U ω
    · obtain ⟨c, hc⟩ := s062_mem_U.1 hu
      rcases s153_abs_req c b (hb c hc) with ⟨rfl, rfl⟩ | ⟨r, hr, hrc⟩
      · exact ⟨u, hc, s153_loop1 hG hc⟩
      · obtain ⟨w, hw, -, hx⟩ := s153_to hG hr (Or.inl ⟨c, hc, hrc⟩)
        exact ⟨w, hw, hx⟩
    · obtain ⟨r, hr⟩ := s153_req_rq b
      obtain ⟨w, hw, -, hx⟩ := s153_to hG hr (Or.inr hu)
      exact ⟨w, hw, hx⟩
  have habs : ∀ a b : Fin 5, ¬ RF (some a) (some b) ↔ (inv a, inv b) ∈ s153Abs :=
    fun a b => by rw [H.arr, not_not]
  obtain ⟨s0, -⟩ := hne 0
  obtain ⟨v0, hv0, -⟩ := succA s0
  refine s059_mapsOnto_toF RF x X' hX'd (fun i => hne _) ⟨v0, hout v0 hv0⟩ ?_ ?_
  · intro u v hno'
    rcases hu : s059toF X' u with _ | a
    · rw [hu] at hno'; exact absurd (H.cen_out _) hno'
    rcases hv : s059toF X' v with _ | b
    · rw [hv] at hno'; exact absurd (H.cen_in _) hno'
    rw [hu, hv, habs] at hno'
    obtain ⟨e, he⟩ := s153_abs_forb _ _ hno'
    have hu' : u ∈ ω (s152P e).1 := by rw [he]; exact (hmem u a).1 hu
    have hv' : v ∈ ω (s152P e).2 := by rw [he]; exact (hmem v b).1 hv
    exact s153_forb hω hG e hu' hv'
  · intro u t ht
    rcases t with _ | j
    · obtain ⟨v, hv, hx⟩ := succA u
      exact ⟨v, s059toF_none (hout v hv), hx⟩
    have hj : ∀ c : Fin 5, u ∈ ω c → (c, inv j) ∉ s153Abs := by
      intro c huc hcj
      obtain ⟨b, hb⟩ : ∃ b, inv b = c := Finite.surjective_of_injective H.inv_inj c
      have hub : s059toF X' u = some b := (hmem u b).2 (by simp only [hX', hb]; exact huc)
      rw [hub, ← not_not (a := RF (some b) (some j)), habs, hb] at ht
      exact ht hcj
    obtain ⟨w, hw, hx⟩ := hyes u (inv j) hj
    exact ⟨w, (hmem w j).2 hw, hx⟩

/-- `2 n² n^M (3/4)^{n-2-M} → 0` when `M ≤ 6 log₂ n` (as `s064_notEv_tendsto`). -/
theorem s153_notEv_tendsto (M : ℕ → ℕ) (hM : ∀ᶠ n : ℕ in atTop, (M n : ℝ) ≤ 6 * s059L n) :
    Tendsto (fun n : ℕ => 2 * (n : ℝ) ^ 2 * ((n : ℝ) ^ M n * (3 / 4 : ℝ) ^ (n - 2 - M n)))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => 2 * Real.exp (-((n : ℝ) / 8))) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => -((n : ℝ) / 8)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp
        ((tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num))
    simpa using (Real.tendsto_exp_atBot.comp this).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => by positivity) ?_
  have e1 := s062_ev_small 2 (b := 1) one_pos 64 (c := 1 / 2) (by norm_num)
  filter_upwards [hM, e1, s059_tendsto_L.eventually_ge_atTop 8, eventually_ge_atTop 1]
    with n hMn h1 hL hn
  set L := s059L n with hL'
  have hnL : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h64 : 64 * L ^ 2 ≤ (n : ℝ) / 2 := by
    have hinv : (2 : ℝ) ^ (-L) = (n : ℝ)⁻¹ := by rw [hL']; exact (s062_inv_n hn).symm
    simp only [one_mul] at h1
    rw [hinv] at h1
    have : 64 * (L ^ 2 * (n : ℝ)⁻¹) * n ≤ 1 / 2 * n := mul_le_mul_of_nonneg_right h1 hn0.le
    rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hn0.ne', mul_one] at this
    linarith
  have hpow : (n : ℝ) ^ 2 * (n : ℝ) ^ M n ≤ Real.exp ((M n + 2) * L) := by
    rw [← pow_add, hnL, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.2 ?_
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have : (0 : ℝ) ≤ L * ((2 + M n : ℕ) : ℝ) := by positivity
    have h' := mul_le_mul_of_nonneg_right hl2 this
    push_cast at h' ⊢
    linarith
  have h34 : (3 / 4 : ℝ) ^ (n - 2 - M n) ≤ Real.exp (-(((n - 2 - M n : ℕ) : ℝ) / 4)) := by
    have : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4)) := by
      have := Real.add_one_le_exp (-(1 / 4 : ℝ)); linarith
    calc (3 / 4 : ℝ) ^ (n - 2 - M n) ≤ Real.exp (-(1 / 4)) ^ (n - 2 - M n) :=
          pow_le_pow_left₀ (by norm_num) this _
      _ = _ := by rw [← Real.exp_natCast_mul]; ring_nf
  have hj : (n : ℝ) - 2 - M n ≤ ((n - 2 - M n : ℕ) : ℝ) := by
    have : ((n - 2 - M n : ℕ) : ℝ) ≥ (n : ℝ) - 2 - M n := by
      rcases le_or_gt (2 + M n) n with h | h
      · rw [show n - 2 - M n = n - (2 + M n) by omega, Nat.cast_sub h]; push_cast; linarith
      · have : ((2 + M n : ℕ) : ℝ) > n := by exact_mod_cast h
        push_cast at this
        have : (0 : ℝ) ≤ ((n - 2 - M n : ℕ) : ℝ) := by positivity
        linarith
    linarith
  calc 2 * (n : ℝ) ^ 2 * ((n : ℝ) ^ M n * (3 / 4 : ℝ) ^ (n - 2 - M n))
      = 2 * ((n : ℝ) ^ 2 * (n : ℝ) ^ M n) * (3 / 4 : ℝ) ^ (n - 2 - M n) := by ring
    _ ≤ 2 * Real.exp ((M n + 2) * L) * Real.exp (-(((n - 2 - M n : ℕ) : ℝ) / 4)) := by
        gcongr
    _ = 2 * Real.exp ((M n + 2) * L - ((n - 2 - M n : ℕ) : ℝ) / 4) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ 2 * Real.exp (-((n : ℝ) / 8)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
        have hL0 : 0 ≤ L := by linarith
        have hM0 : (0 : ℝ) ≤ M n := Nat.cast_nonneg _
        have k1 : (M n : ℝ) * L ≤ 6 * L * L := mul_le_mul_of_nonneg_right hMn hL0
        nlinarith

/-- **`Pr(¬ E) → 0`** for `M ≤ 6 L`. -/
theorem s153_pr_notEv_tendsto (M : ℕ → ℕ) (hM : ∀ᶠ n : ℕ in atTop, (M n : ℝ) ≤ 6 * s059L n) :
    Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ s064Ev (M n) x)) atTop
      (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (s153_notEv_tendsto M hM)
    (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact s064_pr_not_Ev hn (M n)

end Modal.Random
