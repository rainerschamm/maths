import Maths.Random.S114Map

/-!
# S114, part 3: the failure event is unlikely

* `s114e`: the worst failure probability of Lemma 113 at size `n` (`p = 1/2`, `β = 49/200`)
  over all admissible `M, Q, D, ρ`; `s114_e_tendsto`: it tends to `0` (Lemma 113, `s113`).
* `s114_pool_ge`: outside the failure event of Theorem 112, every pool has at least
  `ℓ 2^{-2c}/4` points (a deterministic consequence of the deviation events in `s112Fail`).
* `s114_pr_fail`: `P(Fail) ≤ s112eps + s114e n + n 2^{-2L}`, by the union bound over the three
  parts of `s114Fail`; the second and third by one stage of conditioning each (`s059_stage`):
  on the pools (arrows into `C` and from `C` into the blocks of the points `t` with `c ↛ t`),
  then also on the arrows into the block of `b`.
-/

namespace Modal.Random

open Finset Filter Topology

variable {m n : ℕ}

/-! ## Lemma 113 with a bound that does not depend on the sets -/

/-- The admissible failure probabilities of Lemma 113 at size `n`. -/
def s114Adm (n : ℕ) (r : ℝ) : Prop :=
  ∃ (M Q D : Finset (Fin n)) (ρ : ℕ), Disjoint M Q ∧ (n : ℝ) ^ (151 / 200 : ℝ) ≤ D.card ∧
    (n : ℝ) ^ (151 / 200 : ℝ) ≤ Q.card ∧ coverL (1 / 2) n < n * (1 - 1 / 2 : ℝ) ^ ρ ∧
    (n : ℝ) * (1 - 1 / 2 : ℝ) ^ ρ ≤ coverL (1 / 2) n / (1 - 1 / 2) ∧
    r = prob (1 / 2) (fun E => ¬ s113Event M Q D ρ ⌈2 * coverL (1 / 2) n⌉₊ E)

/-- The worst failure probability of Lemma 113 at size `n`. -/
noncomputable def s114e (n : ℕ) : ℝ := sSup {r | s114Adm n r}

lemma s114_prob_le_one (A : Config n → Prop) : prob (1 / 2) A ≤ 1 := by
  rw [prob_eq_pr]
  have := pr_mono (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (A := fun x : Fin n × Fin n → Bool => A (fun u v => x (u, v))) (B := fun _ => True)
    (fun _ _ => trivial)
  rwa [pr_true] at this

lemma s114_prob_nonneg (A : Config n → Prop) : 0 ≤ prob (1 / 2) A := by
  rw [prob_eq_pr]; exact pr_nonneg (by norm_num) (by norm_num) _

lemma s114_e_ge {r : ℝ} (h : s114Adm n r) : r ≤ s114e n :=
  le_csSup ⟨1, fun r' hr' => by
    obtain ⟨M, Q, D, ρ, -, -, -, -, -, rfl⟩ := hr'
    exact s114_prob_le_one _⟩ h

lemma s114_e_nonneg (n : ℕ) : 0 ≤ s114e n :=
  Real.sSup_nonneg fun r hr => by
    obtain ⟨M, Q, D, ρ, -, -, -, -, -, rfl⟩ := hr
    exact s114_prob_nonneg _

lemma s114_e_tendsto : Tendsto s114e atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun n => lt_of_lt_of_le ha (s114_e_nonneg n),
    fun a ha => ?_⟩
  obtain ⟨N₀, hN₀⟩ := s113 (p := 1 / 2) (β := 49 / 200) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (a / 2) (by linarith)
  filter_upwards [eventually_ge_atTop N₀] with n hn
  have : s114e n ≤ a / 2 := by
    refine Real.sSup_le (fun r hr => ?_) (by linarith)
    obtain ⟨M, Q, D, ρ, hMQ, hD, hQ, h1, h2, rfl⟩ := hr
    have e : (1 - 49 / 200 : ℝ) = 151 / 200 := by norm_num
    exact hN₀ n hn M Q D ρ hMQ (by rw [e]; exact hD) (by rw [e]; exact hQ) h1 h2
  linarith

/-! ## The pools are large -/

variable {P : S114D m}

set_option maxHeartbeats 1000000 in
-- chains of real inequalities
/-- Outside the failure event of Theorem 112, every pool has at least `ℓ t²/4` points. -/
lemma s114_pool_ge {w : ℕ} {S C : Finset (Fin n)} {x : Fin n × Fin n → Bool} {ℓ : ℝ}
    (h : ¬ s112Fail P.toP w S C x) (hc : 1 ≤ C.card) (hℓ : 0 < ℓ)
    (hRt : ∀ τ ∈ s112T' P.toP, ℓ ≤ (s112R w S C τ).card) :
    ∀ τ ∈ s112T' P.toP, ℓ * ((1 - 1 / 2 : ℝ) ^ C.card) ^ 2 / 4 ≤
      (s114pool P w S C x τ).card := by
  intro τ hτ
  set t : ℝ := (1 - 1 / 2 : ℝ) ^ C.card with htdef
  have ht0 : 0 < t := by positivity
  have ht2 : t ≤ 1 / 2 := by
    rw [htdef]; calc (1 - 1 / 2 : ℝ) ^ C.card ≤ (1 - 1 / 2) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hc
      _ = 1 / 2 := by norm_num
  unfold s112Fail at h
  simp only [not_or] at h
  obtain ⟨-, hdev, -, hF1⟩ := h
  have hSz : s112Sz (s112R w S C τ) (s055Qa S C x) t :=
    s112_Sz_of (s112_R_sub τ) fun h' => hdev ⟨τ, hτ, h'⟩
  have hb := s112_base_ge (P := P.toP) (z := s055Qa S C x) ht0.le ht2 hℓ.le τ (hRt τ hτ) hSz
  unfold s112F1 at hF1
  simp only [not_or] at hF1
  obtain ⟨-, -, hEC, -, -⟩ := hF1
  unfold s114pool
  by_cases hf : P.toP.fc τ = true
  · rw [s112_pool_true hf]
    have : ℓ * t ^ 2 / 4 ≤ ℓ * t / 2 := by
      have : ℓ * t * t ≤ ℓ * t * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    linarith
  · simp only [Bool.not_eq_true] at hf
    rw [s112_pool_filter hf]
    have hn : ¬ (1 / 2 * ((s112base P.toP w S C (s055Qa S C x) τ).card * t) ≤
        |(((s112base P.toP w S C (s055Qa S C x) τ).filter
          fun v => ∀ u ∈ C, x (u, v) = false).card : ℝ) -
          (s112base P.toP w S C (s055Qa S C x) τ).card * t|) := fun h' =>
      hEC ⟨τ, mem_filter.2 ⟨hτ, hf⟩, h'⟩
    have := (s059_dev_le hn).1
    have h3 := mul_le_mul_of_nonneg_right hb ht0.le
    nlinarith

/-! ## The failure event -/

set_option maxHeartbeats 1000000 in
-- the union bound over the three parts
/-- **The failure event is unlikely.** -/
theorem s114_pr_fail (hab : P.a ≠ P.b) {w ρ τ : ℕ} (S C : Finset (Fin n)) {ℓ ℓ0 : ℝ}
    (hℓ : 0 < ℓ) (hℓ0 : 0 < ℓ0) (hc : 1 ≤ C.card) (hk : 1 ≤ S.card)
    (hRt : ∀ τ ∈ s112T' P.toP, ℓ ≤ (s112R w S C τ).card) (hR0 : ℓ0 ≤ (s112R0 m w S C).card)
    (hρ1 : coverL (1 / 2) n < n * (1 - 1 / 2 : ℝ) ^ ρ)
    (hρ2 : (n : ℝ) * (1 - 1 / 2 : ℝ) ^ ρ ≤ coverL (1 / 2) n / (1 - 1 / 2))
    (hτ : τ = ⌈2 * coverL (1 / 2) n⌉₊) :
    pr (1 / 2) (s114Fail P w S C ρ τ) ≤
      s112eps n m S.card C.card ℓ ℓ0 + s114e n + n * (1 / 2 : ℝ) ^ (2 * s059L n) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have b1 := s112_pr_fail (P := P.toP) (w := w) S C hℓ hℓ0 hc hk hRt hR0
  -- part 2: Lemma 113
  have b2 : pr (1 / 2) (fun x => s114G2 P w S C (s114g2 P w S C x) ∧
      s114F2 P C ρ τ (s114g2 P w S C x) x) ≤ s114e n := by
    refine s059_stage hp hp1 (K := s114K2 P w S C) (s114g2 P w S C)
      (fun x y h => s114_dep_g2 h) (s114G2 P w S C) (s114F2 P C ρ τ) ?_
      (s114_e_nonneg n) ?_
    · intro v hv x y h
      unfold s114F2
      refine not_congr (exists_congr fun R => s114_good_congr fun u u' hu hu' => h (u, u') ?_)
      have hu'b : u' ∈ s112R w S C P.b := hv.2.2.2 hu'
      rintro (h1 | ⟨h1, t, ht, h2⟩)
      · exact s114_R_notC hu'b h1
      · have htb : t = P.b := by
          by_contra hne
          exact Finset.disjoint_left.1 (s114_R_disj hne) h2 hu'b
        subst htb
        rcases hu with hM | hQ
        · unfold s114M at hM
          simp only [ht, Bool.false_eq_true, ↓reduceIte] at hM
          exact mem_compl.1 hM (mem_union_right _ h1)
        · exact s114_R_notC (hv.2.2.1 hQ) h1
    · intro v hv
      have e : s114F2 P C ρ τ v = fun x : Fin n × Fin n → Bool =>
          ¬ s113Event (s114M P C v.1) v.1 v.2 ρ τ (fun u u' => x (u, u')) := rfl
      rw [e]
      refine le_trans (le_of_eq (prob_eq_pr (p := 1 / 2)
        (fun E => ¬ s113Event (s114M P C v.1) v.1 v.2 ρ τ E)).symm) ?_
      refine s114_e_ge ⟨s114M P C v.1, v.1, v.2, ρ, ?_, hv.2.1, hv.1, hρ1, hρ2, by rw [hτ]⟩
      unfold s114M
      split_ifs
      · exact disjoint_compl_left
      · exact Finset.disjoint_left.2 fun u hu hQ => mem_compl.1 hu (mem_union_left _ hQ)
  -- part 3: the arrows into `P_a`
  have b3 : pr (1 / 2) (fun x => s114G3 P w S C (s114Pa P w S C ρ τ x) ∧
      s114F3 P C (s114Pa P w S C ρ τ x) x) ≤ n * (1 / 2 : ℝ) ^ (2 * s059L n) := by
    refine s059_stage hp hp1 (K := s114K3 P w S C) (s114Pa P w S C ρ τ)
      (fun x y h => s114_dep_Pa h) (s114G3 P w S C) (s114F3 P C) ?_ (by positivity) ?_
    · intro v hv
      refine (s059_dep_exNoSee _ v).mono ?_
      rintro ⟨u, u'⟩ ⟨hu, hu'⟩ hK
      have hu'a : u' ∈ s112R w S C P.a := hv.2 hu'
      rcases hK with (h1 | ⟨h1, t, ht, h2⟩) | h1
      · exact s114_R_notC hu'a h1
      · have hta : t = P.a := by
          by_contra hne
          exact Finset.disjoint_left.1 (s114_R_disj hne) h2 hu'a
        subst hta
        simp only [ht, Bool.false_eq_true, ↓reduceIte, mem_compl] at hu
        exact hu h1
      · exact Finset.disjoint_left.1 (s114_R_disj hab) hu'a h1
    · intro v hv
      exact s112_pr_noSee _ _ hv.1
  have o1 := pr_or_le hp hp1 (s112Fail P.toP w S C)
    (fun x => (s114G2 P w S C (s114g2 P w S C x) ∧ s114F2 P C ρ τ (s114g2 P w S C x) x) ∨
      (s114G3 P w S C (s114Pa P w S C ρ τ x) ∧ s114F3 P C (s114Pa P w S C ρ τ x) x))
  have o2 := pr_or_le hp hp1
    (fun x => s114G2 P w S C (s114g2 P w S C x) ∧ s114F2 P C ρ τ (s114g2 P w S C x) x)
    (fun x => s114G3 P w S C (s114Pa P w S C ρ τ x) ∧ s114F3 P C (s114Pa P w S C ρ τ x) x)
  unfold s114Fail
  linarith

end Modal.Random
