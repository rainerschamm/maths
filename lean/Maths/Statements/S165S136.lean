import Maths.Statements.S165Gen
import Maths.Statements.S136

/-!
# S165 (Corollary 165 = Corollary 7.48), the row 136 (class S)

**Statement (this row).** Let `p = 1/2` and `r ≥ 0`. Class 20971231 (Theorem 136, a bipartite
path) with `r` further complete points is present.

**Proof (the book's route, class S).** The partition of the Lean proof (`s136_map`) has the
five clusters `ω 0, …, ω 4` of `k = ⌊L⌋` points each and the rest central, so its non-central
points lie in `U`, `|U| = 5k ≤ 5L`. The second moment of the Lean proof (`s136_present`) is
rerun with the target `ℱ^{+r}` and the event `s165Ev r` added, and Lemma 81
(`s165_plus_det`) gives the `ℱ^{+r}`-partition, since `5L ≤ n/(4(r+1))` eventually.

* `s165_136_map`: `s136_map` with the map exposed (a copy of its proof).
* `S165_136`.

**Not formalised.** Nothing of this row beyond class 20971231 of the Lean Theorem 136.

Verified (AI session, 26 December 2026), not reviewed by a person.
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

theorem s165_136_map {k M : ℕ} {ω : Fin 5 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s136s k))
    (hk : 1 ≤ k) (hM : 5 * k < M) {x : Fin n × Fin n → Bool} (hG : s136Good ω x)
    (hE : s064Ev M x) :
    ∃ f : Fin n → Option (Fin 5), Function.Surjective f ∧
      IsPMorphism (fun u v : Fin n => x (u, v) = true) (s017codeFrame 5 20971231) f ∧
      ∀ z, f z ≠ none → z ∈ s062U ω := by
  classical
  have hc := (s062_mem_cfg.1 hω).1
  have hX : ∀ i j, i ≠ j → Disjoint (ω i) (ω j) := (s062_mem_cfg.1 hω).2
  have hU : (s062U ω).card < M := by
    rw [s062_card_U hω]; simp [s136s]; omega
  -- every point has a successor outside the configuration
  have hout : ∀ u, ∃ z, z ∉ s062U ω ∧ x (u, z) = true := by
    intro u
    obtain ⟨z, hz, hzU⟩ := s064_exists_out (hE u u).1 hU
    simp only [mem_filter, mem_univ, true_and] at hz
    exact ⟨z, hzU, hz.2.1⟩
  have hne : ∀ i, (ω i).Nonempty := fun i => Finset.card_pos.1 (by rw [hc i]; simp [s136s]; omega)
  have hpt : Nonempty (Fin n) := ⟨(hne 0).choose⟩
  have hA : ∃ v, ∀ i, v ∉ ω i := by
    obtain ⟨z, hz, -⟩ := hout hpt.some
    exact ⟨z, fun i hi => hz (s062_mem_U.2 ⟨i, hi⟩)⟩
  have e : ∀ v i, s059toF ω v = some i ↔ v ∈ ω i := s059toF_eq_some hX
  have en : ∀ v, s059toF ω v = none ↔ ∀ i, v ∉ ω i := s059toF_eq_none hX
  refine (fun h => ⟨s059toF ω, h.1, h.2, fun z hz =>
    s165_toF_noncentral ω (mem_filter.2 ⟨mem_univ _, hz⟩)⟩)
    (s165_pm_toF _ x ω hX hne hA ?_ ?_)
  · intro u v h
    obtain ⟨e', h1, h2⟩ := (s136_frame_P _ _).1 h
    rw [e] at h1 h2
    exact hG.1 _ (s136_mem_forb.2 ⟨e', h1, h2⟩)
  · intro u t ht
    rcases t with _ | i
    · obtain ⟨z, hz, hx⟩ := hout u
      exact ⟨z, (en z).2 fun i hi => hz (s062_mem_U.2 ⟨i, hi⟩), hx⟩
    · have huN : u ∉ s136N ω i := by
        intro h
        obtain ⟨e', he, hu⟩ := s136_mem_N.1 h
        have h1 : s059toF ω u = some (s136P e').1 := (e u _).2 hu
        rw [h1, ← he] at ht
        exact ((s136_frame_P _ _).2 ⟨e', rfl, rfl⟩) ht
      obtain ⟨⟨a, b⟩, hi, hx⟩ := hG.2 (u, i) (s136_mem_J.2 huN)
      obtain ⟨rfl, hb⟩ := s136_mem_H.1 hi
      exact ⟨b, (e b i).2 hb, hx⟩

open Filter Topology

theorem S165_136 (r : ℕ) :
    Modal.Present (1 / 2) (Modal.s081Plus (s017codeFrame 5 20971231) r) := by
  have hι := s136_ι_tendsto
  have hπv : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s136D n (s136k n)).s,
      (1 - 1 / 2 : ℝ) ^ (4 * s136k n ^ 2) * s136ι n *
        s062e0 (1 - 1 / 2) (s136D n (s136k n)).s (s136D n (s136k n)).rq ^
          (n - ∑ a, (s136D n (s136k n)).s a) ≤ pr (1 / 2) ((s136D n (s136k n)).Good ω) := by
    filter_upwards [s136_sizes] with n hz ω hω
    obtain ⟨hL, hn, hnL, -, -, -, h2⟩ := hz
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hx : 2 / (n : ℝ) ≤ 1 := by rw [div_le_one hn0]; nlinarith
    exact s136_pr_ge hω h2 (by positivity) hx
  refine s123_present_half (m := 5) (R := 5) (Modal.s081Plus (s017codeFrame 5 20971231) r)
    (fun n => s136D n (s136k n)) (c := 4 / 5) (by norm_num) (by norm_num)
    (fun n x => s064Ev (s136M n) x ∧ s165Ev r n x) (fun n => 4 * s136k n ^ 2) s136ι (fun _ => 0)
    (fun _ _ _ => True) (K := 6) (by norm_num)
    (Eventually.of_forall fun n => s136_valid n _)
    (Eventually.of_forall fun n ω hω => s136_card_A hω)
    (hι.eventually (lt_mem_nhds one_pos)) hι hπv ?_ ?_ ?_
    (Eventually.of_forall fun _ => le_refl _) ?_ ?_ ?_ ?_ (s165_notEv_and s136_ev_tendsto r)
  · -- `∑ s ≤ K L`
    filter_upwards [s136_sizes] with n hz
    obtain ⟨hL, -, -, -, hkL, -⟩ := hz
    change ((∑ a, s136s (s136k n) a : ℕ) : ℝ) ≤ 6 * s059L n
    rw [s136_sum]; push_cast; linarith
  · -- `2^{-k} ≤ K L / n`
    filter_upwards [s136_sizes] with n hz r
    obtain ⟨hL, hn, -, -, -, -, h2⟩ := hz
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    change (1 - 1 / 2 : ℝ) ^ s136k n ≤ 6 * s059L n / n
    refine h2.trans ?_
    rw [div_le_div_iff_of_pos_right hn0]; linarith
  · -- every pair is far
    filter_upwards [s136_sizes] with n hz ω hω ω' hω' _hf
    obtain ⟨-, -, -, -, hkL, -⟩ := hz
    exact s136_Lam (k := s136k n) (by linarith) hω hω'
  · -- no close pairs
    refine Eventually.of_forall fun n ω hω => ?_
    rw [Finset.filter_false_of_mem (fun _ _ => not_not.2 trivial), Finset.sum_empty, mul_zero]
  · -- `E_low > 0`
    filter_upwards [s136_sizes] with n hz
    obtain ⟨hL, hn, hnL, hk1, hkL, -, h2⟩ := hz
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    unfold s062Elow
    have hcard : (0 : ℝ) < ((s062Cfg n (s136D n (s136k n)).s).card : ℝ) := by
      refine lt_of_lt_of_le ?_ (s062_card_cfg_ge (s136D n (s136k n)).s hn)
      have hkn : s136k n ≤ n := by
        have : (s136k n : ℝ) ≤ n := by nlinarith
        exact_mod_cast this
      have hp : 0 < ∏ a, (n.choose ((s136D n (s136k n)).s a) : ℝ) :=
        Finset.prod_pos fun a _ => by
          change (0 : ℝ) < (n.choose (s136k n) : ℝ)
          exact_mod_cast Nat.choose_pos hkn
      have hsq : (∑ a, ((s136D n (s136k n)).s a : ℝ)) ^ 2 / n < 1 := by
        change (∑ a : Fin 5, ((s136k n : ℕ) : ℝ)) ^ 2 / n < 1
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, div_lt_one hn0]
        simp only [nsmul_eq_mul]; push_cast
        nlinarith
      exact mul_pos hp (by linarith)
    have hι0 : 0 < s136ι n := by
      unfold s136ι
      have : 2 / (n : ℝ) < 1 := by rw [div_lt_one hn0]; nlinarith
      exact pow_pos (by linarith) _
    have he0 : 0 < s062e0 (1 - 1 / 2) (s136D n (s136k n)).s (s136D n (s136k n)).rq := by
      unfold s062e0
      refine Finset.prod_pos fun r _ => ?_
      change 0 < 1 - (1 - 1 / 2 : ℝ) ^ s136k n
      have : (1 - 1 / 2 : ℝ) ^ s136k n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
      linarith
    positivity
  · simp only [zero_div]; exact tendsto_const_nhds
  · -- the partition of `ℱ^{+r}` (Lemma 81: the non-central points lie in `U`, `|U| = 5k`)
    filter_upwards [s136_sizes, s165_L_pow_le 1 5 (s165κ_pos r)] with n hz hL
    obtain ⟨-, -, -, hk1, -⟩ := hz
    intro x ω hω hG hEv
    obtain ⟨f, hs, hf, hW⟩ := s165_136_map (k := s136k n) hω hk1
      (show 5 * s136k n < s136M n by unfold s136M; omega) hG hEv.1
    refine s165_plus_det (s017codeFrame_central 5 20971231) hEv.2 f hs hf _ hW ?_
    rw [s062_card_U hω]
    change ((∑ a : Fin 5, s136s (s136k n) a : ℕ) : ℝ) ≤ _
    rw [s136_sum]
    have hk : (s136k n : ℝ) ≤ s059L n := by
      unfold s136k
      exact Nat.floor_le (s165_L_nonneg n)
    simp only [pow_one] at hL
    push_cast
    linarith

end Modal.Random
