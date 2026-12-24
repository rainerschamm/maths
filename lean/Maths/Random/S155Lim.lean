import Maths.Random.S155Close
import Maths.Random.S155Frame
import Maths.Random.S153Map
import Maths.Random.S158Lim

/-!
# S155, part 8: Theorem 155 at `p = 1/2`

`s155_present`: the frame `s017codeFrame 5 20904703` is present. The second moment of the
number of good configurations `ω = (Q, R, T, D)` (good: `G_κ ∧ Q`, `Q` the event of
Lemma 154 for `D` with `O` the points outside the core) is the generic `s123_present_half`
with `c = 39/40` and the data `s155Dn`; a good configuration, a subset `V` from `Q` and the
global event `s064Ev (t + x + 1)` give a partition (`s155_partition`).
-/

namespace Modal.Random

open Finset Filter Topology

/-- **The partition** for a good configuration and the global event. -/
lemma s155_map : ∀ᶠ n : ℕ in atTop, ∀ x, ∀ ω ∈ s062Cfg n (s155Dn n).s,
    (s155Dn n).Good ω x → s064Ev (s155t n + s154x n + 1) x →
      Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) (s017codeFrame 5 20904703) := by
  filter_upwards [s155_facts, s154_facts] with n hs hf
  obtain ⟨⟨k1, -⟩, ⟨c1, -⟩, ⟨b1, -⟩, -, -, ⟨m1, -⟩, -⟩ := hs
  obtain ⟨-, hL, -, -, -, -, -, -, -, -, -, hxL, -, -, v1, -⟩ := hf
  intro x ω hω hG hE
  have hω4 : ω ∈ s062Cfg n ![s062k30639 n, s062c30639 n, s155b n, s154m n] := hω
  obtain ⟨c0', c1', c2', c3', -⟩ := s062_cfg4 hω4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at c0' c1' c2' c3'
  have hm1 : 1 ≤ s154m n := by
    have : (1 : ℝ) ≤ s154m n := by linarith
    exact_mod_cast this
  have hne : ∀ i, (ω i).Nonempty := by
    have h0 : (ω 0).Nonempty := Finset.card_pos.1 (by rw [c0']; omega)
    have h1 : (ω 1).Nonempty := Finset.card_pos.1 (by rw [c1']; omega)
    have h2 : (ω 2).Nonempty := Finset.card_pos.1 (by rw [c2']; omega)
    have h3 : (ω 3).Nonempty := Finset.card_pos.1 (by rw [c3']; omega)
    intro i; fin_cases i
    exacts [h0, h1, h2, h3]
  obtain ⟨hG1, V, hV, hH⟩ := hG
  obtain ⟨hVD, hVc⟩ := mem_powersetCard.1 hV
  have hx1 : 1 ≤ s154x n := by
    have : (1 : ℝ) ≤ s154x n := by linarith
    exact_mod_cast this
  have hXc := hH.2.1
  refine s155_partition hω hne hG1 hVD (Finset.card_pos.1 (by omega)) hH
    (Finset.card_pos.1 (by omega)) fun u => ?_
  have hZ : (s062U ω ∪ s154X V (univ \ s062U ω) x).card < s155t n + s154x n + 1 := by
    have h := card_union_le (s062U ω) (s154X V (univ \ s062U ω) x)
    rw [s062_card_U hω, s155_sum_s, hXc] at h
    omega
  obtain ⟨w, hx, hw⟩ := s158_central hE hZ u
  exact ⟨w, hx, hw⟩

/-- **Theorem 155**: class 20904703 is present at `p = 1/2`. -/
theorem s155_present : Modal.Present (1 / 2) (s017codeFrame 5 20904703) := by
  refine s123_present_half (m := 4) (R := 4) (s017codeFrame 5 20904703) s155Dn
    (c := 39 / 40) (by norm_num) (by norm_num)
    (fun n x => s064Ev (s155t n + s154x n + 1) x)
    s155αn s155ι s155Cl (fun n => s079far (s062j30639 n)) (K := 5) (by norm_num)
    (Eventually.of_forall fun n => s155_valid _ _ _ _ _ _ _) ?_
    (s155_ι_half.mono fun n h => by linarith) s155_ι_tendsto s155_pi ?_ ?_ s155_Lam
    ?_ s155_close ?_ s155_ClE s155_map ?_
  · exact Eventually.of_forall fun n ω hω => s131_card_A false true hω
  · filter_upwards [s155_facts, s154_facts] with n hs hf
    obtain ⟨-, -, -, -, -, -, ht, -⟩ := hs
    rw [s155_sum_s]
    linarith [hf.2.1]
  · filter_upwards [s155_eps, eventually_ge_atTop 1] with n hε hn r
    refine (hε r).trans ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have : 0 ≤ s059L n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
    exact div_le_div_of_nonneg_right (by linarith) hn0.le
  · filter_upwards [s155_Cl_le] with n h; exact h.1
  · filter_upwards [s155_Elow_ge] with n h
    exact lt_of_lt_of_le (Real.exp_pos _) h
  · refine s153_pr_notEv_tendsto (fun n => s155t n + s154x n + 1) ?_
    filter_upwards [s155_facts] with n hs
    obtain ⟨-, -, -, -, -, -, -, -, h6, -⟩ := hs
    exact_mod_cast h6

end Modal.Random
