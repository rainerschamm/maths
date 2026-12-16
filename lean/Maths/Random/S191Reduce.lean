import Maths.Random.S191Scheme

/-!
# S191, part 2: presence from the second moment of the number of good configurations

`s191D n`: the configurations of a scheme with a pair root as an `S062Data` (sizes `k n`, the
event `Closed ∧ G_ω`); `s062W (s191D …)` counts the good configurations. By Lemma A(a)
(`s191_unique`) a good root has exactly one good configuration, so this is the book's `W`, the
number of good roots (`s191_W_eq_roots` is not stated; the bound below needs only the count).

`s191_present_of_ratio`: if all cluster sizes are at least `1` and their sum at most `8L`, and
`E[W²]/E[W]² → 1`, then the frame is present at `p = 1/2` (Lemma A(b) and the event that every
point has a successor outside every set of `t ≤ 8L` points).
-/

namespace Modal.Random

open Finset Filter Topology

variable {m : ℕ}

/-- The configurations of the scheme, as an `S062Data` (no outside requirements are listed:
only the event and the sizes are used here). -/
def s191Data (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (S : S191Scheme m) (n : ℕ) (k : Fin m → ℕ) : S062Data n m 0 where
  s := k
  a0 := S.s1
  rq := Fin.elim0
  A := fun _ => ∅
  Good := fun ω x => s191Closed S ω x ∧ s191Good RF S ω x

/-- A good configuration gives a partition once every point has a successor outside every set of
`∑ k` points. -/
theorem s191_map {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF]
    {S : S191Scheme m} (hcen : Modal.IsCentral RF none) {n : ℕ} {k : Fin m → ℕ}
    (hk : ∀ a, 1 ≤ k a) (ht : ∑ a, k a ≤ n) (x : Fin n × Fin n → Bool)
    {ω : Fin m → Finset (Fin n)} (hω : ω ∈ s062Cfg n k)
    (hG : (s191Data RF S n k).Good ω x) (hD : Modal.S045.Deg (∑ a, k a) x) :
    Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RF := by
  obtain ⟨hc, hd⟩ := s062_mem_cfg.1 hω
  have hne : ∀ i, (ω i).Nonempty := fun i => Finset.card_pos.1 (by rw [hc i]; exact hk i)
  have hO := s059_out_of_deg ht hD (s062U ω) (by rw [s062_card_U hω])
  refine s191_partition hcen hd hne hG.1 hG.2 (fun u => ?_) ⟨(hne S.s1).choose⟩
  obtain ⟨v, hv, hx⟩ := hO u
  exact ⟨v, fun i hi => hv (s062_sub_U ω i hi), hx⟩

/-- **Presence from the second moment** (the reduction of Theorem 191 to `E[W²]/E[W]² → 1`). -/
theorem s191_present_of_ratio {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF]
    {S : S191Scheme m} (hcen : Modal.IsCentral RF none) (k : ℕ → Fin m → ℕ)
    (hk : ∀ᶠ n in atTop, ∀ a, 1 ≤ k n a)
    (ht : ∀ᶠ n : ℕ in atTop, ((∑ a, k n a : ℕ) : ℝ) ≤ 8 * s059L n)
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < ex (1 / 2) (s062W (s191Data RF S n (k n))))
    (hratio : Tendsto (fun n => ex (1 / 2) (fun x => s062W (s191Data RF S n (k n)) x ^ 2) /
      ex (1 / 2) (s062W (s191Data RF S n (k n))) ^ 2) atTop (𝓝 1)) :
    Modal.Present (1 / 2) RF := by
  have hdeg := s059_deg_tendsto_half (fun n => ∑ a, k n a) ht
  have htn : ∀ᶠ n : ℕ in atTop, ∑ a, k n a ≤ n := by
    filter_upwards [ht, s059_eventually_L3] with n h h3
    obtain ⟨-, hL, -, hnL, -⟩ := h3
    have : ((∑ a, k n a : ℕ) : ℝ) ≤ n := by linarith
    exact_mod_cast this
  refine s062_present_of_ratio RF (by norm_num) (by norm_num) (fun n => s191Data RF S n (k n))
    (fun n x => Modal.S045.Deg (∑ a, k n a) x) ?_ hpos _ (Eventually.of_forall fun n => le_rfl)
    hratio ?_
  · filter_upwards [hk, htn] with n hkn htn' x ω hω hG hD
    exact s191_map hcen hkn htn' x hω hG hD
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdeg
      (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _)
      (Eventually.of_forall fun n => Modal.S045.pr_not_deg_le (by norm_num) (by norm_num) _)

end Modal.Random
