import Maths.Statements.S171.Trace
import Maths.Random.TraceSum
import Maths.Random.AlmostSure

/-!
# S173 (monograph Theorem 11.1): the frames `Z_k` are absent

`prob_zk_le` bounds `Pr(𝒢_n ↠ Z_k)` by a sum over cycles of block sizes; read backwards around the
cycle, that sum is `tr(Π^k)` of `Maths/Random/TraceSum.lean`, which tends to `0`
(`trace_tendsto_zero`). Only the limit is verified, not the rates of the note.
-/

namespace Modal

open Modal.Random Filter Topology Finset

variable {k : ℕ}

/-- Reversal of the cycle: `rev (succ i)` runs backwards. -/
lemma succ_rev_succ (hk : 0 < k) (i : Fin k) :
    succIdx hk (Fin.rev (succIdx hk i)) = Fin.rev i := by
  apply Fin.ext
  simp only [succIdx, Fin.val_rev]
  have hi := i.isLt
  rcases Nat.lt_or_ge (i.val + 1) k with h | h
  · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show i.val + 1 = k by omega, Nat.mod_self, show k - (0 + 1) + 1 = k by omega, Nat.mod_self]
    omega

/-- The sum of `prob_zk_le` is `tr(Π^k)` with `Π = PiMat (1 - p) n`. -/
lemma cycle_sum_eq_trace (hk : 0 < k) (p : ℝ) (n : ℕ) :
    ∑ s ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 n), cycleW p hk n s =
      ∑ t : Fin k → Finset.Icc 1 n, ∏ j : Fin k,
        PiMat (1 - p) n (t j) (t ⟨(j.val + 1) % k, Nat.mod_lt _ hk⟩) := by
  classical
  have hsuccInj := succIdx_injective hk
  let e : Fin k ≃ Fin k :=
    (Equiv.ofBijective (succIdx hk) (Finite.injective_iff_bijective.1 hsuccInj)).trans Fin.revPerm
  refine Finset.sum_bij' (fun s hs => fun j => ⟨s (Fin.rev j), by
      simp only [Fintype.mem_piFinset] at hs; exact hs _⟩)
    (fun t _ => fun i => (t (Fin.rev i)).val) (fun _ _ => Finset.mem_univ _)
    (fun t _ => by simp only [Fintype.mem_piFinset]; exact fun i => (t (Fin.rev i)).property)
    (fun s _ => by funext i; simp) (fun t _ => by funext j; simp) ?_
  intro s _
  refine Eq.trans ?_ (Fintype.prod_equiv e (fun i => PiMat (1 - p) n (s (Fin.rev (e i)))
    (s (Fin.rev ⟨((e i).val + 1) % k, Nat.mod_lt _ hk⟩))) _ (fun _ => rfl))
  unfold cycleW
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 : (⟨((e i).val + 1) % k, Nat.mod_lt _ hk⟩ : Fin k) = succIdx hk (e i) := rfl
  have h2 : e i = Fin.rev (succIdx hk i) := rfl
  rw [h1, h2, succ_rev_succ, Fin.rev_rev, Fin.rev_rev, PiMat]
  ring

/-- **S173** (monograph Theorem 11.1): for every `k ≥ 1` and `0 < p < 1`, `Z_k` is absent. -/
theorem S173 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hk : 1 ≤ k) : Absent p (Zk k) := by
  have hk0 : 0 < k := hk
  have hlim := trace_tendsto_zero (q := 1 - p) (by linarith) (by linarith) k hk
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => prob_nonneg hp0.le hp1.le _) fun n => ?_
  refine (prob_zk_le hk0 hp0.le hp1.le).trans (le_of_eq ?_)
  exact cycle_sum_eq_trace hk0 p n

end Modal
