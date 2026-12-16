import Maths.Random.S077BSize

/-!
# S077B, part 6: Lemma 78 for the far pairs

`s077b_Lam`: for two configurations of frame 30191 (classes of at most `M` points, `|S| + |P| +
|Q| ≤ 2.41 M`) whose seeds meet in at most `i₁` points, the number of forbidden arrows of both is
at most `(i₁ + 0.92 M) |U ∩ U'|`. This is Lemma 78 (`Modal.S078.s078_coinciding`, verified) with
`Λ ≤ i² + i a + 0.92 M a ≤ (i + 0.92 M)(i + a)` and `i + a = |U ∩ U'|`.
-/

namespace Modal.GenSM

open Finset Modal.Random Modal.S078

variable {n : ℕ} {k c m b d : ℕ}

/-- A configuration as an `S078Conf`. -/
def s077bConf (ω : Fin 5 → Finset (Fin n)) : S078Conf (Fin n) := ⟨ω 0, ω 1, ω 2, ω 3, ω 4⟩

lemma s077b_forb (ω : Fin 5 → Finset (Fin n)) : s078Forb (s077bConf ω) = s186A ω := by
  ext ⟨u, w⟩
  simp only [s078Forb, s077bConf, s186A, mem_union, mem_product]
  tauto

lemma s077b_disj {ω : Fin 5 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s186sz k c m b d)) :
    (s077bConf ω).Disj := by
  have hd := (s062_mem_cfg.1 hω).2
  exact ⟨hd 0 1 (by decide), hd 0 2 (by decide), hd 0 3 (by decide), hd 0 4 (by decide),
    hd 1 2 (by decide), hd 1 3 (by decide), hd 1 4 (by decide), hd 2 3 (by decide),
    hd 2 4 (by decide), hd 3 4 (by decide)⟩

lemma s077b_card_UU {ω ω' : Fin 5 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s186sz k c m b d))
    (hω' : ω' ∈ s062Cfg n (s186sz k c m b d)) :
    s078A (s077bConf ω) (s077bConf ω') + (ω 0 ∩ ω' 0).card = (s062U ω ∩ s062U ω').card := by
  rw [s062_card_inter_U hω' (s062U ω)]
  have h : ∀ j, (s062U ω ∩ ω' j).card = ∑ a, (ω a ∩ ω' j).card := fun j => by
    rw [inter_comm, s062_card_inter_U hω (ω' j)]
    exact Finset.sum_congr rfl fun a _ => by rw [inter_comm]
  simp only [h, Fin.sum_univ_five]
  unfold s078A S078Conf.classes s077bConf
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  omega

/-- **Lemma 78 for the far pairs.** -/
theorem s077b_Lam (hmb : m ≤ b) {ω ω' : Fin 5 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s186sz k c m b d)) (hω' : ω' ∈ s062Cfg n (s186sz k c m b d))
    {M i₁ : ℝ} (hk : (k : ℝ) ≤ M) (hc : (c : ℝ) ≤ M) (hm : (m : ℝ) ≤ M) (hd : (d : ℝ) ≤ M)
    (hkb : (k : ℝ) + b ≤ 2.41 * M) (hi : ((ω 0 ∩ ω' 0).card : ℝ) ≤ i₁) :
    ((s186A ω ∩ s186A ω').card : ℝ) ≤ (i₁ + 0.92 * M) * (s062U ω ∩ s062U ω').card := by
  have hSPQ : ∀ ω₁ ∈ s062Cfg n (s186sz k c m b d),
      ((s077bConf ω₁).S.card + (s077bConf ω₁).P.card + (s077bConf ω₁).Q.card : ℝ) ≤ 2.41 * M :=
    fun ω₁ h => by
      simp only [s077bConf]
      rw [s077b_card0 h, s077b_card2 h, s077b_card3 h, Nat.cast_sub hmb]
      linarith
  have h := s078_coinciding (s077bConf ω) (s077bConf ω') (s077b_disj hω) (s077b_disj hω') M
    (by simp only [s077bConf]; rw [s077b_card0 hω]; exact hk)
    (by simp only [s077bConf]; rw [s077b_card1 hω]; exact hc)
    (by simp only [s077bConf]; rw [s077b_card2 hω]; exact hm)
    (by simp only [s077bConf]; rw [s077b_card4 hω]; exact hd) (hSPQ ω hω)
    (by simp only [s077bConf]; rw [s077b_card0 hω']; exact hk)
    (by simp only [s077bConf]; rw [s077b_card1 hω']; exact hc)
    (by simp only [s077bConf]; rw [s077b_card2 hω']; exact hm)
    (by simp only [s077bConf]; rw [s077b_card4 hω']; exact hd) (hSPQ ω' hω')
  rw [s077b_forb, s077b_forb] at h
  have hU := s077b_card_UU hω hω'
  set a := s078A (s077bConf ω) (s077bConf ω')
  set i := (ω 0 ∩ ω' 0).card
  have h' : ((s186A ω ∩ s186A ω').card : ℝ) ≤ (i : ℝ) ^ 2 + i * a + 0.92 * M * a := h
  have hU' : ((s062U ω ∩ s062U ω').card : ℝ) = a + i := by rw [← hU]; push_cast; ring
  rw [hU']
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hM0 : 0 ≤ M := le_trans (Nat.cast_nonneg _) hk
  nlinarith

end Modal.GenSM
