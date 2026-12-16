import Maths.Random.S224B

/-!
# S224: Lemma B at one size, assembled
-/

set_option linter.unusedSectionVars false

namespace Modal.S224

open Modal.S223 Modal.Random Modal.S236 Finset
open Modal.S207 (Rx)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : Dat ι} {n : ℕ}
variable {S : Finset (Fin n)} {ρ : ι → Fin n} {k : ℕ}

variable (d) in
/-- The Chebyshev bound for the sizes. -/
noncomputable def ChebB (θ ε : ℝ) (k : ℕ) : ℝ :=
  (parts d).card * (k * (1 / 2) ^ (P0 d).card / (ε * k) ^ 2) +
    (Pi d).card * ((θ + 1) * k / (ε * k / 2) ^ 2)

variable (d) in
/-- The bound of Lemma B. -/
noncomputable def BoundB (θ ε η : ℝ) (n k : ℕ) : ℝ :=
  ChebB d θ ε k + Bexpr d θ n k (c1 d θ) ((Pi d).card * ((θ + 1) * k)) ((1 - η / 2) * k)
    ((1 + η / 2) * k)

lemma Bexpr_nonneg {θ c₁ B L₁ L₂ : ℝ} (hB : 0 ≤ B) : 0 ≤ Bexpr d θ n k c₁ B L₁ L₂ := by
  unfold Bexpr
  have := E2_pos (c₁ * k); have := E2_pos L₂
  have := Real.exp_pos (-(c0 ι * E2 L₁ * ((n - (k + Fintype.card ι) : ℕ) - B)))
  have := Real.exp_pos (-(c0 ι * E2 L₁ / 2 * ((n - (k + Fintype.card ι) : ℕ) - B - 1)))
  positivity

/-- The sizes fail. -/
lemma pr_not_SZ (hv : Valid S ρ k) (hk : 1 ≤ k) {θ ε η : ℝ} (hp : Par d θ ε η)
    (hmu : ∀ π ∈ Pi d, |muN d n k π - θ * w d π * k| ≤ ε * k / 2)
    (hmu2 : ∀ π ∈ Pi d, muN d n k π ≤ (θ + 1) * k) :
    pr (1 / 2) (fun x => D d S ρ x ∧ ¬ SZ d S ρ θ ε k (key d S ρ x)) ≤
      PD d n k * ChebB d θ ε k := by
  classical
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hεk : 0 < ε * k := mul_pos hp.εpos hk0
  have hq : ((parts d).card : ℝ) = 2 ^ (P0 d).card := by rw [card_parts]; push_cast; ring
  have hsub := pr_mono (p := (1 / 2 : ℝ)) half_pos' half_le_one'
    (A := fun x => D d S ρ x ∧ ¬ SZ d S ρ θ ε k (key d S ρ x))
    (B := fun x => (∃ I ∈ parts d, D d S ρ x ∧ ε * k ≤
        |((S.filter fun a => Spart d ρ x a = I).card : ℝ) - k * (1 / 2) ^ (P0 d).card|) ∨
      (∃ π ∈ Pi d, D d S ρ x ∧ ε * k / 2 ≤ |((Nset S ρ π x).card : ℝ) - muN d n k π|))
    (fun x ⟨hD, hn⟩ => by
      unfold SZ at hn
      rw [not_and_or] at hn
      rcases hn with hn | hn
      · push Not at hn
        obtain ⟨I, hI, h⟩ := hn
        refine Or.inl ⟨I, hI, hD, ?_⟩
        rw [Sset_eq (y := key d S ρ x) rfl I]
        have e : (k : ℝ) * (1 / 2) ^ (P0 d).card = k / (parts d).card := by
          rw [hq, one_div_pow, div_eq_mul_inv, one_mul, div_eq_mul_inv]
        rw [e]; exact h.le
      · push Not at hn
        obtain ⟨π, hπ, h⟩ := hn
        refine Or.inr ⟨π, hπ, hD, ?_⟩
        rw [Nset_eq (y := key d S ρ x) rfl π]
        have h1 := hmu π hπ
        have h2 := abs_sub_abs_le_abs_sub (((N0 S ρ (key d S ρ x) π).card : ℝ) - θ * w d π * k)
          (muN d n k π - θ * w d π * k)
        have e : ((N0 S ρ (key d S ρ x) π).card : ℝ) - θ * w d π * k -
            (muN d n k π - θ * w d π * k) = (N0 S ρ (key d S ρ x) π).card - muN d n k π := by
          ring
        rw [e] at h2
        linarith)
  refine hsub.trans ((pr_or_le half_pos' half_le_one' _ _).trans ?_)
  unfold ChebB
  rw [mul_add]
  refine add_le_add ((pr_exists_le half_pos' half_le_one' _ _).trans ?_)
    ((pr_exists_le half_pos' half_le_one' _ _).trans ?_)
  · calc _ ≤ ∑ _I ∈ parts d, PD d n k * (k * (1 / 2) ^ (P0 d).card / (ε * k) ^ 2) :=
          sum_le_sum fun I hI => cheb_S hv (vPart_of_mem d hI) hεk
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  · calc _ ≤ ∑ _π ∈ Pi d, PD d n k * ((θ + 1) * k / (ε * k / 2) ^ 2) :=
          sum_le_sum fun π hπ => (cheb_N hv hk π (by positivity)).trans (by
            have := PD_nonneg (d := d) (n := n) (k := k)
            gcongr; exact hmu2 π hπ)
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- **Lemma B at one size.** -/
theorem lemmaB (hv : Valid S ρ k) (hk : 1 ≤ k) {θ ε η : ℝ} (hp : Par d θ ε η)
    (hmu : ∀ π ∈ Pi d, |muN d n k π - θ * w d π * k| ≤ ε * k / 2)
    (hmu2 : ∀ π ∈ Pi d, muN d n k π ≤ (θ + 1) * k) :
    pr (1 / 2) (fun x => D d S ρ x ∧ ¬ Hev d S ρ θ x) ≤ PD d n k * BoundB d θ ε η n k := by
  classical
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hB0 : (0 : ℝ) ≤ (Pi d).card * ((θ + 1) * k) := by have := hp.θpos; positivity
  have hsplit := pr_mono (p := (1 / 2 : ℝ)) half_pos' half_le_one'
    (A := fun x => D d S ρ x ∧ ¬ Hev d S ρ θ x)
    (B := fun x => (D d S ρ x ∧ ¬ SZ d S ρ θ ε k (key d S ρ x)) ∨
      (D d S ρ x ∧ SZ d S ρ θ ε k (key d S ρ x) ∧ ¬ Hev d S ρ θ x))
    (fun x ⟨hD, hH⟩ => by
      by_cases h : SZ d S ρ θ ε k (key d S ρ x)
      · exact Or.inr ⟨hD, h, hH⟩
      · exact Or.inl ⟨hD, h⟩)
  refine hsplit.trans ((pr_or_le half_pos' half_le_one' _ _).trans ?_)
  unfold BoundB
  rw [mul_add]
  refine add_le_add (pr_not_SZ hv hk hp hmu hmu2) ?_
  rw [mul_comm]
  refine pr_sum_key hv (SZ d S ρ θ ε k) (fun _ x => ¬ Hev d S ρ θ x) (Bexpr_nonneg hB0)
    fun x₀ hsz => ?_
  set y := key d S ρ x₀ with hy
  by_cases hne : ∃ x₁, Cnd d S ρ y x₁
  · obtain ⟨x₁, hD₁, hk₁⟩ := hne
    have hS0 : ∀ I ∈ parts d, (S0 S y I).Nonempty := fun I hI => by
      have := sz_S hp hsz hI
      have : (0 : ℝ) < (S0 S y I).card := lt_of_lt_of_le (mul_pos (c1_pos hp.θpos) hk0) this
      exact Finset.card_pos.1 (by exact_mod_cast this)
    have hN0 : ∀ π ∈ Pi d, (N0 S ρ y π).Nonempty := fun π hπ => by
      have := sz_N hp hsz hπ
      have : (0 : ℝ) < (N0 S ρ y π).card := lt_of_lt_of_le (mul_pos (c1_pos hp.θpos) hk0) this
      exact Finset.card_pos.1 (by exact_mod_cast this)
    have hall : ∀ a ∈ S, y.2 a ∈ parts d := fun a ha => by
      rw [← Spart_eq hk₁ ha]; exact mem_parts.2 (vPart_Spart a)
    have hNb : Nb S ρ y ⊆ (Pi d).biUnion (N0 S ρ y) := by
      intro v hv'
      obtain ⟨hvZ, hn⟩ := mem_Nb.1 hv'
      have hc : y.1 v = cls S ρ v x₁ := by rw [← hk₁]; simp [key, Ncls, hvZ]
      have hb : ¬ bulk S v x₁ := fun hb => hn (by rw [hc]; exact cls_eq_none.2 hb)
      refine mem_biUnion.2 ⟨ob ρ v x₁, mem_Pi.2 ⟨_, forb_of_ok hD₁ hvZ hb⟩, mem_N0.2 ⟨hvZ, ?_⟩⟩
      rw [hc]; exact cls_eq_some.2 ⟨hb, rfl⟩
    have h3 : ((Nb S ρ y).card : ℝ) ≤ (Pi d).card * ((θ + 1) * k) := by
      have h1 : (Nb S ρ y).card ≤ ∑ π ∈ Pi d, (N0 S ρ y π).card :=
        (card_le_card hNb).trans card_biUnion_le
      calc ((Nb S ρ y).card : ℝ) ≤ ∑ π ∈ Pi d, ((N0 S ρ y π).card : ℝ) := by exact_mod_cast h1
        _ ≤ ∑ _π ∈ Pi d, (θ + 1) * k := sum_le_sum fun π hπ => sz_N_le hp hsz hπ
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    have h4 : ∀ t ∈ Tri d θ, ((SA S y t.1).card + (NB S ρ y t.2.2).card : ℝ) ≤
        (1 - η / 2) * k := fun t ht => by
      obtain ⟨hKne, hK, hM, hlt⟩ := mem_Tri.1 ht
      have h1 := sum_SN_bounds hp hsz hall hK hM
      have h2 := hp.gen t.1 t.2.2 hKne hK hM
      rw [abs_of_neg (by linarith)] at h2
      have h5 := le_abs_self ((((SA S y t.1).card + (NB S ρ y t.2.2).card : ℕ) : ℝ) -
        del d θ t.1 t.2.2 * k)
      have h6 : del d θ t.1 t.2.2 * k ≤ (1 - η) * k :=
        mul_le_mul_of_nonneg_right (by linarith) hk0.le
      push_cast at h5 h1
      nlinarith
    have h5 : ∀ KM ∈ BadP d θ, (1 + η / 2) * k ≤
        ((SA S y KM.1).card + (NB S ρ y KM.2).card : ℝ) := fun KM hKM => by
      obtain ⟨hKne, hK, hM, hge⟩ := mem_BadP.1 hKM
      have h1 := sum_SN_bounds hp hsz hall hK hM
      have h2 := hp.gen KM.1 KM.2 hKne hK hM
      rw [abs_of_nonneg (by linarith)] at h2
      have h5 := neg_abs_le ((((SA S y KM.1).card + (NB S ρ y KM.2).card : ℕ) : ℝ) -
        del d θ KM.1 KM.2 * k)
      have h6 : (1 + η) * k ≤ del d θ KM.1 KM.2 * k :=
        mul_le_mul_of_nonneg_right (by linarith) hk0.le
      push_cast at h5 h1
      nlinarith
    have hb := bnd_key hv hk hy.symm hS0 hN0 θ
    have hbe := beta_le hv (fun I hI => sz_S hp hsz hI) (fun π hπ => sz_N hp hsz hπ) h3 h4 h5
    calc pr (1 / 2) (fun x => (D d S ρ x ∧ key d S ρ x = y) ∧ ¬ Hev d S ρ θ x)
        = pr (1 / 2) (fun x => Cnd d S ρ y x ∧ ¬ Hev d S ρ θ x) := rfl
      _ ≤ pr (1 / 2) (Cnd d S ρ y) * beta d S ρ θ y := hb
      _ ≤ pr (1 / 2) (Cnd d S ρ y) * Bexpr d θ n k (c1 d θ) ((Pi d).card * ((θ + 1) * k))
          ((1 - η / 2) * k) ((1 + η / 2) * k) :=
          mul_le_mul_of_nonneg_left hbe (pr_nonneg' _)
      _ = _ := by rw [mul_comm]; rfl
  · have h0 := Cnd_empty (d := d) (S := S) (ρ := ρ) hne (fun x => ¬ Hev d S ρ θ x)
    calc pr (1 / 2) (fun x => (D d S ρ x ∧ key d S ρ x = y) ∧ ¬ Hev d S ρ θ x) = 0 := h0
      _ ≤ _ := mul_nonneg (Bexpr_nonneg hB0) (pr_nonneg' _)

end Modal.S224
