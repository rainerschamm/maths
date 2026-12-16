import Maths.Random.S222BBad

/-!
# S222(b): `𝓕₀`-partitions along `n_k = 5k2^k`

At `n = 5k2^k` (the book's `⌈5k2^k⌉`, an integer) and `m = k + ⌊k/16⌋`, `μ₀ = (n-k-1) 2^{-(k+2)}`:
`P(Dj ∧ ¬Hb) ≤ ε₁ P(Dj)` with `ε₁ = 16 (80/k + 5k 2^{-⌊k/16⌋})` (`epsB1_ok`). The good count
`g = ∑_{S, r, J} [Dj ∧ Hb]` over the `J ⊆ S` with `J ≠ ∅ ≠ S \ J` is at most `Y` (for each `(S, r)`
at most one `J` matches the arrows into `r`) and `E[g] ≥ (1 - ε₁)(1 - 2^{1-k}) E[Y]`.
`s222b_tendsto`: `P(𝒢_{n_k} has no 𝓕₀-partition) → 0`.
-/

namespace Modal.S222

open Modal.Random Modal.S207 Modal.S208 Finset Real Filter Topology

/-- The sizes `n_k = 5k2^k`. -/
def nB (k : ℕ) : ℕ := 5 * k * 2 ^ k

lemma window_nB (k : ℕ) :
    5 / 2 * (k : ℝ) * 2 ^ k ≤ nB k ∧ ((nB k : ℕ) : ℝ) < 5 * (k + 1) * 2 ^ k := by
  unfold nB; push_cast
  have : (0 : ℝ) < 2 ^ k := by positivity
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-- `ε` of (b) for one configuration. -/
noncomputable def epsB1 (k : ℕ) : ℝ := 16 * (80 / (k : ℝ) + 5 * k * (1 / 2) ^ (k / 16))

/-- `ε` of (b). -/
noncomputable def epsB (k : ℕ) : ℝ := epsB1 k + 2 * (1 / 2) ^ k

lemma epsB1_ok {n k : ℕ} (hk : 50 ≤ k) (hnt : (n : ℝ) * (1 / 2) ^ k = 5 * k) (hkn : k + 1 ≤ n)
    {S : Finset (Fin n)} {r : Fin n} {J : Finset (Fin n)} (hr : r ∉ S) (hJ : J ⊆ S)
    (hJ1 : J.Nonempty) (hJ0 : (S \ J).Nonempty) (hSk : S.card = k) :
    pr (1 / 2) (fun x => Dj S r J x ∧ ¬ Hb S r J x) ≤ epsB1 k * pr (1 / 2) (Dj S r J) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk50 : (50 : ℝ) ≤ k := by exact_mod_cast hk
  set t : ℝ := (1 / 2) ^ k with htdef
  have ht0 : 0 < t := by positivity
  have h2t : (2 : ℝ) ^ k * t = 1 := by rw [htdef, ← mul_pow]; norm_num
  have hkt : (k : ℝ) * t ≤ 1 / 2 := kt_le (by omega)
  have ht1 : t ≤ 1 / 100 := by nlinarith
  have hO : (insert r S)ᶜ.card = n - k - 1 := by rw [card_out hr, hSk]
  have hN : (((n - k - 1 : ℕ)) : ℝ) = n - k - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  set μ0 : ℝ := ((n - k - 1 : ℕ) : ℝ) * (t / 4) with hμ0
  have hNt : (5 * (k : ℝ) - 1) / 4 ≤ μ0 := by
    rw [hμ0, hN]; nlinarith
  have hNt' : μ0 ≤ 5 * (k : ℝ) / 4 := by
    rw [hμ0, hN]; nlinarith
  have hm1 : ((k + k / 16 : ℕ) : ℝ) ≤ 17 / 16 * k := by
    have : ((k / 16 : ℕ) : ℝ) ≤ (k : ℝ) / 16 := Nat.cast_div_le
    push_cast; linarith
  have hsm : (k : ℝ) / 8 ≤ μ0 - ((k + k / 16 : ℕ) : ℝ) := by linarith
  have hm : ((k + k / 16 : ℕ) : ℝ) < μ0 := by linarith
  have hJc : J.card + (S \ J).card = k := by
    rw [card_sdiff_of_subset hJ, ← hSk]; have := card_le_card hJ; omega
  have hμ : ∀ σ ∈ W4, μ0 ≤ (insert r S)ᶜ.card * (ps J.card (S \ J).card σ / beta S.card) := by
    intro σ _
    rw [hO, hμ0]
    have hb := beta_pos S.card
    have hb1 := beta_le_one S.card
    have hps : t / 4 ≤ ps J.card (S \ J).card σ := by
      have := ps_ge (Finset.card_pos.2 hJ1) (Finset.card_pos.2 hJ0) σ
      rw [hJc] at this
      have e : (1 / 2 : ℝ) ^ (k + 2) = t / 4 := by rw [htdef, pow_add]; norm_num; ring
      linarith
    have : t / 4 ≤ ps J.card (S \ J).card σ / beta S.card := by
      rw [le_div_iff₀ hb]; nlinarith
    gcongr
  have h := pr_badB_le hr hJ hm hμ
  refine h.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (pr_nonneg (by norm_num) (by norm_num) _)
  unfold epsB1
  have e1 : μ0 / (μ0 - ((k + k / 16 : ℕ) : ℝ)) ^ 2 ≤ 80 / (k : ℝ) := by
    have hd0 : 0 < (k : ℝ) / 8 := by positivity
    calc μ0 / (μ0 - ((k + k / 16 : ℕ) : ℝ)) ^ 2 ≤ (5 * (k : ℝ) / 4) / ((k : ℝ) / 8) ^ 2 := by
          gcongr
      _ = 80 / (k : ℝ) := by field_simp; ring
  have e2 : (n : ℝ) * (1 / 2) ^ (k + k / 16) = 5 * k * (1 / 2) ^ (k / 16) := by
    rw [pow_add, ← htdef, ← mul_assoc, hnt]
  rw [e2]
  linarith

/-! ## The bound at `n_k` -/

/-- The admissible `J`: `J ⊆ S` with `J ≠ ∅ ≠ S \ J`. -/
noncomputable def Tset {n : ℕ} (S : Finset (Fin n)) : Finset (Finset (Fin n)) := by
  classical exact S.powerset.filter fun J => J.Nonempty ∧ (S \ J).Nonempty

lemma mem_Tset {n : ℕ} {S J : Finset (Fin n)} :
    J ∈ Tset S ↔ J ⊆ S ∧ J.Nonempty ∧ (S \ J).Nonempty := by
  classical
  simp [Tset]

lemma card_Tset {n : ℕ} {S : Finset (Fin n)} (hS : 1 ≤ S.card) :
    2 ^ S.card - 2 ≤ (Tset S).card := by
  classical
  have hsub : (S.powerset.erase ∅).erase S ⊆ Tset S := by
    intro J hJ
    simp only [mem_erase, mem_powerset] at hJ
    obtain ⟨hJS, hJ0, hJS'⟩ := hJ
    refine mem_Tset.2 ⟨hJS', Finset.nonempty_of_ne_empty hJ0, ?_⟩
    rw [sdiff_nonempty]
    exact fun h => hJS (subset_antisymm hJS' h)
  have hS0 : S ≠ ∅ := by
    intro h; rw [h, card_empty] at hS; omega
  have h1 : S ∈ S.powerset.erase ∅ := mem_erase.2 ⟨hS0, mem_powerset_self S⟩
  have := card_le_card hsub
  rw [card_erase_of_mem h1, card_erase_of_mem (empty_mem_powerset S), card_powerset] at this
  omega

lemma Jm_unique {n : ℕ} {S J J' : Finset (Fin n)} {r : Fin n} {x : St n} (hJ : J ⊆ S)
    (hJ' : J' ⊆ S) (h : Jm S r J x) (h' : Jm S r J' x) : J = J' := by
  ext s
  constructor
  · intro hs
    have := h s (hJ hs); rw [h' s (hJ hs)] at this; simpa [hs] using this
  · intro hs
    have := h' s (hJ' hs); rw [h s (hJ' hs)] at this; simpa [hs] using this

lemma boundB {k : ℕ} (hk : 50 ≤ k) (hB : 4 * Bk5 k < 1) (hε : epsB k ≤ 1 / 2) :
    pr (1 / 2) (fun x : St (nB k) => ¬ MapsOnto (Rx x) RF0) ≤ Rk k / (1 - epsB k) ^ 2 - 1 := by
  classical
  set n := nB k with hn
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  obtain ⟨hlow, hup⟩ := window_nB k
  have hnt : (n : ℝ) * (1 / 2) ^ k = 5 * k := by
    rw [hn]; unfold nB; push_cast
    calc 5 * (k : ℝ) * 2 ^ k * (1 / 2) ^ k = 5 * k * (2 ^ k * (1 / 2) ^ k) := by ring
      _ = 5 * k := by rw [← mul_pow]; norm_num
  have hkn : k + 1 ≤ n := by
    rw [hn]; unfold nB
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    nlinarith
  set 𝒮 := (univ : Finset (Fin n)).powersetCard k
  let g : St n → ℝ := fun x => ∑ S ∈ 𝒮, ∑ r ∈ Sᶜ, ∑ J ∈ Tset S,
    if (Dj S r J x ∧ Hb S r J x) then (1 : ℝ) else 0
  have hg0 : ∀ x, 0 ≤ g x := fun x =>
    Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun J _ => by
      split_ifs <;> norm_num
  have hgY : ∀ x, g x ≤ Ycount k x := by
    intro x
    refine Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun r _ => ?_
    by_cases hD : Dr S r x
    · simp only [hD, ↓reduceIte]
      calc ∑ J ∈ Tset S, (if (Dj S r J x ∧ Hb S r J x) then (1 : ℝ) else 0)
          ≤ ∑ J ∈ Tset S, (if Jm S r J x then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun J _ => by
              by_cases h1 : Dj S r J x ∧ Hb S r J x
              · simp [h1, h1.1.2]
              · simp only [h1, ↓reduceIte]; split_ifs <;> norm_num
        _ = ((Tset S).filter fun J => Jm S r J x).card := by
            rw [Finset.sum_boole]
        _ ≤ 1 := by
            have : ((Tset S).filter fun J => Jm S r J x).card ≤ 1 := by
              refine card_le_one.2 fun a ha b hb => ?_
              rw [mem_filter] at ha hb
              exact Jm_unique (mem_Tset.1 ha.1).1 (mem_Tset.1 hb.1).1 ha.2 hb.2
            exact_mod_cast this
    · simp only [hD, ↓reduceIte]
      refine le_of_eq (Finset.sum_eq_zero fun J _ => ?_)
      have : ¬ (Dj S r J x ∧ Hb S r J x) := fun h => hD h.1.1
      simp [this]
  have hE : (1 - epsB k) * ex (1 / 2) (Ycount (n := n) k) ≤ ex (1 / 2) g := by
    have e1 : ex (1 / 2) g = ∑ S ∈ 𝒮, ∑ r ∈ Sᶜ, ∑ J ∈ Tset S,
        pr (1 / 2) (fun x => Dj S r J x ∧ Hb S r J x) := by
      simp only [g]
      rw [s055_ex_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [s055_ex_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [s055_ex_sum]
      exact Finset.sum_congr rfl fun J _ => s055_ex_ind _
    have e2 : ex (1 / 2) (Ycount (n := n) k) = ∑ S ∈ 𝒮, ∑ r ∈ Sᶜ, pr (1 / 2) (Dr S r) := by
      unfold Ycount
      rw [s055_ex_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [s055_ex_sum]
      exact Finset.sum_congr rfl fun r _ => s055_ex_ind _
    rw [e1, e2, Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr' : r ∉ S := mem_compl.1 hr
    have hSk : S.card = k := (mem_powersetCard.1 hS).2
    have hε1 : 0 ≤ epsB1 k := by unfold epsB1; positivity
    have hPD := pr_nonneg hp hp1 (Dr S r)
    have hterm : ∀ J ∈ Tset S, (1 - epsB1 k) * ((1 / 2) ^ k * pr (1 / 2) (Dr S r)) ≤
        pr (1 / 2) (fun x => Dj S r J x ∧ Hb S r J x) := by
      intro J hJ
      obtain ⟨hJS, hJ1, hJ0⟩ := mem_Tset.1 hJ
      have hb := epsB1_ok hk hnt hkn hr' hJS hJ1 hJ0 hSk
      have hPj := pr_Dj (J := J) hr'
      rw [hSk] at hPj
      have h1 := pr_and_add_or (p := (1 / 2 : ℝ)) (fun x => Dj S r J x ∧ Hb S r J x)
        (fun x => Dj S r J x ∧ ¬ Hb S r J x)
      have h2 : pr (1 / 2) (fun x => (Dj S r J x ∧ Hb S r J x) ∧ Dj S r J x ∧ ¬ Hb S r J x) = 0 :=
        (pr_congr fun x => by tauto).trans pr_false
      have h3 : pr (1 / 2) (fun x => (Dj S r J x ∧ Hb S r J x) ∨ Dj S r J x ∧ ¬ Hb S r J x) =
          pr (1 / 2) (Dj S r J) := pr_congr fun x => by tauto
      rw [← hPj]
      nlinarith
    have hT := card_Tset (S := S) (by omega)
    rw [hSk] at hT
    have hTr : ((2 : ℝ) ^ k - 2) ≤ (Tset S).card := by
      have : ((2 ^ k - 2 : ℕ) : ℝ) ≤ (Tset S).card := by exact_mod_cast hT
      have h2 : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.cast_sub h2] at this; push_cast at this; exact this
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    refine le_trans ?_ hsum
    -- `(1 - ε₁ - 2·2^{-k}) P ≤ |T| (1 - ε₁) 2^{-k} P` (both sides at most `0` if `ε₁ > 1`)
    have h2k : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
    have ht0 : (0 : ℝ) < (1 / 2) ^ k := by positivity
    unfold epsB
    by_cases h1 : epsB1 k ≤ 1
    · have : (1 - epsB1 k) * ((2 ^ k - 2) * (1 / 2) ^ k * pr (1 / 2) (Dr S r)) ≤
          (Tset S).card * ((1 - epsB1 k) * ((1 / 2) ^ k * pr (1 / 2) (Dr S r))) := by
        have : 0 ≤ (1 - epsB1 k) * ((1 / 2) ^ k * pr (1 / 2) (Dr S r)) := by
          have : 0 ≤ 1 - epsB1 k := by linarith
          positivity
        nlinarith
      have e : (2 ^ k - 2) * (1 / 2 : ℝ) ^ k = 1 - 2 * (1 / 2) ^ k := by
        rw [sub_mul, h2k]
      rw [e] at this
      nlinarith [mul_nonneg hε1 (mul_nonneg ht0.le hPD)]
    · have : (1 - (epsB1 k + 2 * (1 / 2) ^ k)) * pr (1 / 2) (Dr S r) ≤ 0 := by
        have : 1 - (epsB1 k + 2 * (1 / 2) ^ k) ≤ 0 := by linarith
        nlinarith
      exfalso
      have : (0 : ℝ) ≤ 2 * (1 / 2) ^ k := by positivity
      have : epsB1 k ≤ epsB k := by unfold epsB; linarith
      linarith
  have hε0 : 0 ≤ epsB k := by unfold epsB epsB1; positivity
  refine s222_bound hk hlow hup hB g hg0 hgY hε hE _ fun x hx => ?_
  refine le_antisymm ?_ (hg0 x)
  refine Finset.sum_nonpos fun S _ => Finset.sum_nonpos fun r hr =>
    Finset.sum_nonpos fun J hJ => ?_
  split_ifs with h
  · obtain ⟨hJS, hJ1, hJ0⟩ := mem_Tset.1 hJ
    exact absurd (partition (mem_compl.1 hr) hJS hJ1 hJ0 h.1.1 h.1.2 h.2) hx
  · exact le_refl 0

/-! ## The limit along `n_k` -/

lemma epsB_tendsto : Tendsto epsB atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => 80 / (k : ℝ)) atTop (𝓝 0) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat).const_mul (80 : ℝ)
    rw [mul_zero] at this
    exact this.congr fun k => by ring
  have h2 : Tendsto (fun k : ℕ => 5 * (k : ℝ) * (1 / 2) ^ (k / 16)) atTop (𝓝 0) := by
    have h := (lin_pow_tendsto 16 16 (r := 1 / 2) (by norm_num) (by norm_num)).comp
      tendsto_div_16
    have h' : Tendsto (fun k : ℕ => (k : ℝ) * (1 / 2) ^ (k / 16)) atTop (𝓝 0) := by
      refine squeeze_zero (fun k => by positivity) (fun k => ?_) h
      simp only [Function.comp]
      have : (k : ℝ) ≤ 16 * ((k / 16 : ℕ) : ℝ) + 16 := by
        have : k ≤ 16 * (k / 16) + 15 := by omega
        have : (k : ℝ) ≤ 16 * ((k / 16 : ℕ) : ℝ) + 15 := by exact_mod_cast this
        linarith
      gcongr
    have := h'.const_mul 5
    rw [mul_zero] at this
    exact this.congr fun k => by ring
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have := ((h1.add h2).const_mul 16).add (hp.const_mul 2)
  simp only [add_zero, mul_zero] at this
  exact this.congr fun k => by simp only [epsB, epsB1]

/-- **Theorem 222(b)**, on states: `P(𝒢_{n_k} has no 𝓕₀-partition) → 0`. -/
theorem s222b_tendsto :
    Tendsto (fun k => pr (1 / 2) (fun x : St (nB k) => ¬ MapsOnto (Rx x) RF0)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun k => Rk k / (1 - epsB k) ^ 2 - 1) atTop (𝓝 0) := by
    have h := (Rk_tendsto.div (((tendsto_const_nhds (x := (1 : ℝ))).sub epsB_tendsto).pow 2)
      (by norm_num)).sub_const 1
    norm_num at h
    exact h
  refine squeeze_zero' (Eventually.of_forall fun k => pr_nonneg (by norm_num) (by norm_num) _)
    ?_ hlim
  have hB : ∀ᶠ k in atTop, 4 * Bk5 k < 1 :=
    (Bk5_tendsto.const_mul 4).eventually (gt_mem_nhds (by norm_num))
  have hE : ∀ᶠ k in atTop, epsB k < 1 / 2 := epsB_tendsto.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [eventually_ge_atTop 50, hB, hE] with k hk hb he
  exact boundB hk hb he.le

end Modal.S222
