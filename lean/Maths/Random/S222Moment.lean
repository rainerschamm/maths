import Maths.Random.S222Pair

/-!
# S222: the moments of `Y` and the second-moment scheme

`Y` (`Ycount k`) is the number of configurations `(S, r)` with `|S| = k`, `r ∉ S` and `D_{S,r}`.

* `ex_Y_eq`: `E[Y] = C(n,k) (n-k) 2^{-(k²+k+1)} β^{n-k-1}`;
* `sum_Wt_le`: `∑_{r ∉ S, r' ∉ S'} W ≤ Ws(i) = (n-k)² + 2^{i+1}(n-k)(2(k-i)+1) + 4^{i+1}(k-i)²`;
* `ex_Y2_le_ratio`: `E[Y²] ≤ ratio222 n k · E[Y]²`, with
  `ratio222 n k = (1 - 2^{-k})^{-2} ∑_{i ≤ k} ω_i T_i`, `ω_i = Ws(i)/(n-k)²` (the book's `ω_i`)
  and `T_i` the terms of Theorem 207 (`Tt`);
* `s222_second`: for `0 ≤ g ≤ f` with `(1-ε) E f ≤ E g`, `ε < 1`, `E f > 0`:
  `P(g = 0) ≤ E[f²]/((1-ε) E f)² - 1` (the book's `P(Y* > 0) ≥ E[Y]² P(G|D)²/E[Y²]`).
-/

namespace Modal.S222

open Modal.Random Modal.S207 Finset

variable {n : ℕ}

/-! ## The second-moment scheme -/

/-- **The second-moment scheme.** -/
theorem s222_second (f g : St n → ℝ) (hg0 : ∀ x, 0 ≤ g x) (hgf : ∀ x, g x ≤ f x) {ε : ℝ}
    (hε : ε < 1) (hf : 0 < ex (1 / 2) f) (hE : (1 - ε) * ex (1 / 2) f ≤ ex (1 / 2) g)
    (Bad : St n → Prop) (hBad : ∀ x, Bad x → g x = 0) :
    pr (1 / 2) Bad ≤ ex (1 / 2) (fun x => f x ^ 2) / ((1 - ε) * ex (1 / 2) f) ^ 2 - 1 := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have h1ε : 0 < 1 - ε := by linarith
  have hgpos : 0 < ex (1 / 2) g := lt_of_lt_of_le (mul_pos h1ε hf) hE
  have hmain := pr_eq_zero_le hp hp1 g hgpos
  have hsub : pr (1 / 2) Bad ≤ pr (1 / 2) (fun x => g x = 0) := pr_mono hp hp1 hBad
  have hg2 : ex (1 / 2) (fun x => g x ^ 2) ≤ ex (1 / 2) (fun x => f x ^ 2) :=
    s055_ex_mono hp hp1 fun x => pow_le_pow_left₀ (hg0 x) (hgf x) 2
  have hnum0 : 0 ≤ ex (1 / 2) (fun x => g x ^ 2) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (wt_nonneg hp hp1 x) (sq_nonneg _)
  have hden : ((1 - ε) * ex (1 / 2) f) ^ 2 ≤ ex (1 / 2) g ^ 2 :=
    pow_le_pow_left₀ (by positivity) hE 2
  have : ex (1 / 2) (fun x => g x ^ 2) / ex (1 / 2) g ^ 2 ≤
      ex (1 / 2) (fun x => f x ^ 2) / ((1 - ε) * ex (1 / 2) f) ^ 2 :=
    div_le_div₀ (hnum0.trans hg2) hg2 (by positivity) hden
  linarith

/-! ## The count and its first moment -/

open Classical in
/-- `Y`: the number of configurations `(S, r)` with `D_{S,r}`. -/
noncomputable def Ycount (k : ℕ) (x : St n) : ℝ :=
  ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, ∑ r ∈ Sᶜ, if Dr S r x then (1 : ℝ) else 0

/-- `P(D) = 2^{-(k²+k+1)} β^{n-k-1}`. -/
noncomputable def PD (n k : ℕ) : ℝ := (1 / 2) ^ (k ^ 2 + (k + 1)) * beta k ^ (n - k - 1)

lemma pr_Dr_eq {S : Finset (Fin n)} {r : Fin n} (hr : r ∉ S) :
    pr (1 / 2) (Dr S r) = PD n S.card := by
  rw [pr_Dr hr, card_out hr, PD]

/-- `E[Y] = C(n,k) (n-k) P(D)`. -/
theorem ex_Y_eq (k : ℕ) :
    ex (1 / 2) (Ycount (n := n) k) = n.choose k * (n - k : ℕ) * PD n k := by
  classical
  unfold Ycount
  rw [s055_ex_sum]
  have : ∀ S ∈ (univ : Finset (Fin n)).powersetCard k,
      ex (1 / 2) (fun x => ∑ r ∈ Sᶜ, if Dr S r x then (1 : ℝ) else 0) = (n - k : ℕ) * PD n k := by
    intro S hS
    have hSk : S.card = k := (mem_powersetCard.1 hS).2
    rw [s055_ex_sum]
    rw [Finset.sum_congr rfl fun r hr => by
      rw [s055_ex_ind, pr_Dr_eq (mem_compl.1 hr), hSk]]
    rw [Finset.sum_const, card_compl, Fintype.card_fin, hSk, nsmul_eq_mul]
  rw [Finset.sum_congr rfl this, Finset.sum_const, card_powersetCard, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ## The sum of `W` -/

/-- `Ws(i) = (n-k)² + 2^{i+1}(n-k)(2(k-i)+1) + 4^{i+1}(k-i)²`. -/
noncomputable def Ws (n k i : ℕ) : ℝ :=
  ((n - k : ℕ) : ℝ) ^ 2 + 2 ^ (i + 1) * ((n - k : ℕ) * (2 * (k - i : ℕ) + 1)) +
    4 ^ (i + 1) * ((k - i : ℕ) : ℝ) ^ 2

lemma sum_ind (A : Finset (Fin n)) (P : Fin n → Prop) [DecidablePred P] :
    ∑ r ∈ A, ind (P r) = ((A.filter P).card : ℝ) := by
  rw [Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold ind; by_cases h : P r <;> simp [h]

lemma card_compl_filter_mem {S S' : Finset (Fin n)} (hk : S'.card = S.card) :
    (Sᶜ.filter (· ∈ S')).card = S.card - (S ∩ S').card := by
  have e : Sᶜ.filter (· ∈ S') = S' \ S := by
    ext v; simp [and_comm]
  rw [e, card_sdiff, inter_comm, hk]

theorem sum_Wt_le {S S' : Finset (Fin n)} (hk : S'.card = S.card) :
    ∑ r ∈ Sᶜ, ∑ r' ∈ S'ᶜ, Wt S S' r r' ≤ Ws n S.card (S ∩ S').card := by
  classical
  set k := S.card
  set i := (S ∩ S').card
  have hSc : Sᶜ.card = n - k := by rw [card_compl, Fintype.card_fin]
  have hS'c : S'ᶜ.card = n - k := by rw [card_compl, Fintype.card_fin, hk]
  have hA : (Sᶜ.filter (· ∈ S')).card = k - i := card_compl_filter_mem hk
  have hB : (S'ᶜ.filter (· ∈ S)).card = k - i := by
    rw [card_compl_filter_mem hk.symm, hk, inter_comm]
  -- the four sums
  have s0 : ∑ r ∈ Sᶜ, ∑ r' ∈ S'ᶜ, (1 : ℝ) = ((n - k : ℕ) : ℝ) ^ 2 := by
    simp [hSc, hS'c, sq]
  have s1 : ∑ r ∈ Sᶜ, ∑ r' ∈ S'ᶜ, ind (r = r') ≤ ((n - k : ℕ) : ℝ) := by
    have : ∀ r ∈ Sᶜ, ∑ r' ∈ S'ᶜ, ind (r = r') ≤ 1 := by
      intro r _
      rw [sum_ind]
      have : (S'ᶜ.filter fun r' => r = r').card ≤ 1 := by
        refine card_le_one.2 fun a ha b hb => ?_
        rw [mem_filter] at ha hb; rw [← ha.2, ← hb.2]
      exact_mod_cast this
    calc ∑ r ∈ Sᶜ, ∑ r' ∈ S'ᶜ, ind (r = r') ≤ ∑ _r ∈ Sᶜ, (1 : ℝ) := Finset.sum_le_sum this
      _ = ((n - k : ℕ) : ℝ) := by simp [hSc]
  have s2 : ∑ r ∈ Sᶜ, ∑ r' ∈ S'ᶜ, ind (r ∈ S') = ((k - i : ℕ) : ℝ) * (n - k : ℕ) := by
    rw [Finset.sum_congr rfl (fun r _ => by rw [Finset.sum_const, nsmul_eq_mul, hS'c]),
      ← Finset.mul_sum, sum_ind, hA, mul_comm]
  have s3 : ∑ r ∈ Sᶜ, ∑ r' ∈ S'ᶜ, ind (r' ∈ S) = ((n - k : ℕ) : ℝ) * (k - i : ℕ) := by
    rw [Finset.sum_congr rfl (fun r _ => by rw [sum_ind, hB]), Finset.sum_const, nsmul_eq_mul,
      hSc]
  have s4 : ∑ r ∈ Sᶜ, ∑ r' ∈ S'ᶜ, ind (r ∈ S') * ind (r' ∈ S) =
      ((k - i : ℕ) : ℝ) ^ 2 := by
    rw [Finset.sum_congr rfl (fun r _ => by rw [← Finset.mul_sum, sum_ind, hB]),
      ← Finset.sum_mul, sum_ind, hA, sq]
  have e : ∀ r r', Wt S S' r r' = 1 + 2 ^ (i + 1) * ind (r = r') + 2 ^ (i + 1) * ind (r ∈ S') +
      2 ^ (i + 1) * ind (r' ∈ S) + 4 ^ (i + 1) * (ind (r ∈ S') * ind (r' ∈ S)) := by
    intro r r'; unfold Wt; ring
  have eq : ∑ r ∈ Sᶜ, ∑ r' ∈ S'ᶜ, Wt S S' r r' = ∑ r ∈ Sᶜ, ∑ r' ∈ S'ᶜ, (1 : ℝ) +
      2 ^ (i + 1) * ∑ r ∈ Sᶜ, ∑ r' ∈ S'ᶜ, ind (r = r') +
      2 ^ (i + 1) * ∑ r ∈ Sᶜ, ∑ r' ∈ S'ᶜ, ind (r ∈ S') +
      2 ^ (i + 1) * ∑ r ∈ Sᶜ, ∑ r' ∈ S'ᶜ, ind (r' ∈ S) +
      4 ^ (i + 1) * ∑ r ∈ Sᶜ, ∑ r' ∈ S'ᶜ, ind (r ∈ S') * ind (r' ∈ S) := by
    simp only [e, Finset.sum_add_distrib, Finset.mul_sum]
  rw [eq, s0, s2, s3, s4, Ws]
  have h2 : (0 : ℝ) ≤ 2 ^ (i + 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left s1 h2]

/-! ## The second moment -/

lemma bnd_nonneg' (n k i : ℕ) : 0 ≤ bnd n k i := bnd_nonneg n k i

lemma Ws_nonneg (n k i : ℕ) : 0 ≤ Ws n k i := by unfold Ws; positivity

/-- `c₀ = 1 - 2^{-k}`. -/
noncomputable def c0 (k : ℕ) : ℝ := 1 - (1 / 2) ^ k

lemma c0_pos {k : ℕ} (hk : 1 ≤ k) : 0 < c0 k := by
  unfold c0
  have : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1 / 2 := by norm_num
  linarith

/-- The term of the pair sum. -/
noncomputable def Fterm (n k i : ℕ) : ℝ :=
  (1 / 2) ^ (2 * k + 2) * bnd n k i * Ws n k i / c0 k ^ 2

/-- `E[Y²] ≤ C(n,k) ∑_i C(k,i) C(n-k,k-i) F(i)`. -/
theorem ex_Y2_le (k : ℕ) (hk1 : 1 ≤ k) (hn : 2 * k + 2 ≤ n) :
    ex (1 / 2) (fun x => Ycount (n := n) k x ^ 2) ≤
      n.choose k * ∑ i ∈ range (k + 1),
        (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * Fterm n k i := by
  classical
  set 𝒮 := (univ : Finset (Fin n)).powersetCard k
  have hc0 := c0_pos hk1
  have hsq : ∀ x, Ycount (n := n) k x ^ 2 = ∑ S ∈ 𝒮, ∑ S' ∈ 𝒮, ∑ r ∈ Sᶜ, ∑ r' ∈ S'ᶜ,
      if (Dr S r x ∧ Dr S' r' x) then (1 : ℝ) else 0 := by
    intro x
    unfold Ycount
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun S' _ => ?_
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
    by_cases h1 : Dr S r x <;> by_cases h2 : Dr S' r' x <;> simp [h1, h2]
  simp only [hsq]
  rw [s055_ex_sum]
  have hpair : ∀ S ∈ 𝒮, ∀ S' ∈ 𝒮, ex (1 / 2) (fun x => ∑ r ∈ Sᶜ, ∑ r' ∈ S'ᶜ,
      if (Dr S r x ∧ Dr S' r' x) then (1 : ℝ) else 0) ≤ Fterm n k (S ∩ S').card := by
    intro S hS S' hS'
    have hSk : S.card = k := (mem_powersetCard.1 hS).2
    have hS'k : S'.card = S.card := by rw [(mem_powersetCard.1 hS').2, hSk]
    rw [s055_ex_sum]
    have h1 : ∀ r ∈ Sᶜ, ∀ r' ∈ S'ᶜ, pr (1 / 2) (fun x => Dr S r x ∧ Dr S' r' x) ≤
        (1 / 2) ^ (2 * k + 2) * bnd n k (S ∩ S').card / c0 k ^ 2 * Wt S S' r r' := by
      intro r hr r' hr'
      have := pr_pair (mem_compl.1 hr) (mem_compl.1 hr') hS'k (by rw [hSk]; exact hn)
        (by rw [hSk]; exact hk1)
      rw [hSk] at this
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      unfold c0
      linarith
    calc ∑ r ∈ Sᶜ, ex (1 / 2) (fun x => ∑ r' ∈ S'ᶜ,
          if (Dr S r x ∧ Dr S' r' x) then (1 : ℝ) else 0)
        = ∑ r ∈ Sᶜ, ∑ r' ∈ S'ᶜ, pr (1 / 2) (fun x => Dr S r x ∧ Dr S' r' x) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [s055_ex_sum]
          exact Finset.sum_congr rfl fun r' _ => s055_ex_ind _
      _ ≤ ∑ r ∈ Sᶜ, ∑ r' ∈ S'ᶜ,
          (1 / 2) ^ (2 * k + 2) * bnd n k (S ∩ S').card / c0 k ^ 2 * Wt S S' r r' :=
          Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun r' hr' => h1 r hr r' hr'
      _ = (1 / 2) ^ (2 * k + 2) * bnd n k (S ∩ S').card / c0 k ^ 2 *
          ∑ r ∈ Sᶜ, ∑ r' ∈ S'ᶜ, Wt S S' r r' := by
          rw [Finset.mul_sum]; simp only [Finset.mul_sum]
      _ ≤ (1 / 2) ^ (2 * k + 2) * bnd n k (S ∩ S').card / c0 k ^ 2 *
          Ws n k (S ∩ S').card := by
          have := sum_Wt_le hS'k
          rw [hSk] at this
          have : 0 ≤ (1 / 2 : ℝ) ^ (2 * k + 2) * bnd n k (S ∩ S').card / c0 k ^ 2 := by
            have := bnd_nonneg n k (S ∩ S').card; positivity
          gcongr
      _ = Fterm n k (S ∩ S').card := by unfold Fterm; ring
  have hF0 : ∀ i, 0 ≤ Fterm n k i := fun i => by
    unfold Fterm; have := bnd_nonneg n k i; have := Ws_nonneg n k i; positivity
  calc ∑ S ∈ 𝒮, ex (1 / 2) (fun x => ∑ S' ∈ 𝒮, ∑ r ∈ Sᶜ, ∑ r' ∈ S'ᶜ,
        if (Dr S r x ∧ Dr S' r' x) then (1 : ℝ) else 0)
      ≤ ∑ S ∈ 𝒮, ∑ S' ∈ 𝒮, Fterm n k (S ∩ S').card := by
        refine Finset.sum_le_sum fun S hS => ?_
        rw [s055_ex_sum]
        exact Finset.sum_le_sum fun S' hS' => hpair S hS S' hS'
    _ ≤ ∑ _S ∈ 𝒮, ∑ i ∈ range (k + 1),
          (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * Fterm n k i := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hSk : S.card = k := (mem_powersetCard.1 hS).2
        have := s055_sum_inter_le S (Fterm n k) hF0
        rw [hSk] at this
        exact this
    _ = _ := by
        rw [Finset.sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- `ω_i = Ws(i)/(n-k)²`. -/
noncomputable def om (n k i : ℕ) : ℝ := Ws n k i / ((n - k : ℕ) : ℝ) ^ 2

/-- The ratio bound. -/
noncomputable def ratio222 (n k : ℕ) : ℝ :=
  (∑ i ∈ range (k + 1), om n k i * Tt n k i) / c0 k ^ 2

/-- **`E[Y²] ≤ ratio222 · E[Y]²`.** -/
theorem ex_Y2_le_ratio (k : ℕ) (hk1 : 1 ≤ k) (hn : 2 * k + 2 ≤ n) :
    ex (1 / 2) (fun x => Ycount (n := n) k x ^ 2) ≤
      ratio222 n k * ex (1 / 2) (Ycount (n := n) k) ^ 2 := by
  have hch : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have hnk : (0 : ℝ) < (n - k : ℕ) := by exact_mod_cast (by omega : 0 < n - k)
  have hb := beta_pos k
  have hb1 := beta_le_one k
  have hc := c0_pos hk1
  set EY := ex (1 / 2) (Ycount (n := n) k) with hEY
  have hterm : ∀ i ∈ range (k + 1), (n.choose k : ℝ) *
      ((k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * Fterm n k i) =
      om n k i * Tt n k i * EY ^ 2 * (beta k ^ 2 / c0 k ^ 2) := by
    intro i _
    have hbk : beta k ^ (n - k) = beta k ^ (n - k - 1) * beta k := by
      rw [← pow_succ]; congr 1; omega
    rw [hEY, ex_Y_eq]
    unfold Fterm om Tt PD
    rw [hbk]
    field_simp
    ring
  have hle : ∀ i ∈ range (k + 1), om n k i * Tt n k i * EY ^ 2 * (beta k ^ 2 / c0 k ^ 2) ≤
      om n k i * Tt n k i * EY ^ 2 * (1 / c0 k ^ 2) := by
    intro i _
    have h0 : 0 ≤ om n k i * Tt n k i * EY ^ 2 := by
      unfold om Tt; have := bnd_nonneg n k i; have := Ws_nonneg n k i; positivity
    gcongr
    calc beta k ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hb.le hb1 2
      _ = 1 := by norm_num
  refine (ex_Y2_le k hk1 hn).trans ?_
  rw [Finset.mul_sum, Finset.sum_congr rfl hterm]
  refine (Finset.sum_le_sum hle).trans (le_of_eq ?_)
  rw [ratio222, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

end Modal.S222
