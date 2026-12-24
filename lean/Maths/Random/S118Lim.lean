import Maths.Random.S118Ev
import Maths.Random.S118Frame

/-!
# S118, part 5: Theorem 118 at `p = 1/2`

`s118_present`: under `S118Hyp` the frame is present. The second moment of `W` (the number of
triples `ω = (R, Q, T)` with `G_ω` and stage 0) is Theorem 79's generic
`s079_present_half` with the data `s118Dn` (`S118Core.lean`, `S118Size.lean`):

* far pairs (`4|R ∩ R'| ≤ 3M` and `4|Q ∩ R'| ≤ 3M`): Lemma 80 with `V = ∅`, i.e. S79's
  `s079_far_Lam` for the sizes `![k, c, b, 0]` (all at most `M = ⌈L⌉`);
* near and swapped pairs: uniqueness (`R` determines the triple), the device and S79's sums
  `s079_sum_RQ` (with `|V| = 0`), `≤ Pr(Good ω) · 8M ι⁻¹ e₀^{-(c+k)}`;
* `E_low ≥ e^{L/5 - 13 ln L - 31}` (`s118_Elow_ge`), so `Cl / E_low → 0`.

`W > 0` and the event `s132Ev` of step 3 (`S118Ev.lean`) give a partition (`s118_mapsOnto`).
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

/-! ## The hypotheses of `s079_present_half` -/

lemma s118_valid (n : ℕ) : S079Valid (s118Dn n) where
  rq_inj := s118_rq_inj
  A_sub := s079_A_sub true
  good_A := fun _ _ _ hG i hi => hG.1.1 i hi
  good_E := fun _ _ _ hG _ hv => s118_good_E hG.1 hv

lemma s118_sum_s (n : ℕ) : ∑ i, (s118Dn n).s i = s118t n := by
  simp [s118Dn, s118D, s118t, Fin.sum_univ_four]

/-- **The probability of one configuration.** -/
lemma s118_pi : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s118Dn n).s,
    (1 - 1 / 2 : ℝ) ^ s118αn n * s118ι n * s062e0 (1 - 1 / 2) (s118Dn n).s (s118Dn n).rq ^
      (n - ∑ i, (s118Dn n).s i) ≤ pr (1 / 2) ((s118Dn n).Good ω) := by
  filter_upwards [s118_eps, s062_ev_small 2 (b := 1) one_pos 3 (c := 1) one_pos,
    s059_tendsto_L.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hε h3 hL hn
  have hinv := s062_inv_n hn
  have hε1 : 3 * s059L n / n ≤ 1 := by
    rw [div_eq_mul_inv, hinv]
    have : 3 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n))) ≤ 1 := h3
    simp only [one_mul] at this
    have h : s059L n ≤ s059L n ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-s059L n))
    linarith
  intro ω hω
  have h := s118_pr_ge (k := s062k30639 n) (c := s062c30639 n) (b := s118b n) hω hε
    (by have := hL; positivity) hε1
  rw [s118_sum_s]
  refine le_trans (le_of_eq ?_) h
  have hs : (s118Dn n).s = ![s062k30639 n, s062c30639 n, s118b n, 0] := rfl
  have hrq : (s118Dn n).rq = s118rq := rfl
  rw [hs, hrq]
  unfold s118ι s118αn s118α s118t
  ring

/-- **The far pairs**: `2^{|A ∩ A'|} ≤ θ^{|U ∩ U'|}`. -/
lemma s118_Lam : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s118Dn n).s,
    ∀ ω' ∈ s062Cfg n (s118Dn n).s, s079far (s062j30639 n) ω ω' →
      (2 : ℝ) ^ ((s118Dn n).A ω ∩ (s118Dn n).A ω').card ≤
        s079θ n ^ (s062U ω ∩ s062U ω').card := by
  filter_upwards [s062_sizes30639, s118_t_le] with n hs ht
  obtain ⟨-, -, -, ⟨-, j2⟩⟩ := hs
  obtain ⟨-, hbj, hkj, hcj⟩ := ht
  intro ω hω ω' hω' hfar
  have hM : ∀ i, (s118Dn n).s i ≤ s062j30639 n := by
    intro i; fin_cases i
    exacts [hkj, hcj, hbj, Nat.zero_le _]
  have h := s079_far_Lam true hω hω' hM hfar.1 hfar.2
  set Λ := ((s118Dn n).A ω ∩ (s118Dn n).A ω').card
  set σ := (s062U ω ∩ s062U ω').card
  have hΛ : (Λ : ℝ) ≤ 31 / 32 * (s059L n + 1) * σ := by
    have : (s062j30639 n : ℝ) ≤ s059L n + 1 := j2.le
    have : (0 : ℝ) ≤ σ := by positivity
    change 32 * (Λ : ℝ) ≤ 31 * s062j30639 n * σ at h
    nlinarith
  unfold s079θ
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hΛ

/-- `|T| = b` is at most frame 30639's `|T|`. -/
lemma s118_b_le : ∀ᶠ n : ℕ in atTop, s118b n ≤ s062b30639 n := by
  filter_upwards [s062_sizes30639, s118_b_facts, s059_tendsto_L.eventually_ge_atTop 16]
    with n hs hb hL
  obtain ⟨-, -, ⟨-, -, b3, -, -⟩, -⟩ := hs
  obtain ⟨-, b2, -, -⟩ := hb
  have hL0 : 0 < s059L n := by linarith
  have h8 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < s059L n / 8)
  rw [Real.log_div hL0.ne' (by norm_num)] at h8
  have : Real.log 8 ≤ 3 := by
    have : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9; linarith
  have : (s118b n : ℝ) ≤ s062b30639 n := by linarith
  exact_mod_cast this

/-- **The near and swapped pairs** of one configuration. -/
lemma s118_close : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s118Dn n).s,
    ∑ ω' ∈ (s062Cfg n (s118Dn n).s).filter (fun ω' => ¬ s079far (s062j30639 n) ω ω'),
      pr (1 / 2) (fun x => (s118Dn n).Good ω x ∧ (s118Dn n).Good ω' x) ≤
        pr (1 / 2) ((s118Dn n).Good ω) * s118Cl n := by
  filter_upwards [s062_sizes30639, s059_eventually_L3, s079_c_eq, s079_W, s118_pi, s118_ι_half,
    s118_t_le, s118_b_le, s118_e0_facts] with n hs hL3 hc hW hπ hι ht hbb he
  obtain ⟨⟨k1, k2, -, -, -⟩, ⟨c1, c2, -, -, -⟩, -, ⟨j1, j2⟩⟩ := hs
  obtain ⟨hn, hL, -, hnL, -⟩ := hL3
  obtain ⟨ht3, hbj, hkj, hcj⟩ := ht
  set k := s062k30639 n
  set c := s062c30639 n
  set b := s118b n
  set j := s062j30639 n
  have hj1 : 1 ≤ j := by
    have : (1 : ℝ) ≤ j := by linarith
    exact_mod_cast this
  have hck : k + c + b + (c + k) ≤ n := by
    have hb' : (b : ℝ) ≤ j := by exact_mod_cast hbj
    have : ((k + c + b + (c + k) : ℕ) : ℝ) ≤ n := by push_cast; nlinarith
    exact_mod_cast this
  set e0 := s118e0 n with he0
  have he0pos : 0 < e0 := he.1
  have hιpos : 0 < s118ι n := by linarith
  -- `hWf` with `b ≤ b(30639)`
  have hWf : (j : ℝ) * (b * (1 / 2 : ℝ) ^ k + n * (1 / 4 : ℝ) ^ k) ≤ 1 / 2 := by
    refine le_trans ?_ hW.1
    have : (b : ℝ) ≤ s062b30639 n := by exact_mod_cast hbb
    gcongr
  intro ω hω
  have hω4 : ω ∈ s062Cfg n ![k, c, b, 0] := hω
  have hA : (s079A true ω).card = s118α k c b := by
    rw [s079_card_A true hω4]; simp [s118α]
  have hside : ∀ xi yi : Fin 4, (xi = 1 ∧ yi = 0) ∨ (xi = 0 ∧ yi = 1) →
      ∑ ω' ∈ (s062Cfg n (s118Dn n).s).filter (fun ω' => 3 * j < 4 * (ω xi ∩ ω' 1).card),
        pr (1 / 2) (fun x => s118Good ω x ∧ s118Good ω' x) ≤
      pr (1 / 2) ((s118Dn n).Good ω) * ((s118ι n)⁻¹ * e0⁻¹ ^ (c + k) * (4 * j)) := by
    intro xi yi hxy
    have h1 := s118_close_pr hω4 (xi := xi) (M := j) hck
    have h2 := s079_sum_RQ (a := true) hω4 hxy hj1 hc hcj hbj (Nat.zero_le _) hWf hW.2
    refine h1.trans ?_
    rw [hA]
    have hπω : (1 - 1 / 2 : ℝ) ^ s118α k c b * s118ι n * e0 ^ (n - (k + c + b)) ≤
        pr (1 / 2) ((s118Dn n).Good ω) := by
      have := hπ ω hω; rw [s118_sum_s] at this; exact this
    have h12 : (1 / 2 : ℝ) ^ s118α k c b = (1 - 1 / 2 : ℝ) ^ s118α k c b := by norm_num
    rw [h12]
    change (1 - 1 / 2 : ℝ) ^ s118α k c b * e0 ^ (n - (k + c + b) - (c + k)) * _ ≤ _
    have hsplit : e0 ^ (n - (k + c + b)) =
        e0 ^ (n - (k + c + b) - (c + k)) * e0 ^ (c + k) := by
      rw [← pow_add]; congr 1; omega
    have hπω' : (1 - 1 / 2 : ℝ) ^ s118α k c b * s118ι n *
        e0 ^ (n - (k + c + b) - (c + k)) * e0 ^ (c + k) ≤
        pr (1 / 2) ((s118Dn n).Good ω) := by
      calc _ = (1 - 1 / 2 : ℝ) ^ s118α k c b * s118ι n * e0 ^ (n - (k + c + b)) := by
            rw [hsplit]; ring
        _ ≤ _ := hπω
    have hpow : 0 < e0 ^ (c + k) := pow_pos he0pos _
    calc (1 - 1 / 2 : ℝ) ^ s118α k c b * e0 ^ (n - (k + c + b) - (c + k)) *
          ∑ RQ ∈ s079PX ω xi c k j, (1 / 2 : ℝ) ^ (s079K RQ.1 RQ.2 \ s079A true ω).card
        ≤ (1 - 1 / 2 : ℝ) ^ s118α k c b * e0 ^ (n - (k + c + b) - (c + k)) * (4 * j) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ((1 - 1 / 2 : ℝ) ^ s118α k c b * s118ι n * e0 ^ (n - (k + c + b) - (c + k)) *
            e0 ^ (c + k)) * ((s118ι n)⁻¹ * e0⁻¹ ^ (c + k) * (4 * j)) := by
          have h1 : s118ι n * (s118ι n)⁻¹ = 1 := mul_inv_cancel₀ hιpos.ne'
          have h2 : e0 ^ (c + k) * e0⁻¹ ^ (c + k) = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ he0pos.ne', one_pow]
          calc _ = (1 - 1 / 2 : ℝ) ^ s118α k c b * e0 ^ (n - (k + c + b) - (c + k)) *
                (4 * j) * ((s118ι n * (s118ι n)⁻¹) * (e0 ^ (c + k) * e0⁻¹ ^ (c + k))) := by
                rw [h1, h2]; ring
            _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hπω' (by positivity)
  have hsub : (s062Cfg n (s118Dn n).s).filter (fun ω' => ¬ s079far j ω ω') ⊆
      (s062Cfg n (s118Dn n).s).filter (fun ω' => 3 * j < 4 * (ω 1 ∩ ω' 1).card) ∪
        (s062Cfg n (s118Dn n).s).filter (fun ω' => 3 * j < 4 * (ω 0 ∩ ω' 1).card) := by
    intro ω' h
    simp only [mem_filter, mem_union, s079far, not_and_or, not_le] at h ⊢
    rcases h with ⟨h1, h2 | h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  set f : (Fin 4 → Finset (Fin n)) → ℝ :=
    fun ω' => pr (1 / 2) (fun x => s118Good ω x ∧ s118Good ω' x) with hfdef
  have hf0 : ∀ ω', 0 ≤ f ω' := fun _ => pr_nonneg (by norm_num) (by norm_num) _
  set S1 := (s062Cfg n (s118Dn n).s).filter (fun ω' => 3 * j < 4 * (ω 1 ∩ ω' 1).card)
  set S0 := (s062Cfg n (s118Dn n).s).filter (fun ω' => 3 * j < 4 * (ω 0 ∩ ω' 1).card)
  have hu := Finset.sum_union_inter (s₁ := S1) (s₂ := S0) (f := f)
  have hi0 : 0 ≤ ∑ ω' ∈ S1 ∩ S0, f ω' := Finset.sum_nonneg fun ω' _ => hf0 ω'
  have hR : ∑ ω' ∈ S1, f ω' ≤ pr (1 / 2) ((s118Dn n).Good ω) *
      ((s118ι n)⁻¹ * e0⁻¹ ^ (c + k) * (4 * j)) := hside 1 0 (Or.inl ⟨rfl, rfl⟩)
  have hQ : ∑ ω' ∈ S0, f ω' ≤ pr (1 / 2) ((s118Dn n).Good ω) *
      ((s118ι n)⁻¹ * e0⁻¹ ^ (c + k) * (4 * j)) := hside 0 1 (Or.inr ⟨rfl, rfl⟩)
  have hmono : ∑ ω' ∈ (s062Cfg n (s118Dn n).s).filter (fun ω' => ¬ s079far j ω ω'), f ω' ≤
      ∑ ω' ∈ S1 ∪ S0, f ω' := Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω' _ _ => hf0 ω'
  unfold s118Cl
  change ∑ ω' ∈ (s062Cfg n (s118Dn n).s).filter (fun ω' => ¬ s079far j ω ω'), f ω' ≤
    pr (1 / 2) ((s118Dn n).Good ω) * (8 * j * (s118ι n)⁻¹ * e0⁻¹ ^ (c + k))
  have e8 : pr (1 / 2) ((s118Dn n).Good ω) * (8 * j * (s118ι n)⁻¹ * e0⁻¹ ^ (c + k)) =
      2 * (pr (1 / 2) ((s118Dn n).Good ω) * ((s118ι n)⁻¹ * e0⁻¹ ^ (c + k) * (4 * j))) := by
    ring
  rw [e8]
  linarith

/-! ## Theorem 118 -/

variable {m : ℕ} {RF : Option (Fin m) → Option (Fin m) → Prop} {P : S118D m}

/-- A good triple and the event of step 3 give a partition. -/
lemma s118_map (H : S118Hyp RF P) : ∀ᶠ n : ℕ in atTop, ∀ x,
    ∀ ω ∈ s062Cfg n (s118Dn n).s, (s118Dn n).Good ω x →
      s132Ev m (n / (m + 1)) (s118b n) (s062k30639 n + s062c30639 n) x →
      Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RF := by
  filter_upwards [s062_sizes30639, s118_b_facts] with n hs hb
  obtain ⟨⟨k1, -, -, -, -⟩, ⟨c1, -, -, -, -⟩, -, -⟩ := hs
  obtain ⟨b1, -, -, -⟩ := hb
  intro x ω hω hG hE
  have hω4 : ω ∈ s062Cfg n ![s062k30639 n, s062c30639 n, s118b n, 0] := hω
  obtain ⟨c0', c1', c2', -, d01, d02, -, d12, -⟩ := s062_cfg4 hω4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at c0' c1' c2'
  have hV := s118_V_empty hω4
  obtain ⟨hGc, hS0⟩ := hG
  refine s118_mapsOnto H (R := ω 1) (Q := ω 0) (T := ω 2)
    (Finset.disjoint_left.2 fun v h1 h0 => d01 v h0 h1)
    (Finset.disjoint_left.2 fun v h1 h2 => d12 v h1 h2)
    (Finset.disjoint_left.2 fun v h0 h2 => d02 v h0 h2)
    (Finset.card_pos.1 (by rw [c1']; omega)) (Finset.card_pos.1 (by rw [c0']; omega))
    (Finset.card_pos.1 (by rw [c2']; omega)) c2' (by rw [c1', c0', add_comm]) ?_ ?_ ?_ ?_ ?_ ?_
    hE
  · intro u hu v hv; exact s118_forb hGc (s079_mem_A.2 (Or.inl ⟨hu, hv⟩))
  · intro u hu v hv; exact s118_forb hGc (s079_mem_A.2 (Or.inr (Or.inl ⟨hu, hv⟩)))
  · intro u hu v hv; exact s118_forb hGc (s079_mem_A.2 (Or.inr (Or.inr (Or.inl ⟨hu, hv⟩))))
  · intro u hu; exact s118_hit1 hGc hu
  · intro u h1 h2; exact s118_hit0 hGc h1 h2
  · intro u hu
    refine hS0 u (s062_mem_U4.2 ?_)
    rcases hu with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))

/-- **Theorem 118**: under `S118Hyp`, the frame is present at `p = 1/2`. -/
theorem s118_present (H : S118Hyp RF P) : Modal.Present (1 / 2) RF := by
  refine s079_present_half (m := 4) (R := 2) RF s118Dn
    (fun n x => s132Ev m (n / (m + 1)) (s118b n) (s062k30639 n + s062c30639 n) x)
    s118αn s118ι s118Cl (fun n => s079far (s062j30639 n)) (K := 5) (by norm_num)
    (Eventually.of_forall s118_valid) ?_
    (s118_ι_half.mono fun n h => by linarith) s118_ι_tendsto s118_pi ?_ ?_ s118_Lam ?_
    s118_close ?_ s118_ClE (s118_map H) (s118_notEv_tendsto m)
  · exact Eventually.of_forall fun n ω hω => by
      rw [show (s118Dn n).A ω = s079A true ω from rfl, s079_card_A true hω]
      simp [s118αn, s118α]
  · filter_upwards [s118_t_le, eventually_ge_atTop 1] with n ht hn
    rw [s118_sum_s]
    have : 0 ≤ s059L n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
    linarith [ht.1]
  · filter_upwards [s118_eps, eventually_ge_atTop 1] with n hε hn r
    refine (hε r).trans ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have : 0 ≤ s059L n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
    exact div_le_div_of_nonneg_right (by linarith) hn0.le
  · filter_upwards [s118_Cl_le] with n h; exact h.1
  · filter_upwards [s118_Elow_ge] with n h
    exact lt_of_lt_of_le (Real.exp_pos _) h

end Modal.Random
