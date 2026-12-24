import Maths.Random.S155Moment
import Maths.Random.S131Lim

/-!
# S155, part 6: the near, swapped and far pairs

* `s155_Wf`, `s155_Wg`: the two conditions of `s155_sum_RQ` (copies of `s131_Wf` and of the
  second half of `s079_W`, with `|T| = b` and with `6M` in place of `4M`);
* `s155_close`: the near and swapped pairs (`s131_close` with `l = true`, so no factor
  `2^{m²}`; `G_κ ∧ Q` implies the event `S1` of `s131_close_pr`);
* `s155_Lam`: the far pairs, `2^{|A ∩ A'|} ≤ θ^{|U ∩ U'|}` with `θ = 2^{(39/40)(L+1)}`.
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

/-- The first condition of `s155_sum_RQ` for `|T| = b`. -/
lemma s155_Wf : ∀ᶠ n : ℕ in atTop,
    (s062j30639 n : ℝ) * (s155b n * (1 / 2 : ℝ) ^ s062k30639 n +
      n * (1 / 4 : ℝ) ^ s062k30639 n) ≤ 1 / 2 := by
  filter_upwards [s155_facts, s154_facts] with n hs hf
  obtain ⟨⟨-, -, -, -, k5⟩, -, ⟨-, b2, -, -, -⟩, ⟨j1, j2⟩, -⟩ := hs
  obtain ⟨hn, hL, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hn4⟩ := hf
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  set L := s059L n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h100' : 100 * L ^ 3 ≤ n := by
    have : L ^ 3 ≤ L ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  set k := s062k30639 n
  set j := s062j30639 n
  set b := s155b n
  set x := (1 / 2 : ℝ) ^ k with hx
  have hx0 : 0 ≤ x := by positivity
  have hnx : (n : ℝ) * x ≤ 3 * L := by nlinarith
  have hj : (j : ℝ) ≤ 2 * L := by linarith
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have hb0 : (0 : ℝ) ≤ b := by positivity
  have h4k : (1 / 4 : ℝ) ^ k = x ^ 2 := by rw [hx, ← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h4k]
  have e1 : (j : ℝ) * (b * x + n * x ^ 2) * n = j * b * (n * x) + j * (n * x) ^ 2 := by ring
  have h1 : (j : ℝ) * (b * x + n * x ^ 2) * n ≤ 24 * L ^ 3 := by
    rw [e1]
    have := mul_le_mul hj b2 hb0 (by linarith)
    have h2 : (j : ℝ) * b * (n * x) ≤ 2 * L * L * (3 * L) :=
      mul_le_mul this hnx (by positivity) (by positivity)
    have h3 : (j : ℝ) * (n * x) ^ 2 ≤ 2 * L * (3 * L) ^ 2 :=
      mul_le_mul hj (pow_le_pow_left₀ (by positivity) hnx 2) (by positivity) (by positivity)
    nlinarith
  rw [← le_div_iff₀ hn0] at h1
  refine h1.trans ?_
  rw [div_le_iff₀ hn0]; nlinarith

/-- The second condition of `s155_sum_RQ` (the second half of `s079_W` with `6M`). -/
lemma s155_Wg : ∀ᶠ n : ℕ in atTop,
    (s062j30639 n : ℝ) * (6 * s062j30639 n * (8 ^ (s062j30639 n / 4) *
      (1 / 2 : ℝ) ^ s062c30639 n) + n * (4 ^ (s062j30639 n / 4) * (1 / 4 : ℝ) ^ s062c30639 n))
      ≤ 1 / 2 := by
  filter_upwards [s062_sizes30639, s059_eventually_L3,
    s062_ev_small 3 (b := 1 / 4) (by norm_num) 240 (c := 1) one_pos] with n hs hL3 hsm
  obtain ⟨-, ⟨-, -, -, -, c5⟩, -, ⟨j1, j2⟩⟩ := hs
  obtain ⟨hn, hL, hnL, -, -⟩ := hL3
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  set L := s059L n with hLdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnL' : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
  have hL0 : 0 < L := by linarith
  set c := s062c30639 n
  set j := s062j30639 n
  have hj : (j : ℝ) ≤ 2 * L := by linarith
  have hj0 : (0 : ℝ) ≤ j := by positivity
  set y := (1 / 2 : ℝ) ^ c with hy
  have hy0 : 0 ≤ y := by positivity
  have hny : (n : ℝ) * y ≤ 2 * L := by nlinarith
  have h4c : (1 / 4 : ℝ) ^ c = y ^ 2 := by rw [hy, ← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h4c]
  have hA1 : (8 : ℝ) ^ (j / 4) ≤ 2 * (2 : ℝ) ^ (3 / 4 * L) := by
    have e : (8 : ℝ) ^ (j / 4) = (2 : ℝ) ^ ((3 * (j / 4) : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, pow_mul]; norm_num
    rw [e]
    have h1 : ((3 * (j / 4) : ℕ) : ℝ) ≤ 3 / 4 * L + 1 := by
      have : 4 * (3 * (j / 4)) ≤ 3 * j := by omega
      have : (4 * (3 * (j / 4) : ℕ) : ℝ) ≤ 3 * j := by exact_mod_cast this
      push_cast at this ⊢; linarith
    calc (2 : ℝ) ^ ((3 * (j / 4) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (3 / 4 * L + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      _ = 2 * (2 : ℝ) ^ (3 / 4 * L) := by rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
  have hA2 : (4 : ℝ) ^ (j / 4) ≤ 2 * (2 : ℝ) ^ (1 / 2 * L) := by
    have e : (4 : ℝ) ^ (j / 4) = (2 : ℝ) ^ ((2 * (j / 4) : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, pow_mul]; norm_num
    rw [e]
    have h1 : ((2 * (j / 4) : ℕ) : ℝ) ≤ 1 / 2 * L + 1 := by
      have : 4 * (2 * (j / 4)) ≤ 2 * j := by omega
      have : (4 * (2 * (j / 4) : ℕ) : ℝ) ≤ 2 * j := by exact_mod_cast this
      push_cast at this ⊢; linarith
    calc (2 : ℝ) ^ ((2 * (j / 4) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (1 / 2 * L + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      _ = 2 * (2 : ℝ) ^ (1 / 2 * L) := by rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
  have hA10 : (0 : ℝ) ≤ (8 : ℝ) ^ (j / 4) := by positivity
  have hA20 : (0 : ℝ) ≤ (4 : ℝ) ^ (j / 4) := by positivity
  have hinv : (n : ℝ)⁻¹ = (2 : ℝ) ^ (-L) := s062_inv_n hn
  have hy' : y ≤ 2 * L * (2 : ℝ) ^ (-L) := by
    rw [← hinv, ← div_eq_mul_inv, le_div_iff₀ hn0]; linarith
  have e2 : (2 : ℝ) ^ (3 / 4 * L) * (2 : ℝ) ^ (-L) = (2 : ℝ) ^ (-(1 / 4 * L)) := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  have e3 : (n : ℝ) * (2 : ℝ) ^ (1 / 2 * L) * ((2 : ℝ) ^ (-L)) ^ 2 =
      (2 : ℝ) ^ (-(1 / 2 * L)) := by
    rw [hnL', ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num),
      ← Real.rpow_add (by norm_num)]; ring_nf
  have e4 : (2 : ℝ) ^ (-(1 / 2 * L)) ≤ (2 : ℝ) ^ (-(1 / 4 * L)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hP : (0 : ℝ) ≤ (2 : ℝ) ^ (-L) := by positivity
  have hT1 : (j : ℝ) * (6 * j * (8 ^ (j / 4) * y)) ≤
      96 * (L ^ 3 * (2 : ℝ) ^ (-(1 / 4 * L))) := by
    calc (j : ℝ) * (6 * j * (8 ^ (j / 4) * y))
        ≤ (2 * L) * (6 * (2 * L) * ((2 * (2 : ℝ) ^ (3 / 4 * L)) *
            (2 * L * (2 : ℝ) ^ (-L)))) := by
          gcongr
      _ = 96 * (L ^ 3 * ((2 : ℝ) ^ (3 / 4 * L) * (2 : ℝ) ^ (-L))) := by ring
      _ = _ := by rw [e2]
  have hT2 : (j : ℝ) * (n * (4 ^ (j / 4) * y ^ 2)) ≤
      16 * (L ^ 3 * (2 : ℝ) ^ (-(1 / 4 * L))) := by
    calc (j : ℝ) * (n * (4 ^ (j / 4) * y ^ 2))
        ≤ (2 * L) * (n * ((2 * (2 : ℝ) ^ (1 / 2 * L)) * (2 * L * (2 : ℝ) ^ (-L)) ^ 2)) := by
          gcongr
      _ = 16 * (L ^ 3 * ((n : ℝ) * (2 : ℝ) ^ (1 / 2 * L) * ((2 : ℝ) ^ (-L)) ^ 2)) := by ring
      _ = 16 * (L ^ 3 * (2 : ℝ) ^ (-(1 / 2 * L))) := by rw [e3]
      _ ≤ _ := by gcongr
  have : 240 * (L ^ 3 * (2 : ℝ) ^ (-(1 / 4 * L))) ≤ 1 := hsm
  nlinarith

lemma s155_A_eq {n : ℕ} (ω : Fin 4 → Finset (Fin n)) : s131A false true ω = s079A false ω := by
  simp [s131A]

/-- **The near and swapped pairs** of one configuration. -/
lemma s155_close : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s155Dn n).s,
    ∑ ω' ∈ (s062Cfg n (s155Dn n).s).filter (fun ω' => ¬ s079far (s062j30639 n) ω ω'),
      pr (1 / 2) (fun x => (s155Dn n).Good ω x ∧ (s155Dn n).Good ω' x) ≤
        pr (1 / 2) ((s155Dn n).Good ω) * s155Cl n := by
  filter_upwards [s155_facts, s154_facts, s155_Wf, s155_Wg, s155_pi, s155_ι_half,
    s155_e0_facts] with n hs hf hWf hWg hπ hι he
  obtain ⟨⟨k1, k2, -, -, -⟩, ⟨c1, c2, -, -, -⟩, ⟨b1, b2, -, -, -⟩, ⟨j1, j2⟩, hc, -, ht, ht5,
    -⟩ := hs
  obtain ⟨hn, hL, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hn4⟩ := hf
  set k := s062k30639 n
  set c := s062c30639 n
  set b := s155b n
  set m := s154m n
  set j := s062j30639 n
  have hj1 : 1 ≤ j := by
    have : (1 : ℝ) ≤ j := by linarith
    exact_mod_cast this
  have hcj : c ≤ j := by
    have : (c : ℝ) ≤ j := by linarith
    exact_mod_cast this
  have hbj : b ≤ j := by
    have : (b : ℝ) ≤ j := by linarith
    exact_mod_cast this
  have htt : s155t n = k + c + b + m := rfl
  have hUM : k + c + b + m ≤ 6 * j := by rw [← htt]; omega
  have hck : k + c + b + m + (c + k) ≤ n := by
    have : ((k + c + b + m + (c + k) : ℕ) : ℝ) ≤ n := by
      have h1 : ((k + c + b + m : ℕ) : ℝ) ≤ 9 / 2 * s059L n + 1 := by rw [← htt]; exact ht
      have : s059L n ≤ s059L n ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
      push_cast at h1 ⊢; linarith
    exact_mod_cast this
  set e0 := s155e0 n with he0
  have he0pos : 0 < e0 := he.1
  have hιpos : 0 < s155ι n := by linarith
  intro ω hω
  have hω4 : ω ∈ s062Cfg n ![k, c, b, m] := hω
  have hA : (s131A false true ω).card = s155αn n := s131_card_A false true hω4
  have hside : ∀ xi yi : Fin 4, (xi = 1 ∧ yi = 0) ∨ (xi = 0 ∧ yi = 1) →
      ∑ ω' ∈ (s062Cfg n (s155Dn n).s).filter (fun ω' => 3 * j < 4 * (ω xi ∩ ω' 1).card),
        pr (1 / 2) (fun x => (s155Dn n).Good ω x ∧ (s155Dn n).Good ω' x) ≤
      pr (1 / 2) ((s155Dn n).Good ω) * ((s155ι n)⁻¹ * e0⁻¹ ^ (c + k) * (4 * j)) := by
    intro xi yi hxy
    have h1 := s131_close_pr (a := false) (l := true) hω4 (xi := xi) (M := j) hck
    have h2 := s155_sum_RQ (a := false) hω4 hxy hj1 hc hcj hbj hUM hWf hWg
    have h2' : ∑ RQ ∈ s079PX ω xi c k j, (1 / 2 : ℝ) ^ (s079K RQ.1 RQ.2 \ s131A false true ω).card
        ≤ 4 * j := by
      rw [s155_A_eq]; exact h2
    have h0 : ∑ ω' ∈ (s062Cfg n (s155Dn n).s).filter (fun ω' => 3 * j < 4 * (ω xi ∩ ω' 1).card),
        pr (1 / 2) (fun x => (s155Dn n).Good ω x ∧ (s155Dn n).Good ω' x) ≤
        ∑ ω' ∈ (s062Cfg n ![k, c, b, m]).filter (fun ω' => 3 * j < 4 * (ω xi ∩ ω' 1).card),
        pr (1 / 2) (fun x => s131Good false true ω x ∧ s131Good false true ω' x) := by
      refine Finset.sum_le_sum fun ω' hω' => pr_mono (by norm_num) (by norm_num) ?_
      intro x hx
      have hω'4 : ω' ∈ s062Cfg n ![k, c, b, m] := (mem_filter.1 hω').1
      exact ⟨s155_good_S1 hω4 hx.1, s155_good_S1 hω'4 hx.2⟩
    refine h0.trans (h1.trans ?_)
    rw [hA]
    have hπω : (1 - 1 / 2 : ℝ) ^ s155αn n * s155ι n * e0 ^ (n - (k + c + b + m)) ≤
        pr (1 / 2) ((s155Dn n).Good ω) := by
      have := hπ ω hω; rw [s155_sum_s] at this; exact this
    have h12 : (1 / 2 : ℝ) ^ s155αn n = (1 - 1 / 2 : ℝ) ^ s155αn n := by norm_num
    rw [h12]
    change (1 - 1 / 2 : ℝ) ^ s155αn n * e0 ^ (n - (k + c + b + m) - (c + k)) * _ ≤ _
    have hsplit : e0 ^ (n - (k + c + b + m)) =
        e0 ^ (n - (k + c + b + m) - (c + k)) * e0 ^ (c + k) := by
      rw [← pow_add]; congr 1; omega
    have hπω' : (1 - 1 / 2 : ℝ) ^ s155αn n * s155ι n *
        e0 ^ (n - (k + c + b + m) - (c + k)) * e0 ^ (c + k) ≤
        pr (1 / 2) ((s155Dn n).Good ω) := by
      calc _ = (1 - 1 / 2 : ℝ) ^ s155αn n * s155ι n * e0 ^ (n - (k + c + b + m)) := by
            rw [hsplit]; ring
        _ ≤ _ := hπω
    have hpow : 0 < e0 ^ (c + k) := pow_pos he0pos _
    calc (1 - 1 / 2 : ℝ) ^ s155αn n * e0 ^ (n - (k + c + b + m) - (c + k)) *
          ∑ RQ ∈ s079PX ω xi c k j, (1 / 2 : ℝ) ^ (s079K RQ.1 RQ.2 \ s131A false true ω).card
        ≤ (1 - 1 / 2 : ℝ) ^ s155αn n * e0 ^ (n - (k + c + b + m) - (c + k)) * (4 * j) :=
          mul_le_mul_of_nonneg_left h2' (by positivity)
      _ = ((1 - 1 / 2 : ℝ) ^ s155αn n * s155ι n *
            e0 ^ (n - (k + c + b + m) - (c + k)) * e0 ^ (c + k)) *
            ((s155ι n)⁻¹ * e0⁻¹ ^ (c + k) * (4 * j)) := by
          have h1 : s155ι n * (s155ι n)⁻¹ = 1 := mul_inv_cancel₀ hιpos.ne'
          have h2 : e0 ^ (c + k) * e0⁻¹ ^ (c + k) = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ he0pos.ne', one_pow]
          calc _ = (1 - 1 / 2 : ℝ) ^ s155αn n * e0 ^ (n - (k + c + b + m) - (c + k)) *
                (4 * j) * ((s155ι n * (s155ι n)⁻¹) * (e0 ^ (c + k) * e0⁻¹ ^ (c + k))) := by
                rw [h1, h2]; ring
            _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hπω' (by positivity)
  have hsub : (s062Cfg n (s155Dn n).s).filter (fun ω' => ¬ s079far j ω ω') ⊆
      (s062Cfg n (s155Dn n).s).filter (fun ω' => 3 * j < 4 * (ω 1 ∩ ω' 1).card) ∪
        (s062Cfg n (s155Dn n).s).filter (fun ω' => 3 * j < 4 * (ω 0 ∩ ω' 1).card) := by
    intro ω' h
    simp only [mem_filter, mem_union, s079far, not_and_or, not_le] at h ⊢
    rcases h with ⟨h1, h2 | h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  set f : (Fin 4 → Finset (Fin n)) → ℝ :=
    fun ω' => pr (1 / 2) (fun x => (s155Dn n).Good ω x ∧ (s155Dn n).Good ω' x) with hfdef
  have hf0 : ∀ ω', 0 ≤ f ω' := fun _ => pr_nonneg (by norm_num) (by norm_num) _
  set S1 := (s062Cfg n (s155Dn n).s).filter (fun ω' => 3 * j < 4 * (ω 1 ∩ ω' 1).card)
  set S0 := (s062Cfg n (s155Dn n).s).filter (fun ω' => 3 * j < 4 * (ω 0 ∩ ω' 1).card)
  have hu := Finset.sum_union_inter (s₁ := S1) (s₂ := S0) (f := f)
  have hi0 : 0 ≤ ∑ ω' ∈ S1 ∩ S0, f ω' := Finset.sum_nonneg fun ω' _ => hf0 ω'
  have hR : ∑ ω' ∈ S1, f ω' ≤ pr (1 / 2) ((s155Dn n).Good ω) *
      ((s155ι n)⁻¹ * e0⁻¹ ^ (c + k) * (4 * j)) := hside 1 0 (Or.inl ⟨rfl, rfl⟩)
  have hQ : ∑ ω' ∈ S0, f ω' ≤ pr (1 / 2) ((s155Dn n).Good ω) *
      ((s155ι n)⁻¹ * e0⁻¹ ^ (c + k) * (4 * j)) := hside 0 1 (Or.inr ⟨rfl, rfl⟩)
  have hmono : ∑ ω' ∈ (s062Cfg n (s155Dn n).s).filter (fun ω' => ¬ s079far j ω ω'), f ω' ≤
      ∑ ω' ∈ S1 ∪ S0, f ω' := Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω' _ _ => hf0 ω'
  unfold s155Cl
  change ∑ ω' ∈ (s062Cfg n (s155Dn n).s).filter (fun ω' => ¬ s079far j ω ω'), f ω' ≤
    pr (1 / 2) ((s155Dn n).Good ω) * (8 * j * (s155ι n)⁻¹ * e0⁻¹ ^ (c + k))
  have e8 : pr (1 / 2) ((s155Dn n).Good ω) * (8 * j * (s155ι n)⁻¹ * e0⁻¹ ^ (c + k)) =
      2 * (pr (1 / 2) ((s155Dn n).Good ω) * ((s155ι n)⁻¹ * e0⁻¹ ^ (c + k) * (4 * j))) := by
    ring
  rw [e8]
  linarith

/-- **The far pairs**: `2^{|A ∩ A'|} ≤ θ^{|U ∩ U'|}` with `θ = 2^{(39/40)(L+1)}`. -/
lemma s155_Lam : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s155Dn n).s,
    ∀ ω' ∈ s062Cfg n (s155Dn n).s, s079far (s062j30639 n) ω ω' →
      (2 : ℝ) ^ ((s155Dn n).A ω ∩ (s155Dn n).A ω').card ≤
        s123θ (39 / 40) n ^ (s062U ω ∩ s062U ω').card := by
  filter_upwards [s155_facts] with n hs
  obtain ⟨⟨-, k2, -, -, -⟩, ⟨-, c2, -, -, -⟩, ⟨-, b2, -, -, -⟩, ⟨j1, j2⟩, -, -, -, ht5, -⟩ := hs
  intro ω hω ω' hω' hfar
  have hM : ∀ i, i ≠ 3 → (s155Dn n).s i ≤ s062j30639 n := by
    intro i hi
    have hk : s062k30639 n ≤ s062j30639 n := by
      have : (s062k30639 n : ℝ) ≤ s062j30639 n := by linarith
      exact_mod_cast this
    have hc : s062c30639 n ≤ s062j30639 n := by
      have : (s062c30639 n : ℝ) ≤ s062j30639 n := by linarith
      exact_mod_cast this
    have hb : s155b n ≤ s062j30639 n := by
      have : (s155b n : ℝ) ≤ s062j30639 n := by linarith
      exact_mod_cast this
    fin_cases i
    · exact hk
    · exact hc
    · exact hb
    · exact absurd rfl hi
  have hU5 : ∑ i, (s155Dn n).s i ≤ 5 * s062j30639 n := by rw [s155_sum_s]; exact ht5
  have h := s155_far_Lam hω hω' hM hU5 hfar.1 hfar.2
  have hAeq : ∀ ω'' : Fin 4 → Finset (Fin n), (s155Dn n).A ω'' = s079A false ω'' :=
    fun ω'' => s155_A_eq ω''
  rw [hAeq, hAeq]
  set Λ := (s079A false ω ∩ s079A false ω').card
  set σ := (s062U ω ∩ s062U ω').card
  have hΛ : (Λ : ℝ) ≤ 39 / 40 * (s059L n + 1) * σ := by
    have : (s062j30639 n : ℝ) ≤ s059L n + 1 := j2
    have : (0 : ℝ) ≤ σ := by positivity
    nlinarith
  unfold s123θ
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hΛ

end Modal.Random
