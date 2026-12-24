import Maths.Random.S131Ev
import Maths.Random.S131Frame

/-!
# S131, part 5: Theorem 131 at `p = 1/2`

`s131_present`: under `S131Hyp` the frame is present. The second moment of `W` (the number of
configurations `ω = (Q, R, T, V)` with `G_ω` and stage 1) is Theorem 79's generic
`s079_present_half` with the data `s131Dn a l` (`S131Core.lean`, `S131Size.lean`):

* far pairs (`4|R ∩ R'| ≤ 3M` and `4|Q ∩ R'| ≤ 3M`): Lemma 80 and `|V ∩ U'|² ≤ y |U ∩ U'|`
  (`s131_far_Lam`), `400 y ≤ M`;
* near and swapped pairs: uniqueness (`R` determines the configuration), the device and S79's
  sums `s079_sum_RQ`, with a factor `2^{y²}` for the arrows `V × V`;
  `≤ Pr(Good ω) · 8M ι⁻¹ e₀^{-(c+k)} 2^{y²}`;
* `E_low ≥ e^{L - 60 ℓ² - 50}` (`s131_Elow_ge`), so `Cl / E_low → 0`.

`W > 0` and the event `s132Ev` of step 3 (`S131Ev.lean`) give a partition (`s131_partition`).
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

/-! ## The hypotheses of `s079_present_half` -/

lemma s131_valid (a l : Bool) (n : ℕ) : S079Valid (s131Dn a l n) where
  rq_inj := s131_rq_inj
  A_sub := s131_A_sub a l
  good_A := fun _ _ _ hG i hi => hG.1.1 i hi
  good_E := fun _ _ _ hG _ hv => s131_good_E hG.1 hv

lemma s131_sum_s (a l : Bool) (n : ℕ) : ∑ i, (s131Dn a l n).s i = s131t n := by
  simp [s131Dn, s131D, s131t, Fin.sum_univ_four]

/-- **The probability of one configuration.** -/
lemma s131_pi (a l : Bool) : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s131Dn a l n).s,
    (1 - 1 / 2 : ℝ) ^ s131αn l n * s131ι n *
      s062e0 (1 - 1 / 2) (s131Dn a l n).s (s131Dn a l n).rq ^ (n - ∑ i, (s131Dn a l n).s i) ≤
        pr (1 / 2) ((s131Dn a l n).Good ω) := by
  filter_upwards [s131_eps, s131_small] with n hε hsm
  obtain ⟨hx0, hx1, -, -⟩ := hsm
  intro ω hω
  have h := s131_pr_ge (a := a) (l := l) (k := s062k30639 n) (c := s062c30639 n)
    (b := s131b n) (y := s131y n) hω (fun r => hε r) hx0 hx1
  rw [s131_sum_s]
  refine le_trans (le_of_eq ?_) h
  have hs : (s131Dn a l n).s = ![s062k30639 n, s062c30639 n, s131b n, s131y n] := rfl
  have hrq : (s131Dn a l n).rq = s131rq := rfl
  rw [hs, hrq]
  unfold s131ι s131αn s131t
  ring

/-- **The far pairs**: `2^{|A ∩ A'|} ≤ θ^{|U ∩ U'|}`. -/
lemma s131_Lam (a l : Bool) : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s131Dn a l n).s,
    ∀ ω' ∈ s062Cfg n (s131Dn a l n).s, s079far (s062j30639 n) ω ω' →
      (2 : ℝ) ^ ((s131Dn a l n).A ω ∩ (s131Dn a l n).A ω').card ≤
        s079θ n ^ (s062U ω ∩ s062U ω').card := by
  filter_upwards [s062_sizes30639, s131_t_le, s131_y_facts] with n hs ht hy
  obtain ⟨-, -, -, ⟨-, j2⟩⟩ := hs
  obtain ⟨-, hbj, hkj, hcj, -⟩ := ht
  obtain ⟨-, -, -, hyj, -⟩ := hy
  intro ω hω ω' hω' hfar
  have h := s131_far_Lam (a := a) (l := l) hω hω' hkj hcj hbj hyj hfar.1 hfar.2
  set Λ := ((s131Dn a l n).A ω ∩ (s131Dn a l n).A ω').card
  set σ := (s062U ω ∩ s062U ω').card
  have hΛ : (Λ : ℝ) ≤ 31 / 32 * (s059L n + 1) * σ := by
    have : (s062j30639 n : ℝ) ≤ s059L n + 1 := j2.le
    have : (0 : ℝ) ≤ σ := by positivity
    change 32 * (Λ : ℝ) ≤ 31 * s062j30639 n * σ at h
    nlinarith
  unfold s079θ
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hΛ

/-- The first condition of `s079_sum_RQ` for `|T| = b`. -/
lemma s131_Wf : ∀ᶠ n : ℕ in atTop,
    (s062j30639 n : ℝ) * (s131b n * (1 / 2 : ℝ) ^ s062k30639 n +
      n * (1 / 4 : ℝ) ^ s062k30639 n) ≤ 1 / 2 := by
  filter_upwards [s062_sizes30639, s131_b_facts, s059_tendsto_L.eventually_ge_atTop 1,
    s062_ev_small 3 (b := 1) one_pos 100 (c := 1) one_pos, eventually_ge_atTop 1]
    with n hs hb hL h100 hn
  obtain ⟨⟨-, -, -, -, k5⟩, -, -, ⟨-, j2⟩⟩ := hs
  obtain ⟨-, b2, -, -, -⟩ := hb
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  set L := s059L n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hinv := s062_inv_n hn
  have h100' : 100 * L ^ 3 ≤ n := by
    have : 100 * (L ^ 3 * (2 : ℝ) ^ (-L)) ≤ 1 := by simpa using h100
    have e : 100 * L ^ 3 = 100 * (L ^ 3 * (2 : ℝ) ^ (-L)) * n := by rw [← hinv]; field_simp
    rw [e]; nlinarith
  set k := s062k30639 n
  set j := s062j30639 n
  set b := s131b n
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

/-- **The near and swapped pairs** of one configuration. -/
lemma s131_close (a l : Bool) : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s131Dn a l n).s,
    ∑ ω' ∈ (s062Cfg n (s131Dn a l n).s).filter (fun ω' => ¬ s079far (s062j30639 n) ω ω'),
      pr (1 / 2) (fun x => (s131Dn a l n).Good ω x ∧ (s131Dn a l n).Good ω' x) ≤
        pr (1 / 2) ((s131Dn a l n).Good ω) * s131Cl n := by
  filter_upwards [s062_sizes30639, s059_eventually_L3, s079_c_eq, s079_W, s131_Wf, s131_pi a l,
    s131_ι_half, s131_t_le, s131_e0_facts] with n hs hL3 hc hW hWf hπ hι ht he
  obtain ⟨⟨k1, k2, -, -, -⟩, ⟨c1, c2, -, -, -⟩, -, ⟨j1, j2⟩⟩ := hs
  obtain ⟨hn, hL, -, hnL, -⟩ := hL3
  obtain ⟨ht4, hbj, hkj, hcj, hyj⟩ := ht
  set k := s062k30639 n
  set c := s062c30639 n
  set b := s131b n
  set y := s131y n
  set j := s062j30639 n
  have hj1 : 1 ≤ j := by
    have : (1 : ℝ) ≤ j := by linarith
    exact_mod_cast this
  have htt : s131t n = k + c + b + y := rfl
  have hck : k + c + b + y + (c + k) ≤ n := by
    have : ((k + c + b + y + (c + k) : ℕ) : ℝ) ≤ n := by
      have h1 : ((k + c + b + y : ℕ) : ℝ) ≤ 4 * s059L n := by rw [← htt]; exact ht4
      push_cast at h1 ⊢; nlinarith
    exact_mod_cast this
  set e0 := s131e0 n with he0
  have he0pos : 0 < e0 := he.1
  have hιpos : 0 < s131ι n := by linarith
  intro ω hω
  have hω4 : ω ∈ s062Cfg n ![k, c, b, y] := hω
  have hA : (s131A a l ω).card = s131α l k c b y := s131_card_A a l hω4
  set Y := (2 : ℝ) ^ (y * y)
  have hY : 0 < Y := by positivity
  have hside : ∀ xi yi : Fin 4, (xi = 1 ∧ yi = 0) ∨ (xi = 0 ∧ yi = 1) →
      ∑ ω' ∈ (s062Cfg n (s131Dn a l n).s).filter (fun ω' => 3 * j < 4 * (ω xi ∩ ω' 1).card),
        pr (1 / 2) (fun x => s131Good a l ω x ∧ s131Good a l ω' x) ≤
      pr (1 / 2) ((s131Dn a l n).Good ω) * ((s131ι n)⁻¹ * e0⁻¹ ^ (c + k) * (4 * j * Y)) := by
    intro xi yi hxy
    have h1 := s131_close_pr (a := a) (l := l) hω4 (xi := xi) (M := j) hck
    have h2 := s079_sum_RQ (a := a) hω4 hxy hj1 hc hcj hbj hyj hWf hW.2
    have h2' : ∑ RQ ∈ s079PX ω xi c k j, (1 / 2 : ℝ) ^ (s079K RQ.1 RQ.2 \ s131A a l ω).card ≤
        4 * j * Y := by
      calc ∑ RQ ∈ s079PX ω xi c k j, (1 / 2 : ℝ) ^ (s079K RQ.1 RQ.2 \ s131A a l ω).card
          ≤ ∑ RQ ∈ s079PX ω xi c k j, Y * (1 / 2 : ℝ) ^ (s079K RQ.1 RQ.2 \ s079A a ω).card :=
            Finset.sum_le_sum fun RQ _ => s131_KA_le hω4 _
        _ = Y * ∑ RQ ∈ s079PX ω xi c k j, (1 / 2 : ℝ) ^ (s079K RQ.1 RQ.2 \ s079A a ω).card :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ Y * (4 * j) := mul_le_mul_of_nonneg_left h2 hY.le
        _ = 4 * j * Y := by ring
    refine h1.trans ?_
    rw [hA]
    have hπω : (1 - 1 / 2 : ℝ) ^ s131α l k c b y * s131ι n * e0 ^ (n - (k + c + b + y)) ≤
        pr (1 / 2) ((s131Dn a l n).Good ω) := by
      have := hπ ω hω; rw [s131_sum_s] at this; exact this
    have h12 : (1 / 2 : ℝ) ^ s131α l k c b y = (1 - 1 / 2 : ℝ) ^ s131α l k c b y := by norm_num
    rw [h12]
    change (1 - 1 / 2 : ℝ) ^ s131α l k c b y * e0 ^ (n - (k + c + b + y) - (c + k)) * _ ≤ _
    have hsplit : e0 ^ (n - (k + c + b + y)) =
        e0 ^ (n - (k + c + b + y) - (c + k)) * e0 ^ (c + k) := by
      rw [← pow_add]; congr 1; omega
    have hπω' : (1 - 1 / 2 : ℝ) ^ s131α l k c b y * s131ι n *
        e0 ^ (n - (k + c + b + y) - (c + k)) * e0 ^ (c + k) ≤
        pr (1 / 2) ((s131Dn a l n).Good ω) := by
      calc _ = (1 - 1 / 2 : ℝ) ^ s131α l k c b y * s131ι n * e0 ^ (n - (k + c + b + y)) := by
            rw [hsplit]; ring
        _ ≤ _ := hπω
    have hpow : 0 < e0 ^ (c + k) := pow_pos he0pos _
    calc (1 - 1 / 2 : ℝ) ^ s131α l k c b y * e0 ^ (n - (k + c + b + y) - (c + k)) *
          ∑ RQ ∈ s079PX ω xi c k j, (1 / 2 : ℝ) ^ (s079K RQ.1 RQ.2 \ s131A a l ω).card
        ≤ (1 - 1 / 2 : ℝ) ^ s131α l k c b y * e0 ^ (n - (k + c + b + y) - (c + k)) *
            (4 * j * Y) :=
          mul_le_mul_of_nonneg_left h2' (by positivity)
      _ = ((1 - 1 / 2 : ℝ) ^ s131α l k c b y * s131ι n *
            e0 ^ (n - (k + c + b + y) - (c + k)) * e0 ^ (c + k)) *
            ((s131ι n)⁻¹ * e0⁻¹ ^ (c + k) * (4 * j * Y)) := by
          have h1 : s131ι n * (s131ι n)⁻¹ = 1 := mul_inv_cancel₀ hιpos.ne'
          have h2 : e0 ^ (c + k) * e0⁻¹ ^ (c + k) = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ he0pos.ne', one_pow]
          calc _ = (1 - 1 / 2 : ℝ) ^ s131α l k c b y * e0 ^ (n - (k + c + b + y) - (c + k)) *
                (4 * j * Y) * ((s131ι n * (s131ι n)⁻¹) * (e0 ^ (c + k) * e0⁻¹ ^ (c + k))) := by
                rw [h1, h2]; ring
            _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hπω' (by positivity)
  have hsub : (s062Cfg n (s131Dn a l n).s).filter (fun ω' => ¬ s079far j ω ω') ⊆
      (s062Cfg n (s131Dn a l n).s).filter (fun ω' => 3 * j < 4 * (ω 1 ∩ ω' 1).card) ∪
        (s062Cfg n (s131Dn a l n).s).filter (fun ω' => 3 * j < 4 * (ω 0 ∩ ω' 1).card) := by
    intro ω' h
    simp only [mem_filter, mem_union, s079far, not_and_or, not_le] at h ⊢
    rcases h with ⟨h1, h2 | h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  set f : (Fin 4 → Finset (Fin n)) → ℝ :=
    fun ω' => pr (1 / 2) (fun x => s131Good a l ω x ∧ s131Good a l ω' x) with hfdef
  have hf0 : ∀ ω', 0 ≤ f ω' := fun _ => pr_nonneg (by norm_num) (by norm_num) _
  set S1 := (s062Cfg n (s131Dn a l n).s).filter (fun ω' => 3 * j < 4 * (ω 1 ∩ ω' 1).card)
  set S0 := (s062Cfg n (s131Dn a l n).s).filter (fun ω' => 3 * j < 4 * (ω 0 ∩ ω' 1).card)
  have hu := Finset.sum_union_inter (s₁ := S1) (s₂ := S0) (f := f)
  have hi0 : 0 ≤ ∑ ω' ∈ S1 ∩ S0, f ω' := Finset.sum_nonneg fun ω' _ => hf0 ω'
  have hR : ∑ ω' ∈ S1, f ω' ≤ pr (1 / 2) ((s131Dn a l n).Good ω) *
      ((s131ι n)⁻¹ * e0⁻¹ ^ (c + k) * (4 * j * Y)) := hside 1 0 (Or.inl ⟨rfl, rfl⟩)
  have hQ : ∑ ω' ∈ S0, f ω' ≤ pr (1 / 2) ((s131Dn a l n).Good ω) *
      ((s131ι n)⁻¹ * e0⁻¹ ^ (c + k) * (4 * j * Y)) := hside 0 1 (Or.inr ⟨rfl, rfl⟩)
  have hmono : ∑ ω' ∈ (s062Cfg n (s131Dn a l n).s).filter (fun ω' => ¬ s079far j ω ω'), f ω' ≤
      ∑ ω' ∈ S1 ∪ S0, f ω' := Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω' _ _ => hf0 ω'
  unfold s131Cl
  change ∑ ω' ∈ (s062Cfg n (s131Dn a l n).s).filter (fun ω' => ¬ s079far j ω ω'), f ω' ≤
    pr (1 / 2) ((s131Dn a l n).Good ω) * (8 * j * (s131ι n)⁻¹ * e0⁻¹ ^ (c + k) * Y)
  have e8 : pr (1 / 2) ((s131Dn a l n).Good ω) * (8 * j * (s131ι n)⁻¹ * e0⁻¹ ^ (c + k) * Y) =
      2 * (pr (1 / 2) ((s131Dn a l n).Good ω) *
        ((s131ι n)⁻¹ * e0⁻¹ ^ (c + k) * (4 * j * Y))) := by
    ring
  rw [e8]
  linarith

/-! ## Theorem 131 -/

variable {X : Type*} {RF : X → X → Prop} {cx cr cq ct cv cw : X} {a l : Bool}

/-- A good configuration and the event of step 3 give a partition. -/
lemma s131_map (H : S131Hyp RF cx cr cq ct cv cw a l) : ∀ᶠ n : ℕ in atTop, ∀ x,
    ∀ ω ∈ s062Cfg n (s131Dn a l n).s, (s131Dn a l n).Good ω x →
      s132Ev 0 (n / (0 + 1)) (s131y n) (s131M n) x →
      Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RF := by
  filter_upwards [s062_sizes30639, s131_b_facts, s131_y_facts] with n hs hb hy
  obtain ⟨⟨k1, -, -, -, -⟩, ⟨c1, -, -, -, -⟩, -, -⟩ := hs
  obtain ⟨b1, -, -, -, -⟩ := hb
  obtain ⟨y2, -⟩ := hy
  intro x ω hω hG hE
  have hω4 : ω ∈ s062Cfg n ![s062k30639 n, s062c30639 n, s131b n, s131y n] := hω
  obtain ⟨c0', c1', c2', c3', -⟩ := s062_cfg4 hω4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at c0' c1' c2' c3'
  have hne : ∀ i, (ω i).Nonempty := by
    have h0 : (ω 0).Nonempty := Finset.card_pos.1 (by rw [c0']; omega)
    have h1 : (ω 1).Nonempty := Finset.card_pos.1 (by rw [c1']; omega)
    have h2 : (ω 2).Nonempty := Finset.card_pos.1 (by rw [c2']; omega)
    have h3 : (ω 3).Nonempty := Finset.card_pos.1 (by rw [c3']; omega)
    intro i; fin_cases i
    exacts [h0, h1, h2, h3]
  -- the successors outside the configuration
  have hout : ∀ u (a' : Bool), ∃ v, v ∉ s062U ω ∧
      ((∀ w ∈ ω 3, x (v, w) = false) ↔ a' = false) ∧ x (u, v) = true := by
    intro u a'
    have h := hE (ω 3) c3' u 0 a' true (fun h => absurd h (by decide))
    set S := (s132W (n / (0 + 1)) (0 : Fin 1).val \ ω 3).filter
      (fun v => s132Ok x (ω 3) a' true v ∧ x (u, v) = true)
    by_contra hno
    push Not at hno
    have hsub : S ⊆ ω 0 ∪ ω 1 ∪ ω 2 := by
      intro v hv
      obtain ⟨hv1, hok, hx⟩ := by simpa [S] using hv
      by_contra hv'
      have hvU : v ∉ s062U ω := by
        rw [s062_mem_U4]
        simp only [mem_union, not_or] at hv'
        rintro (h | h | h | h)
        exacts [hv'.1.1 h, hv'.1.2 h, hv'.2 h, hv1.2 h]
      exact hno v hvU hok.1 hx
    have hc := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    rw [c0', c1', c2'] at hc
    change s062k30639 n + s062c30639 n + s131b n < S.card at h
    omega
  refine s131_partition H hω hne hG ?_ ?_
  · intro u
    obtain ⟨v, hv, h1, h2⟩ := hout u false
    exact ⟨v, hv, h1.2 rfl, h2⟩
  · intro u
    obtain ⟨v, hv, h1, h2⟩ := hout u true
    refine ⟨v, hv, ?_, h2⟩
    by_contra h
    push Not at h
    exact absurd (h1.1 fun w hw => by simpa using h w hw) (by decide)

/-- **Theorem 131**: under `S131Hyp`, the frame is present at `p = 1/2`. -/
theorem s131_present (H : S131Hyp RF cx cr cq ct cv cw a l) : Modal.Present (1 / 2) RF := by
  refine s079_present_half (m := 4) (R := 4) RF (s131Dn a l)
    (fun n x => s132Ev 0 (n / (0 + 1)) (s131y n) (s131M n) x)
    (s131αn l) s131ι s131Cl (fun n => s079far (s062j30639 n)) (K := 5) (by norm_num)
    (Eventually.of_forall (s131_valid a l)) ?_
    (s131_ι_half.mono fun n h => by linarith) s131_ι_tendsto (s131_pi a l) ?_ ?_ (s131_Lam a l)
    ?_ (s131_close a l) ?_ (s131_ClE a l) (s131_map H) s131_notEv_tendsto
  · exact Eventually.of_forall fun n ω hω => s131_card_A a l hω
  · filter_upwards [s131_t_le, eventually_ge_atTop 1] with n ht hn
    rw [s131_sum_s]
    have : 0 ≤ s059L n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
    linarith [ht.1]
  · filter_upwards [s131_eps, eventually_ge_atTop 1] with n hε hn r
    refine (hε r).trans ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have : 0 ≤ s059L n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
    exact div_le_div_of_nonneg_right (by linarith) hn0.le
  · filter_upwards [s131_Cl_le] with n h; exact h.1
  · filter_upwards [s131_Elow_ge a l] with n h
    exact lt_of_lt_of_le (Real.exp_pos _) h

end Modal.Random
