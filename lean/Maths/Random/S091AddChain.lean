import Maths.Random.S091AddTools
import Maths.Random.S091Chain

/-!
# S91 with the addendum to Theorem 109: the set `S₀`

`S091AHyp` is `S091Hyp` with hypothesis (4) replaced by the refined criterion (`s091AOk`:
Theorems 88, 90, 108–110, 144) for the other sets. The analysis of `S₀` is that of
`Maths/Random/S091Chain.lean` (copied, with the threshold constant `Mp ≥ |V|` in place of `|V|`):
`s091A_S0` bounds the event of `S₀` at every threshold `s088B (1/2) Mp n i`, `i ≤ Mp`, by
`F₉₁(Mp, log₂ n)`; with `Mp = s108Mp |V|` this feeds `s091A_absent_of_S0`.
-/

namespace Modal.Random

open Finset Filter Topology
open scoped Nat

section structure91A

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

/-- **The hypotheses of Theorem 91 with the addendum to Theorem 109** (`p = 1/2`): (1)–(3) as
in `S091Hyp`; (4) every other `S ⊊ V` satisfies the refined criterion (`s091AOk`: excluded,
crudely bounded, or sharply bounded by Theorem 90, 144 or 108–110). -/
structure S091AHyp (RF : V → V → Prop) [DecidableRel RF] (s c b y : V) : Prop where
  hsc : s ≠ c
  hsb : s ≠ b
  hsy : s ≠ y
  hcb : c ≠ b
  hcy : c ≠ y
  hby : b ≠ y
  notExcl : ¬ s088Excluded RF {s, c, b, y}
  forced : s088Forced RF {s, c, b, y} = {s, c, b}
  loop : ¬ RF s s
  cs : ¬ RF c s ∨ ¬ RF s c
  cb : ¬ RF c b ∨ ¬ RF b c
  miss : (¬ RF s y ∧ ¬ RF c y) ∨ (¬ RF s y ∧ ¬ RF b y) ∨ (¬ RF c y ∧ ¬ RF b y)
  others : ∀ S : Finset V, S ≠ univ → S ≠ {s, c, b, y} → s091AOk RF (1 / 2) S

variable {s c b y : V}

lemma s091AD_spec (H : S091AHyp RF s c b y) :
    ∀ cu ∈ s091D RF s c b y, cu.1 ∈ ({s, c, b, y} : Finset V) ∧
      cu.2 ∈ ({s, c, b, y} : Finset V) ∧ ¬ RF cu.1 cu.2 := by
  intro cu hcu
  simp only [s091D, Finset.mem_insert, Finset.mem_image, s091T, Finset.mem_filter] at hcu
  rcases hcu with rfl | rfl | rfl | ⟨t, ⟨ht, hty⟩, rfl⟩
  · exact ⟨by simp, by simp, H.loop⟩
  · refine ⟨?_, ?_, s091pair_absent H.cs⟩ <;>
      rcases s091pair_mem (RF := RF) c s with h | h <;> rw [h] <;> simp
  · refine ⟨?_, ?_, s091pair_absent H.cb⟩ <;>
      rcases s091pair_mem (RF := RF) c b with h | h <;> rw [h] <;> simp
  · refine ⟨?_, by simp, hty⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
    tauto

/-- The sum over the absent pairs. -/
lemma s091AD_sum (H : S091AHyp RF s c b y) (k : V → ℕ) :
    ∑ cu ∈ s091D RF s c b y, k cu.1 * k cu.2 =
      k s * k s + k c * k s + k c * k b + ∑ t ∈ s091T RF s c b y, k t * k y := by
  have hTy : ∀ t ∈ s091T RF s c b y, t ≠ y := by
    intro t ht h
    simp only [s091T, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht.1 with rfl | rfl | rfl
    · exact H.hsy h
    · exact H.hcy h
    · exact H.hby h
  have hnI : ∀ e : V × V, (e.1 = c ∨ e.1 = s ∨ e.1 = b) → (e.2 = c ∨ e.2 = s ∨ e.2 = b) →
      e ∉ (s091T RF s c b y).image fun t => (t, y) := by
    intro e _ h2 he
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 he
    rcases h2 with h | h | h
    · exact H.hcy h.symm
    · exact H.hsy h.symm
    · exact H.hby h.symm
  have hcs1 := s091pair_mem (RF := RF) c s
  have hcb1 := s091pair_mem (RF := RF) c b
  have h1 : s091pair RF c b ∉ (s091T RF s c b y).image fun t => (t, y) := by
    rcases hcb1 with h | h <;> rw [h] <;> refine hnI _ ?_ ?_ <;> simp
  have h2 : s091pair RF c s ∉ insert (s091pair RF c b)
      ((s091T RF s c b y).image fun t => (t, y)) := by
    rw [Finset.mem_insert, not_or]
    refine ⟨?_, ?_⟩
    · have := H.hsc; have := H.hsb; have := H.hcb
      rcases hcs1 with h | h <;> rcases hcb1 with h' | h' <;> rw [h, h'] <;>
        simp only [Prod.mk.injEq, not_and] <;> intro h1 <;> intro h2 <;> simp_all
    · rcases hcs1 with h | h <;> rw [h] <;> refine hnI _ ?_ ?_ <;> simp
  have h3 : (s, s) ∉ insert (s091pair RF c s) (insert (s091pair RF c b)
      ((s091T RF s c b y).image fun t => (t, y))) := by
    simp only [Finset.mem_insert, not_or]
    refine ⟨?_, ?_, hnI _ (by simp) (by simp)⟩
    · rcases hcs1 with h | h <;> rw [h] <;> simp [Ne.symm H.hsc, H.hsc]
    · rcases hcb1 with h | h <;> rw [h] <;> simp [Ne.symm H.hsc, H.hsb, Ne.symm H.hsb, H.hsc]
  rw [s091D, Finset.sum_insert h3, Finset.sum_insert h2, Finset.sum_insert h1,
    Finset.sum_image (fun t _ t' _ h => by simpa using h), s091pair_mul, s091pair_mul]
  ring


/-- **The bound `W`** for `S₀`, as an explicit function of the sizes. -/
lemma s091AW_eq (H : S091AHyp RF s c b y) (n : ℕ) (k : V → ℕ) :
    s091W (1 / 2) n {s, c, b} (s091D RF s c b y) (s091Pins RF s c b y) k =
      (1 / 2 : ℝ) ^ (k s * k s + k c * k s + k c * k b) *
        (Real.exp (-(n * (1 / 2 : ℝ) ^ k s)) * Real.exp (-(n * (1 / 2 : ℝ) ^ k c)) *
          Real.exp (-(n * (1 / 2 : ℝ) ^ k b))) *
        (s091Yf RF y s (k y) (k s) * s091Yf RF y c (k y) (k c) * s091Yf RF y b (k y) (k b)) := by
  have hhalf : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  unfold s091W
  rw [hhalf, s091AD_sum H, s091Pins_prod (fun t u => (1 - (1 / 2 : ℝ) ^ k u) ^ k t), pow_add,
    ← Finset.prod_pow_eq_pow_sum]
  have hR : ∀ f : V → ℝ, ∏ t ∈ ({s, c, b} : Finset V), f t = f s * f c * f b := by
    intro f
    rw [Finset.prod_insert (by simp [H.hsc, H.hsb]), Finset.prod_insert (by simp [H.hcb]),
      Finset.prod_singleton]; ring
  have hY : (∏ t ∈ s091T RF s c b y, (1 / 2 : ℝ) ^ (k t * k y)) *
      ∏ t ∈ ({s, c, b} : Finset V).filter (fun t => RF t y), (1 - (1 / 2 : ℝ) ^ k y) ^ k t =
      ∏ t ∈ ({s, c, b} : Finset V), s091Yf RF y t (k y) (k t) := by
    rw [mul_comm, s091T, ← Finset.prod_filter_mul_prod_filter_not ({s, c, b} : Finset V)
      (fun t => RF t y)]
    congr 1
    · exact Finset.prod_congr rfl fun t ht => by
        simp [s091Yf, (Finset.mem_filter.1 ht).2]
    · exact Finset.prod_congr rfl fun t ht => by
        simp [s091Yf, (Finset.mem_filter.1 ht).2]
  rw [hR (fun t => Real.exp (-(n * (1 / 2 : ℝ) ^ k t))), ← hR (fun t =>
    s091Yf RF y t (k y) (k t)), ← hY]
  ring

/-- The two-or-more case of the hosted point: `Y ≤ 2^{-2eK₁} (1 - 2^{-e})^{K₁}`. -/
lemma s091AY_le (H : S091AHyp RF s c b y) {K1 e : ℕ} (he : 1 ≤ e) (k : V → ℕ)
    (hs : K1 ≤ k s) (hc : K1 ≤ k c) (hb : K1 ≤ k b) :
    s091Yf RF y s e (k s) * s091Yf RF y c e (k c) * s091Yf RF y b e (k b) ≤
      (1 / 2 : ℝ) ^ (2 * e * K1) * (1 - (1 / 2 : ℝ) ^ e) ^ K1 := by
  have h2 : (1 / 2 : ℝ) ^ (2 * e * K1) = (1 / 2 : ℝ) ^ (e * K1) * (1 / 2 : ℝ) ^ (e * K1) := by
    rw [← pow_add]; ring_nf
  have hq0 : 0 ≤ (1 - (1 / 2 : ℝ) ^ e) ^ K1 := pow_nonneg (by
    have := pow_le_one₀ (n := e) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num); linarith) _
  have hp0 : 0 ≤ (1 / 2 : ℝ) ^ (e * K1) := by positivity
  have ns := s091Yf_nonneg (RF := RF) (y := y) s e (k s)
  have nc := s091Yf_nonneg (RF := RF) (y := y) c e (k c)
  have nb := s091Yf_nonneg (RF := RF) (y := y) b e (k b)
  rw [h2]
  rcases H.miss with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact mul_le_mul (mul_le_mul (s091Yf_le_miss h1 hs) (s091Yf_le_miss h2 hc) nc hp0)
      (s091Yf_le b he hb) nb (by positivity)
  · calc _ = s091Yf RF y s e (k s) * s091Yf RF y b e (k b) * s091Yf RF y c e (k c) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul (s091Yf_le_miss h1 hs) (s091Yf_le_miss h2 hb) nb hp0)
        (s091Yf_le c he hc) nc (by positivity)
  · calc _ = s091Yf RF y c e (k c) * s091Yf RF y b e (k b) * s091Yf RF y s e (k s) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul (s091Yf_le_miss h1 hc) (s091Yf_le_miss h2 hb) nb hp0)
        (s091Yf_le s he hs) ns (by positivity)


end structure91A

section main91A

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]
variable {s c b y : V}

/-- One configuration: `∏_t C(n, k_t) · 2W(k) ≤ G(k_s, k_c, k_b, k_y)`. -/
lemma s091A_pt (H : S091AHyp RF s c b y) (n K1 : ℕ) (k : V → ℕ)
    (hk0 : ∀ t, t ∉ ({s, c, b, y} : Finset V) → k t = 0)
    (hs : K1 ≤ k s) (hc : K1 ≤ k c) (hb : K1 ≤ k b) (hy : 1 ≤ k y) :
    (∏ t, (n.choose (k t) : ℝ)) *
        (2 * s091W (1 / 2) n {s, c, b} (s091D RF s c b y) (s091Pins RF s c b y) k) ≤
      s091G n K1 (k s) (k c) (k b) (k y) := by
  rw [s091_prod4 H.hsc H.hsb H.hsy H.hcb H.hcy H.hby (fun x => (n.choose x : ℝ)) (by simp) k hk0,
    s091AW_eq H]
  unfold s091G
  split_ifs with he
  · rw [he, s091Yf_one, s091Yf_one, s091Yf_one]
    simp only [Nat.choose_one_right, s091E]
    rw [show k s * k s + k c * k s + k c * k b + (k s + k c + k b) =
      (k s * k s + k c * k s + k c * k b) + (k s + k c + k b) by ring, pow_add,
      pow_add, pow_add]
    ring_nf
    exact le_rfl
  · have hY := s091AY_le H (e := k y) hy k hs hc hb
    have h0 : 0 ≤ (n.choose (k s) : ℝ) * n.choose (k c) * n.choose (k b) *
        (1 / 2 : ℝ) ^ (k s * k s + k c * k s + k c * k b) *
        (s091E n (k s) * s091E n (k c) * s091E n (k b)) := by unfold s091E; positivity
    have hcy : (0 : ℝ) ≤ n.choose (k y) := by positivity
    simp only [s091E] at h0 ⊢
    calc (n.choose (k s) : ℝ) * n.choose (k c) * n.choose (k b) * n.choose (k y) *
          (2 * ((1 / 2 : ℝ) ^ (k s * k s + k c * k s + k c * k b) *
            (Real.exp (-(n * (1 / 2 : ℝ) ^ k s)) * Real.exp (-(n * (1 / 2 : ℝ) ^ k c)) *
              Real.exp (-(n * (1 / 2 : ℝ) ^ k b))) *
            (s091Yf RF y s (k y) (k s) * s091Yf RF y c (k y) (k c) *
              s091Yf RF y b (k y) (k b))))
        = 2 * (n.choose (k y) : ℝ) * ((n.choose (k s) : ℝ) * n.choose (k c) * n.choose (k b) *
            (1 / 2 : ℝ) ^ (k s * k s + k c * k s + k c * k b) *
            (Real.exp (-(n * (1 / 2 : ℝ) ^ k s)) * Real.exp (-(n * (1 / 2 : ℝ) ^ k c)) *
              Real.exp (-(n * (1 / 2 : ℝ) ^ k b)))) *
            (s091Yf RF y s (k y) (k s) * s091Yf RF y c (k y) (k c) *
              s091Yf RF y b (k y) (k b)) := by ring
      _ ≤ 2 * (n.choose (k y) : ℝ) * ((n.choose (k s) : ℝ) * n.choose (k c) * n.choose (k b) *
            (1 / 2 : ℝ) ^ (k s * k s + k c * k s + k c * k b) *
            (Real.exp (-(n * (1 / 2 : ℝ) ^ k s)) * Real.exp (-(n * (1 / 2 : ℝ) ^ k c)) *
              Real.exp (-(n * (1 / 2 : ℝ) ^ k b)))) *
            ((1 / 2 : ℝ) ^ (2 * k y * K1) * (1 - (1 / 2 : ℝ) ^ k y) ^ K1) :=
          mul_le_mul_of_nonneg_left hY (by positivity)
      _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- **Theorem 91, the set `S₀`, any threshold constant `Mp ≥ |V|`**: for large `n`, all
`j ≤ Mp` and every `B'`, the event of `(S₀, s088B (1/2) Mp n j, B')` has probability at most
`F₉₁(Mp, L)`, `L = log₂ n`. -/
theorem s091A_S0 (H : S091AHyp RF s c b y) {Mp : ℕ} (hMp : Fintype.card V ≤ Mp) :
    ∀ᶠ n : ℕ in atTop, ∀ j ≤ Mp, ∀ B' : ℕ,
      prob (1 / 2) (s091AEv RF (1 / 2) Mp {s, c, b, y} n j B') ≤
        s091F91 Mp (s087L (1 - 1 / 2) n) := by
  have hM4V : 4 ≤ Fintype.card V := by
    have := Finset.card_le_univ ({s, c, b, y} : Finset V)
    rw [Finset.card_insert_of_notMem (by simp [H.hsc, H.hsb, H.hsy]),
      Finset.card_insert_of_notMem (by simp [H.hcb, H.hcy]),
      Finset.card_insert_of_notMem (by simp [H.hby]), Finset.card_singleton] at this
    exact this
  have hMV1 : 1 ≤ Fintype.card V := by omega
  set M := Mp with hMdef
  have hM4 : 4 ≤ M := by omega
  have hM : 1 ≤ M := by omega
  have hR : ({s, c, b} : Finset V) ⊆ s088Forced RF {s, c, b, y} := by rw [H.forced]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLt := s087_L_tendsto (q := 1 - 1 / 2) (by norm_num) (by norm_num)
  filter_upwards [s091A_reduce (p := 1 / 2) (by norm_num) (by norm_num) hMV1 hMp H.notExcl {s, c, b}
      (s091D RF s c b y) (s091Pins RF s c b y) hR (s091AD_spec H) s091Pins_spec,
    hLt.eventually (s088_large_L (p := 1 / 2) (by norm_num) (by norm_num) hM)]
    with n hred hLn
  intro j hj B'
  obtain ⟨hn1, hL4, hτK1, hτ1, hτmax, hb3, hbmax, hK1half, hK1K, hK1ge, hMb, hprob⟩ :=
    hred j hj B'
  obtain ⟨-, -, -, -, -, -, -, hτn', -, -, -⟩ := hLn
  have hh : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [hh] at hL4 hτK1 hτmax hbmax hK1half hK1K hK1ge hτn' ⊢
  rw [hh] at hb3
  set L := s087L (1 / 2) n with hL
  set bb := s088B (1 / 2) M n j with hbb
  set τ := s088τ (1 / 2) M n j with hτ
  set K1 := s088K1 (1 / 2) M n j with hK1
  set K := s087K (1 / 2) n with hK
  set τm := s091τm M L with hτm
  have hτmdef : τm = s088cτ (1 / 2) M * L ^ (M + 3) := rfl
  rw [← hτmdef] at hτmax hτn'
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn : (n : ℝ) = Real.exp (Real.log 2 * L) := by
    rw [← s091ω_half]
    have := s088_n_eq (p := 1 / 2) (by norm_num) (by norm_num) hn1
    rw [hh] at this; exact this
  rw [s091ω_half, ← hn] at hτn'
  rw [s091ω_half] at hK1ge
  obtain ⟨hKL, -, huK⟩ := s091_K_facts hn1 (by linarith)
  have hK11 : 1 ≤ K1 := by
    have : (1 : ℝ) ≤ K1 := by linarith
    exact_mod_cast this
  have hτ0 : 0 ≤ τ := by linarith
  have hτm1 : 1 ≤ τm := hτ1.trans hτmax
  -- `r = n 2^{-2K₁} ≤ 1/2`
  have hq1 : (n : ℝ) * (1 / 2 : ℝ) ^ K1 ≤ τ := by simpa using hτK1
  have hr : (n : ℝ) * (1 / 2 : ℝ) ^ (2 * K1) ≤ 1 / 2 := by
    have h1 : (n : ℝ) * (1 / 2 : ℝ) ^ (2 * K1) = ((n : ℝ) * (1 / 2 : ℝ) ^ K1) ^ 2 / n := by
      field_simp; ring
    have h2 : τm ^ 2 ≤ τm ^ (M ^ 2) := pow_le_pow_right₀ hτm1 (by nlinarith)
    rw [h1, div_le_iff₀ hnpos]
    have h3 : ((n : ℝ) * (1 / 2 : ℝ) ^ K1) ^ 2 ≤ τm ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hq1.trans hτmax) 2
    linarith
  -- the box
  have hbox := s091_box4 H.hsc H.hsb H.hsy H.hcb H.hcy H.hby
    (s088gBx {s, c, b, y} (s088Forced RF {s, c, b, y}) K1 bb)
    (fun t ht => by simp [s088gBx, ht])
    (fun k => (∏ t, (n.choose (k t) : ℝ)) *
      (2 * s091W (1 / 2) n {s, c, b} (s091D RF s c b y) (s091Pins RF s c b y) k))
    (s091G n K1) (s091G_nonneg n K1) (fun k hk => by
      have hk' := Fintype.mem_piFinset.1 hk
      have hks := hk' s
      have hkc := hk' c
      have hkb := hk' b
      have hky := hk' y
      simp only [s088gBx, H.forced, Finset.mem_insert, Finset.mem_singleton, true_or,
        or_true, ↓reduceIte, Finset.mem_Icc, H.hsy.symm, H.hcy.symm, H.hby.symm,
        or_self, false_or] at hks hkc hkb hky
      refine s091A_pt H n K1 k (fun t ht => ?_) hks.1 hkc.1 hkb.1 hky.1
      have := hk' t
      simp only [s088gBx, ht, ↓reduceIte, Finset.mem_singleton] at this
      exact this)
  have hBs : s088gBx {s, c, b, y} (s088Forced RF {s, c, b, y}) K1 bb s = Icc K1 bb := by
    simp [s088gBx, H.forced]
  have hBc : s088gBx {s, c, b, y} (s088Forced RF {s, c, b, y}) K1 bb c = Icc K1 bb := by
    simp [s088gBx, H.forced]
  have hBb : s088gBx {s, c, b, y} (s088Forced RF {s, c, b, y}) K1 bb b = Icc K1 bb := by
    simp [s088gBx, H.forced]
  have hBy : s088gBx {s, c, b, y} (s088Forced RF {s, c, b, y}) K1 bb y = Icc 1 bb := by
    simp [s088gBx, H.forced, H.hsy.symm, H.hcy.symm, H.hby.symm]
  rw [hBs, hBc, hBb, hBy] at hbox
  have hsum := s091_sum n K K1 bb hK11 hK1half huK hr
  -- the final comparison
  have hcnt : (((K + 6 - K1 : ℕ) : ℝ)) ≤ 6 + Real.log τm / Real.log 2 := by
    have h1 : ((K + 6 - K1 : ℕ) : ℝ) = K + 6 - K1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h2 : Real.log τ ≤ Real.log τm := Real.log_le_log (by linarith) hτmax
    have h3 : Real.log τ / Real.log 2 ≤ Real.log τm / Real.log 2 :=
      div_le_div_of_nonneg_right h2 hl2.le
    rw [h1]; linarith
  have hsq : 1 / √(2 * Real.pi * K1) ≤ 1 / √(Real.pi * L) := by
    have hL0 : 0 < Real.pi * L := by have := Real.pi_pos; nlinarith
    gcongr ?_ / ?_
    · exact le_refl _
    · exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
  have hhalf : (1 / 2 : ℝ) ^ K1 ≤ Real.exp (-(Real.log 2 / 2 * L)) := by
    rw [show (1 / 2 : ℝ) ^ K1 = Real.exp (-(Real.log 2 * K1)) by
      rw [show -(Real.log 2 * (K1 : ℝ)) = (K1 : ℝ) * Real.log (1 / 2) by
        rw [one_div, Real.log_inv]; ring, Real.exp_natCast_mul, Real.exp_log (by norm_num)]]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h34 : (3 / 4 : ℝ) ^ K1 ≤ Real.exp (-(Real.log (4 / 3) / 2 * L)) := by
    have hl43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
    rw [show (3 / 4 : ℝ) ^ K1 = Real.exp (-(Real.log (4 / 3) * K1)) by
      rw [show -(Real.log (4 / 3) * (K1 : ℝ)) = (K1 : ℝ) * Real.log (3 / 4) by
        rw [show (3 / 4 : ℝ) = (4 / 3)⁻¹ by norm_num, Real.log_inv]; ring,
        Real.exp_natCast_mul, Real.exp_log (by norm_num)]]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hinv : 1 / (n : ℝ) = Real.exp (-(Real.log 2 * L)) := by
    rw [hn, one_div, ← Real.exp_neg]
  have hpow4 : (n : ℝ) ^ 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ (2 * K1)) ^ 2 =
      ((n : ℝ) * (1 / 2 : ℝ) ^ K1) ^ 4 := by ring
  have hpow6 : (n : ℝ) ^ 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ (2 * K1)) ^ 3 =
      ((n : ℝ) * (1 / 2 : ℝ) ^ K1) ^ 6 * (1 / n) := by field_simp; ring
  have hx0 : 0 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ K1 := by positivity
  have hx4 : ((n : ℝ) * (1 / 2 : ℝ) ^ K1) ^ 4 ≤ τm ^ 4 :=
    pow_le_pow_left₀ hx0 (hq1.trans hτmax) 4
  have hx6 : ((n : ℝ) * (1 / 2 : ℝ) ^ K1) ^ 6 ≤ τm ^ 6 :=
    pow_le_pow_left₀ hx0 (hq1.trans hτmax) 6
  have hb0 : (0 : ℝ) ≤ bb := Nat.cast_nonneg _
  have hb3' : (bb : ℝ) ^ 3 ≤ s088bmax (1 / 2) M L ^ 3 := pow_le_pow_left₀ hb0 hbmax 3
  have hwin : ((K + 6 - K1 : ℕ) : ℝ) / √(2 * Real.pi * K1) + 2 * (1 / 2 : ℝ) ^ K1 ≤
      (6 + Real.log τm / Real.log 2) / √(Real.pi * L) +
        2 * Real.exp (-(Real.log 2 / 2 * L)) := by
    have h0 : 0 ≤ ((K + 6 - K1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : ((K + 6 - K1 : ℕ) : ℝ) / √(2 * Real.pi * K1) ≤
        (6 + Real.log τm / Real.log 2) / √(Real.pi * L) := by
      rw [div_eq_mul_one_div, div_eq_mul_one_div (6 + _)]
      exact mul_le_mul hcnt hsq (by positivity) (by linarith)
    linarith
  have hhost : (n : ℝ) ^ 2 * (((n : ℝ) * (1 / 2 : ℝ) ^ (2 * K1)) ^ 2 * (3 / 4 : ℝ) ^ K1 +
      2 * ((n : ℝ) * (1 / 2 : ℝ) ^ (2 * K1)) ^ 3) ≤
      τm ^ 4 * Real.exp (-(Real.log (4 / 3) / 2 * L)) +
        2 * τm ^ 6 * Real.exp (-(Real.log 2 * L)) := by
    rw [mul_add, ← mul_assoc, hpow4, show (n : ℝ) ^ 2 * (2 * ((n : ℝ) * (1 / 2 : ℝ) ^ (2 * K1)) ^ 3)
      = 2 * ((n : ℝ) ^ 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ (2 * K1)) ^ 3) by ring, hpow6, hinv]
    have := mul_le_mul hx4 h34 (by positivity) (by positivity)
    have := mul_le_mul hx6 (le_refl (Real.exp (-(Real.log 2 * L)))) (by positivity)
      (by positivity)
    nlinarith
  have hhost0 : 0 ≤ (n : ℝ) ^ 2 * (((n : ℝ) * (1 / 2 : ℝ) ^ (2 * K1)) ^ 2 * (3 / 4 : ℝ) ^ K1 +
      2 * ((n : ℝ) * (1 / 2 : ℝ) ^ (2 * K1)) ^ 3) := by positivity
  calc prob (1 / 2) (s091AEv RF (1 / 2) M {s, c, b, y} n j B')
      ≤ 1 / n + ∑ a ∈ Icc K1 bb, ∑ c ∈ Icc K1 bb, ∑ d ∈ Icc K1 bb, ∑ e ∈ Icc 1 bb,
          s091G n K1 a c d e := hprob.trans (add_le_add le_rfl hbox)
    _ ≤ 1 / n + (2 * Real.exp (-1) * (((K + 6 - K1 : ℕ) : ℝ) / √(2 * Real.pi * K1) +
          2 * (1 / 2 : ℝ) ^ K1) +
        2 * (bb : ℝ) ^ 3 * ((n : ℝ) ^ 2 * (((n : ℝ) * (1 / 2 : ℝ) ^ (2 * K1)) ^ 2 *
          (3 / 4 : ℝ) ^ K1 + 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ (2 * K1)) ^ 3))) :=
        add_le_add le_rfl hsum
    _ ≤ s091F91 M L := by
        rw [s091F91, ← hτm, hinv]
        have he : 0 ≤ 2 * Real.exp (-1) := by positivity
        have h1 := mul_le_mul_of_nonneg_left hwin he
        have h2 : 2 * (bb : ℝ) ^ 3 * ((n : ℝ) ^ 2 * (((n : ℝ) * (1 / 2 : ℝ) ^ (2 * K1)) ^ 2 *
            (3 / 4 : ℝ) ^ K1 + 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ (2 * K1)) ^ 3)) ≤
            2 * s088bmax (1 / 2) M L ^ 3 * (τm ^ 4 * Real.exp (-(Real.log (4 / 3) / 2 * L)) +
              2 * τm ^ 6 * Real.exp (-(Real.log 2 * L))) := by
          have := mul_le_mul hb3' hhost hhost0 (pow_nonneg (le_trans hb0 hbmax) 3)
          nlinarith
        linarith

/-- **Theorem 91 with the addendum, with a bound**: for some `η > 0` and all large `n`,
`Pr(𝒢_n ↠ ℱ) ≤ (M + 1) F₉₁(M', log₂ n) + n^{-η}` with `M' = s108Mp M`. -/
theorem s091A_rate (H : S091AHyp RF s c b y) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      prob (1 / 2) (fun E : Config n => MapsOnto (rel E) RF) ≤
        ((Fintype.card V : ℝ) + 1) *
          s091F91 (s108Mp (Fintype.card V)) (s087L (1 - 1 / 2) n) + (n : ℝ) ^ (-η) := by
  have h0 := s091A_S0 H (s108_le_Mp (Fintype.card V))
  refine s091A_bound_of_S0 (p := 1 / 2) (by norm_num) (by norm_num) {s, c, b, y} H.others _
    ?_ h0
  filter_upwards [h0] with n hn
  exact (prob_nonneg (by norm_num) (by norm_num) _).trans (hn 0 (Nat.zero_le _) 0)

/-- **Theorem 91 with the addendum**: the frame is absent for `p = 1/2`. -/
theorem s091A_absent (H : S091AHyp RF s c b y) : Absent (1 / 2) RF := by
  have h0 := s091A_S0 H (s108_le_Mp (Fintype.card V))
  refine s091A_absent_of_S0 (p := 1 / 2) (by norm_num) (by norm_num) {s, c, b, y} H.others
    (fun n => s091F91 (s108Mp (Fintype.card V)) (s087L (1 - 1 / 2) n)) ?_
    ((s091F91_tendsto (s108T_one_le_Mp _)).comp
      (s087_L_tendsto (by norm_num) (by norm_num))) h0
  filter_upwards [h0] with n hn
  exact (prob_nonneg (by norm_num) (by norm_num) _).trans (hn 0 (Nat.zero_le _) 0)

end main91A

end Modal.Random
