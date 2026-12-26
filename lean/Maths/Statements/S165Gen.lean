import Maths.Statements.S165Base
import Maths.Statements.S162

/-!
# S165 (Corollary 165 = Corollary 7.48), part 1: tools for the rows of class S

For a row of class S the presence proof is rerun with the target `ℱ^{+r}` and the extra event
`s165Ev r n` (the event `D_r` of Lemma 81 with `κ = 1/(4(r+1))`, and the event of Lemma 162);
the copied partition lemma exposes its map and a set `W` that contains its non-central points,
and `s165_plus_det` (Lemma 81, deterministic part) turns it into an `ℱ^{+r}`-partition when
`|W| ≤ κ n`.

* `s165Ev`, `s165_notEv_tendsto`, `s165_notEv_and`: the extra event has probability `→ 1`.
* `s165_plus_det`: an `ℱ`-partition whose non-central points lie in `W`, `|W| ≤ κ n`, on the
  event, gives `𝒢 ↠ ℱ^{+r}`.
* `s165_Z_card`: on the event of Lemma 162, `|Z(X)| ≤ 2n 2^{-min(|X|, ⌈L⌉)} + L³`.
* `s165_pow_small`: `2n 2^{-min(y_n, ⌈L⌉)} ≤ c n` eventually if `y_n → ∞`.

Verified (AI session, 26 December 2026), not reviewed by a person.
-/

namespace Modal.Random

open Finset Filter Topology

variable {n : ℕ}

/-- `κ = p/(2(r+1))` at `p = 1/2`, the threshold of Lemma 81. -/
noncomputable def s165κ (r : ℕ) : ℝ := (1 / 2 : ℝ) ^ (0 + 1) / (2 * (r + 1))

lemma s165κ_pos (r : ℕ) : 0 < s165κ r := by unfold s165κ; positivity

/-- The extra event: `D_r` of Lemma 81 and the event of Lemma 162. -/
def s165Ev (r n : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  s081Ev r 0 (s165κ r) x ∧ s162Ev (1 / 2) n x

theorem s165_notEv_tendsto (r : ℕ) :
    Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ s165Ev r n x)) atTop
      (𝓝 0) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have h1 := s081_tendsto_Ev (p := 1 / 2) (by norm_num) hp1 r 0
  have h2 : Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool =>
      ¬ s162Ev (1 / 2) n x)) atTop (𝓝 0) := by
    have h := S162 (p := 1 / 2) (by norm_num) (by norm_num)
    have e : ∀ n, pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ s162Ev (1 / 2) n x) =
        1 - pr (1 / 2) (fun x : Fin n × Fin n → Bool => s162Ev (1 / 2) n x) := by
      intro n
      have := pr_add_not (p := (1 / 2 : ℝ)) (fun x : Fin n × Fin n → Bool => s162Ev (1 / 2) n x)
      linarith
    simp only [e]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (Eventually.of_forall fun n => pr_nonneg hp hp1 _) (Eventually.of_forall fun n => ?_)
  refine (pr_mono hp hp1 fun x hx => ?_).trans (pr_or_le hp hp1 _ _)
  unfold s165Ev at hx
  unfold s165κ at hx
  tauto

/-- Adding the extra event to an event of probability `→ 1`. -/
theorem s165_notEv_and {Ev : (n : ℕ) → (Fin n × Fin n → Bool) → Prop}
    (hEv : Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ Ev n x)) atTop
      (𝓝 0)) (r : ℕ) :
    Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ (Ev n x ∧ s165Ev r n x)))
      atTop (𝓝 0) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have h3 := hEv.add (s165_notEv_tendsto r)
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (Eventually.of_forall fun n => pr_nonneg hp hp1 _) (Eventually.of_forall fun n => ?_)
  refine (pr_mono hp hp1 fun x hx => ?_).trans (pr_or_le hp hp1 _ _)
  tauto

/-- **Lemma 81, deterministic part, with a set `W`** containing the non-central points. -/
theorem s165_plus_det {F : Type*} {RF : F → F → Prop} {x₀ : F} (hx : IsCentral RF x₀)
    {r : ℕ} {x : Fin n × Fin n → Bool} (hE : s165Ev r n x) (f : Fin n → F)
    (hs : Function.Surjective f) (hf : IsPMorphism (fun u v : Fin n => x (u, v) = true) RF f)
    (W : Finset (Fin n)) (hW : ∀ z, f z ≠ x₀ → z ∈ W) (hcard : (W.card : ℝ) ≤ s165κ r * n) :
    MapsOnto (fun u v : Fin n => x (u, v) = true) (Modal.s081Plus RF r) := by
  classical
  refine Modal.S081_det hx hE.1 f hs hf (le_trans ?_ hcard)
  exact_mod_cast card_le_card fun z hz => hW z (by simpa using hz)

lemma s165_L_nonneg (n : ℕ) : 0 ≤ s059L n := by
  unfold s059L
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)

lemma s165_coverL_half (n : ℕ) : coverL (1 / 2) n = s059L n := by
  unfold coverL s059L; norm_num

/-- **Lemma 162 at `p = 1/2`**: `|Z(X)| ≤ 2n 2^{-min(|X|, ⌈L⌉)} + L³`. -/
lemma s165_Z_card {x : Fin n × Fin n → Bool} (hE : s162Ev (1 / 2) n x)
    {X : Finset (Fin n)} (hX : X.Nonempty) :
    ((s162Z x X).card : ℝ) ≤
      2 * n * (1 / 2 : ℝ) ^ (min X.card ⌈s059L n⌉₊) + s059L n ^ 3 := by
  have h := (hE X hX).1
  unfold s162B at h
  rw [s165_coverL_half] at h
  convert h using 3; norm_num

/-- `2n 2^{-min(y_n, ⌈L⌉)} ≤ c n` eventually, if `y_n → ∞`. -/
lemma s165_pow_small (y : ℕ → ℕ) (hy : Tendsto y atTop atTop) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, 2 * n * (1 / 2 : ℝ) ^ (min (y n) ⌈s059L n⌉₊) ≤ c * n := by
  have hm : Tendsto (fun n => min (y n) ⌈s059L n⌉₊) atTop atTop := by
    have hL : Tendsto (fun n => ⌈s059L n⌉₊) atTop atTop :=
      tendsto_nat_ceil_atTop.comp s059_tendsto_L
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [tendsto_atTop.1 hy b, tendsto_atTop.1 hL b] with n h1 h2
    exact le_min h1 h2
  have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).comp hm
  filter_upwards [h0.eventually (gt_mem_nhds (half_pos hc))] with n hn
  simp only [Function.comp] at hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- A sequence of sizes with `y_n ≥ c L - d`, `c > 0`, tends to infinity. -/
lemma s165_tendsto_of_ge (y : ℕ → ℕ) {c d : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop, c * s059L n - d ≤ y n) : Tendsto y atTop atTop := by
  refine tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono' atTop h ?_)
  exact tendsto_atTop_add_const_right _ (-d)
    (s059_tendsto_L.const_mul_atTop hc) |>.congr fun n => by ring

/-- The bound of a class-S row with one missed set: if `y_n ≥ c L - d` (`c > 0`), then
eventually `K L + 2n 2^{-min(y_n, ⌈L⌉)} + L³ ≤ κ n`. -/
lemma s165_sizeS (y : ℕ → ℕ) {c d : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop, c * s059L n - d ≤ y n) (K : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop,
      K * s059L n + K + (2 * n * (1 / 2 : ℝ) ^ (min (y n) ⌈s059L n⌉₊) + s059L n ^ 3) ≤ κ * n := by
  filter_upwards [s165_pow_small y (s165_tendsto_of_ge y hc h) (c := κ / 4) (by linarith),
    s165_L_pow_le 1 K (c := κ / 4) (by linarith), s165_L_pow_le 0 K (c := κ / 4) (by linarith),
    s165_L_pow_le 3 1 (c := κ / 4) (by linarith)] with n h1 h2 h3 h4
  simp only [pow_one, pow_zero, mul_one, one_mul] at h2 h3 h4
  linarith

/-! ## Class L: the event `E_{r,a}` of Lemma 163 -/

/-- `κ = p^{a+1}/(2(r+1))` at `p = 1/2`, the threshold of Lemma 163. -/
noncomputable def s165κA (r a : ℕ) : ℝ := (1 / 2 : ℝ) ^ (a + 1) / (2 * (r + 1))

lemma s165κA_pos (r a : ℕ) : 0 < s165κA r a := by unfold s165κA; positivity

/-- The event `E_{r,a}` of Lemma 163 at `p = 1/2`. -/
def s165EvA (r a n : ℕ) (x : Fin n × Fin n → Bool) : Prop := s081Ev r a (s165κA r a) x

/-- Adding `E_{r,a}` to an event of probability `→ 1`. -/
theorem s165_notEvA_and {Ev : (n : ℕ) → (Fin n × Fin n → Bool) → Prop}
    (hEv : Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ Ev n x)) atTop
      (𝓝 0)) (r a : ℕ) :
    Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool =>
      ¬ (Ev n x ∧ s165EvA r a n x))) atTop (𝓝 0) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have h3 := hEv.add (s081_tendsto_Ev (p := 1 / 2) (by norm_num) hp1 r a)
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (Eventually.of_forall fun n => pr_nonneg hp hp1 _) (Eventually.of_forall fun n => ?_)
  refine (pr_mono hp hp1 fun x hx => ?_).trans (pr_or_le hp hp1 _ _)
  unfold s165EvA s165κA at hx
  tauto

/-- **Lemma 163, deterministic part**, in the form used for the rows of class L. -/
theorem s165_plusL_det {F : Type*} {RF : F → F → Prop} {x₀ : F} (hx : IsCentral RF x₀)
    {r a : ℕ} {x : Fin n × Fin n → Bool} (hE : s165EvA r a n x) (f : Fin n → F)
    (hs : Function.Surjective f) (hf : IsPMorphism (fun u v : Fin n => x (u, v) = true) RF f)
    (V X : Finset (Fin n)) (hV : V.card ≤ a) (hX : (X.card : ℝ) ≤ s165κA r a * n)
    (h1 : ∀ z, z ∉ V → (∀ v ∈ V, x (z, v) = true) → z ∉ X → f z = x₀) :
    MapsOnto (fun u v : Fin n => x (u, v) = true) (Modal.s081Plus RF r) := by
  refine Modal.S163_det hx hE f hs hf V X hV hX fun z hz hzX => ?_
  simp only [s081Pre, mem_filter, mem_univ, true_and] at hz
  exact h1 z hz.1 hz.2 hzX

end Modal.Random
