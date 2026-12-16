import Maths.Statements.S064
import Maths.Random.S083Part73
import Maths.Statements.S073

/-!
# S83 = Theorem 83 (the anchor theorems for frames with further points), monograph chapter 7

Source: `thesis/statements/083-anchor-families.md`, monograph chapter 7 (`\stno{83}`).

**Statement (a)** (`S083a`): at `p = 1/2`, a frame whose points are a central point `x`, the
non-central points `y, h, s, c` and further points `b₀, …, b_{r-1}` (`r ≥ 0`), with `h` a host
for `y`, among the points other than `y` only the arrows `c → s` and the loop at `s` absent, and
`y → s`, `y → c` (`S083Hyp`), is present. The arrows between `y` and the `bᵢ`, the loop at `y`
and the arrows `s → y`, `c → y` are free. For `r = 0` this is Theorem 64 (`S064`).

## Proof

As in the book: the count of Theorem 64 does not mention the further points
(`s064_present_gen`: the generic second moment with the configurations `(S, C, {v})`, for any
partition step), and only the partition changes (`s083_partition`): the points are split into the
residue classes `W₀, …, W_r` modulo `r + 1` (the book's blocks), and `bᵢ` takes the points of
`W_{i+1}` in its cell (the arrows to and from the anchor `v` as those between `bᵢ` and `y`),
less the seed and its class. The event `s083Ev` (the book's `E_*⁺`) fails with probability
`≤ 8 (r+1) n^{M+2} (7/8)^{⌊n/(r+1)⌋-2-M} → 0` (`s083_pr_not_Ev`, `s083_notEv_tendsto`).
Difference from the book: the point `v` itself is handled by a separate count (its successors
`z` with `z → v` prescribed), since the book's `E_*⁺` speaks only of points other than `v`.

**Statement (b)** (`S083b`): with `y → c`, `y ↛ s`, `c ↛ y` in place of `y → s`, `y → c`
(`S083bHyp`), the probability of an `ℱ`-partition tends to `1` along every increasing sequence of
sizes as in Theorem 73 (`S083b_concl`, in the form `s073Concl`) and to `0` along a set of sizes of
density `1`; so `ℱ` is oscillating (`s071Oscillating`). For `r = 0` this is Theorem 73 with
Corollary 74.

Proof of (b): the configurations, the second moment and the failure event of Theorem 73
(`s073_det`, unchanged) with the partition step replaced by `s083b_partition` (the same cells and
blocks) on the event `s083Ev` with `M = ⌈3L⌉ > |S ∪ D|`; `Pr(¬ partition) ≤ 9δ + Pr(¬ Ev⁺)`.
The second half: the hypotheses of Theorem 71 hold (`s083b_hyp71`), so `S074` applies.

Not formalised: that the examples `S083a_examples`, `S083b_examples` (one further point added to
frames 15163, 30205, 13111) and the classifier's 26 and 16 six-point classes coincide is not
checked; the rates. Verified 15 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Finset Filter Topology

/-- **Theorem 83 (a)**: under `S083Hyp`, the frame is present at `p = 1/2`. -/
theorem S083a {X : Type*} {r : ℕ} {RF : X → X → Prop} {x y h s c : X} {b : Fin r → X}
    (H : S083Hyp RF x y h s c b) : Modal.Present (1 / 2) RF := by
  classical
  obtain ⟨b₁, hb₁⟩ : ∃ b : Bool, (RF s y ↔ b = true) := ⟨decide (RF s y), by simp⟩
  obtain ⟨b₂, hb₂⟩ : ∃ b : Bool, (RF c y ↔ b = true) := ⟨decide (RF c y), by simp⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ b : Bool, (RF y y ↔ b = true) := ⟨decide (RF y y), by simp⟩
  set β : Fin r → Bool := fun i => decide (RF (b i) y)
  set γ : Fin r → Bool := fun i => decide (RF y (b i))
  have hβ : ∀ i, RF (b i) y ↔ β i = true := fun i => by simp [β]
  have hγ : ∀ i, RF y (b i) ↔ γ i = true := fun i => by simp [γ]
  refine s064_present_gen RF b₁ b₂ ℓ (fun n xs => s083Ev r (s064k n + s064c n + 1) xs) ?_ ?_
  · -- the partition
    filter_upwards [s064_kc] with n hs xs ω hω hG hE
    exact s083_partition H hb₁ hb₂ hℓ hβ hγ hs.1 hs.2.1 hω hG hE
  · -- the event `Ev⁺`
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (s083_notEv_tendsto r (fun n => s064k n + s064c n + 1) (by
        filter_upwards [s064_kc] with n hs; exact hs.2.2))
      (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact s083_pr_not_Ev hn r _

/-- Theorem 64 is the case `r = 0`. -/
theorem S083a_r0 {X : Type*} {RF : X → X → Prop} {x y h s c : X} (H : S064Hyp RF x y h s c) :
    Modal.Present (1 / 2) RF := S064 H

/-- **Examples with one further point** (six-point frames): the frames 15163 and 30205 with a
point `b = y₅` complete towards all points but `y`, in the four cases for the arrows between `b`
and `y`, satisfy the hypotheses of (a) (`decide`) and are present. -/
theorem S083a_examples :
    S083Hyp (s017codeFrame 5 28946043) none (some 2) (some 0) (some 3) (some 1) ![some 4] ∧
    S083Hyp (s017codeFrame 5 28962427) none (some 2) (some 0) (some 3) (some 1) ![some 4] ∧
    S083Hyp (s017codeFrame 5 33140347) none (some 2) (some 0) (some 3) (some 1) ![some 4] ∧
    S083Hyp (s017codeFrame 5 33156731) none (some 2) (some 0) (some 3) (some 1) ![some 4] ∧
    S083Hyp (s017codeFrame 5 31184381) none (some 1) (some 0) (some 3) (some 2) ![some 4] ∧
    S083Hyp (s017codeFrame 5 31184893) none (some 1) (some 0) (some 3) (some 2) ![some 4] ∧
    S083Hyp (s017codeFrame 5 33281533) none (some 1) (some 0) (some 3) (some 2) ![some 4] ∧
    S083Hyp (s017codeFrame 5 33282045) none (some 1) (some 0) (some 3) (some 2) ![some 4] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> constructor <;> (try unfold s017IsHost) <;>
    (try unfold IsCentral) <;> decide

theorem S083a_examples_present :
    Modal.Present (1 / 2) (s017codeFrame 5 28946043) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 33156731) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 31184381) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 33282045) := by
  obtain ⟨h1, -, -, h4, h5, -, -, h8⟩ := S083a_examples
  exact ⟨S083a h1, S083a h4, S083a h5, S083a h8⟩

/-! ## Part (b) -/

/-- **Theorem 83 (b), first half**: under `S083bHyp`, along every increasing sequence of sizes
as in Theorem 73 the probability of an `ℱ`-partition tends to `1` (`s073Concl`). -/
theorem S083b_concl {X : Type*} {r : ℕ} {RF : X → X → Prop} {x y h s c : X} {b : Fin r → X}
    (H : S083bHyp RF x y h s c b) : s073Concl RF := by
  classical
  intro K hK u hu hk
  set b₁ : Bool := decide (RF s y) with hbdef
  set ℓ : Bool := decide (RF y y) with hℓdef
  have hb : RF s y ↔ b₁ = true := by rw [hbdef, decide_eq_true_iff]
  have hℓ : RF y y ↔ ℓ = true := by rw [hℓdef, decide_eq_true_iff]
  set β : Fin r → Bool := fun i => decide (RF (b i) y)
  set γ : Fin r → Bool := fun i => decide (RF y (b i))
  have hβ : ∀ i, RF (b i) y ↔ β i = true := fun i => by simp [β]
  have hγ : ∀ i, RF y (b i) ↔ γ i = true := fun i => by simp [γ]
  set M : ℕ → ℕ := fun n => ⌈3 * s059L n⌉₊ with hMdef
  -- `π_n = 1 - Pr(no partition)`
  have hpi : ∀ n, s071pi (1 / 2) RF n = 1 - pr (1 / 2 : ℝ) (fun xs : Fin n × Fin n → Bool =>
      ¬ MapsOnto (fun u w : Fin n => xs (u, w) = true) RF) := by
    intro n
    unfold s071pi
    rw [prob_eq_pr]
    have := pr_add_not (p := (1 / 2 : ℝ)) (fun xs : Fin n × Fin n → Bool =>
      MapsOnto (fun u w : Fin n => xs (u, w) = true) RF)
    have e : pr (1 / 2 : ℝ) (fun xs : Fin n × Fin n → Bool =>
        MapsOnto (rel (fun u w => xs (u, w))) RF) = pr (1 / 2 : ℝ)
          (fun xs : Fin n × Fin n → Bool => MapsOnto (fun u w : Fin n => xs (u, w) = true) RF) :=
      rfl
    linarith
  simp only [hpi]
  suffices hz : Tendsto (fun i => pr (1 / 2 : ℝ) (fun xs : Fin (u i) × Fin (u i) → Bool =>
      ¬ MapsOnto (fun u' w : Fin (u i) => xs (u', w) = true) RF)) atTop (𝓝 0) by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hz
  -- `Pr(¬ Ev⁺) → 0`
  have hEv : Tendsto (fun n => pr (1 / 2 : ℝ) (fun xs : Fin n × Fin n → Bool =>
      ¬ s083Ev r (M n) xs)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (s083_notEv_tendsto r M (by
        filter_upwards [s059_tendsto_L.eventually_ge_atTop 1] with n hL
        have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 3 * s059L n)
        simp only [hMdef]; linarith))
      (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact s083_pr_not_Ev hn r _
  have hEvu := hEv.comp hu.tendsto_atTop
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun i => lt_of_lt_of_le ha
    (pr_nonneg (by norm_num) (by norm_num) _), fun a ha => ?_⟩
  set δ := min (1 / 10 : ℝ) (a / 20) with hδdef
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ ≤ 1 / 10 := min_le_left _ _
  have hδa : 10 * δ < a := by
    have : δ ≤ a / 20 := min_le_right _ _
    linarith
  have hev := hu.tendsto_atTop.eventually (s073_eventually (K := K) hδ0)
  filter_upwards [hev, hEvu.eventually (ge_mem_nhds hδ0)] with i hi hEi
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hi
  obtain ⟨k, hki⟩ := hk i
  obtain ⟨-, -, hkL, -, hk1, -⟩ := s073_kfacts h1 hK h2 h3 h4 hki
  set n := u i with hn
  have hdet := s073_det hK hδ0 hδ1 h1 h2 h3 h4 h5 h6 h7 h8 h9 hki b₁ ℓ
    (fun xs => s083Ev r (M n) xs → MapsOnto (fun u' w : Fin n => xs (u', w) = true) RF) (by
    intro xs S D v hv hQ hF hE
    obtain ⟨hS, hD, hvD, hDW⟩ := hv
    have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
    have hL := h2
    have hD2 : 2 ≤ D.card := by
      rw [s073W, Finset.mem_Ico] at hDW
      have : 1 ≤ ⌈s059L n⌉₊ := Nat.one_le_iff_ne_zero.2 (by
        intro h0; rw [Nat.ceil_eq_zero] at h0; linarith)
      have : 2 ≤ s073a n := by unfold s073a; omega
      omega
    -- `|S ∪ D| < M`
    have hM : (S ∪ D).card < M n := by
      rw [s073W, Finset.mem_Ico] at hDW
      have hsq : Real.sqrt (s059L n) ≤ s059L n / 8 := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith
      have hg : (s073g n : ℝ) ≤ s059L n / 16 := by
        have := Nat.floor_le (by positivity : (0 : ℝ) ≤ Real.sqrt (s059L n) / 2)
        unfold s073g; linarith
      have hc : (⌈s059L n⌉₊ : ℝ) < s059L n + 1 := Nat.ceil_lt_add_one (by linarith)
      have hD' : (D.card : ℝ) < s059L n + 1 + 3 * (s059L n / 16) + 1 := by
        have : D.card < s073a n + s073g n := hDW.2
        have : (D.card : ℝ) < s073a n + s073g n := by exact_mod_cast this
        unfold s073a at this; push_cast at this; linarith
      have hcard : ((S ∪ D).card : ℝ) ≤ k + D.card := by
        have := card_union_le S D
        rw [hS] at this; exact_mod_cast this
      have h3L : 3 * s059L n ≤ (M n : ℝ) := Nat.le_ceil _
      have : ((S ∪ D).card : ℝ) < M n := by linarith
      exact_mod_cast this
    exact s083b_partition H hb hℓ hβ hγ hSne hD hvD hD2 hM hQ hF hE)
  calc pr (1 / 2 : ℝ) (fun xs : Fin n × Fin n → Bool =>
        ¬ MapsOnto (fun u' w : Fin n => xs (u', w) = true) RF)
      ≤ pr (1 / 2 : ℝ) (fun xs => ¬ (s083Ev r (M n) xs →
          MapsOnto (fun u' w : Fin n => xs (u', w) = true) RF) ∨ ¬ s083Ev r (M n) xs) :=
        pr_mono (by norm_num) (by norm_num) fun xs hx => by tauto
    _ ≤ 9 * δ + δ := (pr_or_le (by norm_num) (by norm_num) _ _).trans (add_le_add hdet hEi)
    _ < a := by linarith

/-- **Theorem 83 (b)**: under `S083bHyp`, the probability of an `ℱ`-partition tends to `1`
along the sizes of Theorem 73 (in particular along `s074u`) and to `0` along a set of sizes of
density `1`; so `ℱ` is oscillating (via Theorem 71 / Corollary 72 and `S074`). -/
theorem S083b {X : Type*} {r : ℕ} {RF : X → X → Prop} {x y h s c : X} {b : Fin r → X}
    (H : S083bHyp RF x y h s c b) :
    s073Concl RF ∧ Tendsto (s071pi (1 / 2) RF) (atTop ⊓ 𝓟 s071Excᶜ) (𝓝 0) ∧
      Tendsto (fun i => s071pi (1 / 2) RF (s074u i)) atTop (𝓝 1) ∧
      s071Oscillating (1 / 2) RF :=
  ⟨S083b_concl H, S074 (s083b_hyp71 H) (S083b_concl H)⟩

/-- **Examples for (b)** (six-point frames): frame 13111 with a point `b = y₅` complete towards
all points but `y`, in the four cases for the arrows between `b` and `y`, satisfy the hypotheses
of (b) (`decide`) and oscillate. -/
theorem S083b_examples :
    S083bHyp (s017codeFrame 5 24235639) none (some 3) (some 0) (some 2) (some 1) ![some 4] ∧
    S083bHyp (s017codeFrame 5 24759927) none (some 3) (some 0) (some 2) (some 1) ![some 4] ∧
    S083bHyp (s017codeFrame 5 32624247) none (some 3) (some 0) (some 2) (some 1) ![some 4] ∧
    S083bHyp (s017codeFrame 5 33148535) none (some 3) (some 0) (some 2) (some 1) ![some 4] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> constructor <;> (try unfold s017IsHost) <;>
    (try unfold IsCentral) <;> decide

theorem S083b_examples_oscillating :
    s071Oscillating (1 / 2) (s017codeFrame 5 24235639) ∧
    s071Oscillating (1 / 2) (s017codeFrame 5 24759927) ∧
    s071Oscillating (1 / 2) (s017codeFrame 5 32624247) ∧
    s071Oscillating (1 / 2) (s017codeFrame 5 33148535) := by
  obtain ⟨h1, h2, h3, h4⟩ := S083b_examples
  exact ⟨(S083b h1).2.2.2, (S083b h2).2.2.2, (S083b h3).2.2.2, (S083b h4).2.2.2⟩

end Modal.Random
