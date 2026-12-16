import Maths.Random.S212Fail2

/-!
# S212: the failure events given `D_σ`, part 3: the candidates for the big sets

`pr_D_Cbad`: given `S₁ = A`, the counts `|CS(a, b, h₁, h₀, W)|` (`W = ∅` or `{s}`) are at least
half their means outside an event of probability `16 (k+1) · 4/μ₀` (Chebyshev).
-/

namespace Modal.S212

open Finset Modal.Random

variable {n : ℕ} {S : Finset (Fin n)} {x0 r : Fin n}

local notation "β" => Modal.S207.beta

variable (hS0 : x0 ∉ S) (hSr : r ∉ S) (hxr : x0 ≠ r)

/-- The probability of a candidate tile event, divided by `β`. -/
noncomputable def tCa (S A : Finset (Fin n)) (h1 h0 : Bool) (w : ℕ) : ℝ :=
  (1 / 2) ^ 3 * hp A.card h1 * hp (S \ A).card h0 * (1 / 2) ^ w / β S.card

lemma hp_nonneg (m : ℕ) (h : Bool) : 0 ≤ hp m h := by
  unfold hp
  have : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  split_ifs <;> [linarith; positivity]

lemma tC_nonneg (S A : Finset (Fin n)) (h1 h0 : Bool) (w : ℕ) : 0 ≤ tCa S A h1 h0 w := by
  unfold tCa
  have := hp_nonneg A.card h1
  have := hp_nonneg (S \ A).card h0
  have := beta_pos' S.card
  positivity

open Classical in
lemma CS_eq {A : Finset (Fin n)} (hA : A ⊆ S) {x : St n} (h : S1eq S x0 A x) (a b h1 h0 : Bool)
    (W : Finset (Fin n)) :
    CS S x0 r x a b h1 h0 W = (OutF S x0 r).filter fun v => Cand S x0 r A W a b h1 h0 v x := by
  unfold CS Cand P3 HitEq
  ext v
  simp only [mem_filter]
  rw [H1_iff hA h, H0_iff h]
  simp only [and_assoc]

include hS0 hSr hxr in
/-- **The candidate counts.** -/
theorem pr_D_Cbad {A : Finset (Fin n)} (hA : A ⊆ S) (T : Bool → Bool → ℕ) {μ0 : ℝ}
    (hμ0 : 0 < μ0)
    (hμ : ∀ h1 h0 : Bool, (h1 = true ∨ h0 = true) → μ0 ≤ (OutF S x0 r).card * tCa S A h1 h0 1)
    (hT : ∀ h1 h0 : Bool, (h1 = true ∨ h0 = true) →
      (T h1 h0 : ℝ) + 1 ≤ (OutF S x0 r).card * tCa S A h1 h0 1 / 2) :
    pr (1 / 2) (fun x => (Dev S x0 r x ∧ S1eq S x0 A x) ∧ ¬ Cok S x0 r T x) ≤
      pr (1 / 2) (fun x => Dev S x0 r x ∧ S1eq S x0 A x) * (16 * (S.card + 1) * (4 / μ0)) := by
  classical
  have hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set N := ((OutF S x0 r).card : ℝ)
  set H : St n → Prop := fun x => Dev S x0 r x ∧ S1eq S x0 A x
  -- one index
  let Ix := (univ : Finset (Bool × Bool × Bool × Bool)) ×ˢ S.insertNone
  let Wo : Option (Fin n) → Finset (Fin n) := fun w => w.elim ∅ fun s => {s}
  have hWo : ∀ w ∈ S.insertNone, Wo w ⊆ S ∧ (Wo w).card ≤ 1 := by
    rintro (_ | s) hw
    · simp [Wo]
    · simp only [Wo, Option.elim_some, card_singleton, le_refl, and_true, singleton_subset_iff]
      exact mem_insertNone.1 hw s rfl
  let Ev : (Bool × Bool × Bool × Bool) × Option (Fin n) → St n → Prop := fun i x =>
    (i.1.2.2.1 = true ∨ i.1.2.2.2 = true) ∧
      N * tCa S A i.1.2.2.1 i.1.2.2.2 (Wo i.2).card / 2 ≤
        |(((OutF S x0 r).filter fun v => Cand S x0 r A (Wo i.2) i.1.1 i.1.2.1 i.1.2.2.1
          i.1.2.2.2 v x).card : ℝ) - N * tCa S A i.1.2.2.1 i.1.2.2.2 (Wo i.2).card|
  have hone : ∀ i ∈ Ix, pr (1 / 2) (fun x => H x ∧ Ev i x) ≤ pr (1 / 2) H * (4 / μ0) := by
    rintro ⟨⟨a, b, h1, h0⟩, w⟩ hi
    have hw := hWo w (mem_product.1 hi).2
    by_cases hh : h1 = true ∨ h0 = true
    · set t := tCa S A h1 h0 (Wo w).card
      have ht0 : 0 ≤ t := tC_nonneg _ _ _ _ _
      have hμt : μ0 ≤ N * t := by
        refine (hμ h1 h0 hh).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        unfold t tCa
        have := hp_nonneg A.card h1
        have := hp_nonneg (S \ A).card h0
        have := beta_pos' S.card
        apply div_le_div_of_nonneg_right _ this.le
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hw.2
      have hNt : 0 < N * t := lt_of_lt_of_le hμ0 hμt
      have h := cheb_tile hS0 hSr hxr (JOk_S1 hS0 hSr hxr A)
        (fun v x => Cand S x0 r A (Wo w) a b h1 h0 v x)
        (fun v _ => dep_Cand hA hw.1 a b h1 h0 v) ht0
        (fun v hv => by rw [pr_Cand hS0 hSr hxr hA hw.1 a b h1 h0 hh hv]; rfl)
        (s := N * t / 2) (by positivity)
      refine le_trans (pr_mono hp0 hp1 fun x ⟨hH, hE⟩ => ⟨hH, hE.2⟩) (h.trans ?_)
      refine mul_le_mul_of_nonneg_left ?_ (pr_nonneg hp0 hp1 _)
      rw [div_pow, div_div_eq_mul_div]
      rw [show N * t * 2 ^ 2 / (N * t) ^ 2 = 4 / (N * t) by field_simp; ring]
      exact div_le_div_of_nonneg_left (by norm_num) hμ0 hμt
    · exact le_trans (pr_mono hp0 hp1 fun x h => absurd h.2.1 hh)
        (by rw [pr_false]; exact mul_nonneg (pr_nonneg hp0 hp1 _) (by positivity))
  -- the failure is covered
  have hcov : ∀ x, H x ∧ ¬ Cok S x0 r T x → ∃ i ∈ Ix, H x ∧ Ev i x := by
    rintro x ⟨⟨hD, hS⟩, hC⟩
    unfold Cok at hC
    push Not at hC
    obtain ⟨a, b, h1, h0, hh, hc⟩ := hC
    have key : ∀ w ∈ S.insertNone, ((OutF S x0 r).filter fun v =>
        Cand S x0 r A (Wo w) a b h1 h0 v x).card < T h1 h0 + 1 →
        Ev ((a, b, h1, h0), w) x := by
      intro w hw hlt
      refine ⟨hh, ?_⟩
      have hw' := hWo w hw
      have hTle := hT h1 h0 hh
      have hmono : N * tCa S A h1 h0 1 ≤ N * tCa S A h1 h0 (Wo w).card := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        unfold tCa
        have := hp_nonneg A.card h1
        have := hp_nonneg (S \ A).card h0
        have := beta_pos' S.card
        apply div_le_div_of_nonneg_right _ this.le
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hw'.2
      have hlt' : (((OutF S x0 r).filter fun v =>
          Cand S x0 r A (Wo w) a b h1 h0 v x).card : ℝ) < T h1 h0 + 1 := by exact_mod_cast hlt
      rw [le_abs]; right; linarith
    by_cases h1c : T h1 h0 + 1 ≤ (CS S x0 r x a b h1 h0 ∅).card
    · obtain ⟨s, hs, hlt⟩ := hc h1c
      refine ⟨((a, b, h1, h0), some s), mem_product.2 ⟨mem_univ _, some_mem_insertNone.2 hs⟩,
        ⟨hD, hS⟩, key _ (some_mem_insertNone.2 hs) ?_⟩
      rw [← CS_eq hA hS]; show (CS S x0 r x a b h1 h0 {s}).card < _; omega
    · push Not at h1c
      refine ⟨((a, b, h1, h0), none), mem_product.2 ⟨mem_univ _, none_mem_insertNone⟩,
        ⟨hD, hS⟩, key _ none_mem_insertNone ?_⟩
      rw [← CS_eq hA hS]; exact h1c
  calc pr (1 / 2) (fun x => H x ∧ ¬ Cok S x0 r T x)
      ≤ pr (1 / 2) (fun x => ∃ i ∈ Ix, H x ∧ Ev i x) := pr_mono hp0 hp1 hcov
    _ ≤ ∑ i ∈ Ix, pr (1 / 2) (fun x => H x ∧ Ev i x) := pr_exists_le hp0 hp1 _ _
    _ ≤ ∑ _i ∈ Ix, pr (1 / 2) H * (4 / μ0) := Finset.sum_le_sum hone
    _ = pr (1 / 2) H * (16 * (S.card + 1) * (4 / μ0)) := by
        rw [Finset.sum_const, nsmul_eq_mul, card_product, card_univ, card_insertNone]
        simp only [Fintype.card_prod, Fintype.card_bool]
        push_cast; ring

end Modal.S212
