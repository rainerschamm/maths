import Maths.Random.S227Cond

/-!
# S227: `P(D_Z ∧ ¬Good7) ≤ ε P(D_Z)` (the book's Lemma 2, at a fixed size)

With `s = |ι|`, `N = n - k - s`, `t = 2^{-k}`, `μ = μ_W` and `m < μ`:

`eps7 n k m = n (7/8)^N + 4^s (1 - 4^{-s}/4)^N + 2·4^s (1 - t 4^{-s}/2)^N + 2 N t²
  + μ/(μ - m)² + N 2^{-m} + s t + 2^s (1 - 2^{-1-s})^k`,

for (S1) at the points that are not roles, (S1) at the bulk patterns, (S5) and (W2) at the
patterns, no point of `W` is small, `|W| < m` (Chebyshev), some outside point misses `W`, (S6) for
the roles, and (S6) for the points of `S` seen by `r`.
-/

set_option linter.unusedSectionVars false

namespace Modal.S227

open Modal.Random Modal.S236 Modal.S209 Modal.S223 Finset
open Modal.S207 hiding St

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : Dat7 ι} {n : ℕ}
variable {S : Finset (Fin n)} {ρ : ι → Fin n} {k : ℕ}

variable (e) in
/-- The failure probability of Lemma 2, relative to `P(D_Z)`. -/
noncomputable def eps7 (n k m : ℕ) : ℝ :=
  let s := Fintype.card ι
  let N := n - (k + s)
  let t : ℝ := (1 / 2) ^ k
  n * (7 / 8) ^ N + 4 ^ s * (1 - (1 / 4) ^ s / 4) ^ N + 2 * 4 ^ s * (1 - t * (1 / 4) ^ s / 2) ^ N +
    N * (2 * (t * t)) + muW e n k / (muW e n k - m) ^ 2 + N * (1 / 2) ^ m + s * t +
    2 ^ s * (1 - (1 / 2) ^ (1 + s)) ^ k

/-- `P(bulk ∧ prescribed arrows outside the pattern)`. -/
lemma pr_bulk_coins (hv : Valid S ρ k) {v : Fin n} (hvZ : v ∉ Zs S ρ)
    (C : Finset (Fin n × Fin n)) (hC : ∀ c ∈ C, c ∉ Kp S ρ v) :
    pr (1 / 2) (fun x => bulk S v x ∧ ∀ c ∈ C, x c = true) =
      (1 - (1 / 2) ^ k) * (1 / 2) ^ C.card := by
  rw [pr_and (dep_bulk v) (K' := ↑C)
    (fun x z h => forall₂_congr fun c hc => by rw [h c (mem_coe.2 hc)])
    (by rw [Finset.disjoint_coe, disjoint_right]; exact hC), pr_bulk hv hvZ, pr_allTrue]

lemma S_nonempty (hv : Valid S ρ k) (hk : 1 ≤ k) : S.Nonempty := by
  rw [← Finset.card_pos, hv.1]; omega

/-- The bad events. -/
def Bad7 (e : Dat7 ι) (S : Finset (Fin n)) (ρ : ι → Fin n) (k m : ℕ) (x : St n) : Prop :=
  (∃ w ∈ univ.filter (fun w => w ∉ univ.image ρ), D e.d S ρ x ∧
      ¬ ∃ v ∉ Zs S ρ, bulk S v x ∧ (∃ a ∈ S, x (a, v) = true) ∧ x (w, v) = true) ∨
  (∃ π ∈ (univ : Finset ((ι → Bool) × (ι → Bool))), D e.d S ρ x ∧
      ¬ ∃ v ∉ Zs S ρ, bulk S v x ∧ (∃ a ∈ S, x (a, v) = true) ∧ ob ρ v x = π.1 ∧
        ib ρ v x = π.2) ∨
  (∃ π ∈ (univ : Finset ((ι → Bool) × (ι → Bool))).filter (fun π => e.d.forb π.1 π.2 = false),
      D e.d S ρ x ∧ ¬ ∃ v ∉ Zs S ρ, ¬ bulk S v x ∧ ob ρ v x = π.1 ∧ ib ρ v x = π.2) ∨
  (∃ π ∈ (univ : Finset ((ι → Bool) × (ι → Bool))), D e.d S ρ x ∧
      ¬ ∃ v ∉ Zs S ρ, bulk S v x ∧ (∀ a ∈ S, x (a, v) = false) ∧ ob ρ v x = π.1 ∧
        ib ρ v x = π.2) ∨
  (D e.d S ρ x ∧ ∃ v ∉ Zs S ρ, inW e S ρ v x ∧ ¬ bulk S v x) ∨
  (D e.d S ρ x ∧ muW e n k - m ≤ |((Wset e S ρ x).card : ℝ) - muW e n k|) ∨
  (D e.d S ρ x ∧ m ≤ (Wset e S ρ x).card ∧ ∃ u ∉ Zs S ρ, ∀ v ∈ Wset e S ρ x, x (u, v) = false) ∨
  (∃ j ∈ univ.filter (fun j => e.d.cout j = false), D e.d S ρ x ∧ ∀ a ∈ S, x (ρ j, a) = false) ∨
  (e.d.cout e.d.r = false ∧ ∃ B ∈ (univ : Finset (ι → Bool)), D e.d S ρ x ∧
      ∀ a ∈ S, ¬ matchS e ρ B a x)

lemma all_of_not' {α : Type*} {s : Finset α} {P : α → Prop} {x : St n} (hD : D e.d S ρ x)
    (h : ¬ ∃ a ∈ s, D e.d S ρ x ∧ ¬ P a) : ∀ a ∈ s, P a := fun a ha => by
  by_contra hP; exact h ⟨a, ha, hD, hP⟩

/-- **From the absence of the failures to `Good7`.** -/
lemma good_of_not {m : ℕ} (hm : (m : ℝ) < muW e n k) {x : St n} (hD : D e.d S ρ x)
    (h : ¬ Bad7 e S ρ k m x) : Good7 e S ρ x := by
  simp only [Bad7, not_or] at h
  obtain ⟨b1, b2, b5, bw2, bw0, bwc, bw1, b6, b6S⟩ := h
  have hmW : m ≤ (Wset e S ρ x).card := by
    by_contra hlt
    push_neg at hlt
    refine bwc ⟨hD, ?_⟩
    have : ((Wset e S ρ x).card : ℝ) < m := by exact_mod_cast hlt
    rw [abs_sub_comm, abs_of_pos (by linarith)]
    linarith
  refine ⟨fun w hw => ?_, fun o i => ?_, fun o i hf => ?_, fun v hvZ hW => ?_, fun u hu => ?_,
    fun o i _ => ?_, fun j hj => ?_, fun hc B hB => ?_⟩
  · have := all_of_not' (P := fun w => ∃ v ∉ Zs S ρ, bulk S v x ∧ (∃ a ∈ S, x (a, v) = true) ∧
      x (w, v) = true) hD (by
        rintro ⟨w, hw, hD', hP⟩; exact b1 ⟨w, hw, hD', hP⟩) w (by simpa using hw)
    exact this
  · exact all_of_not' (P := fun π : (ι → Bool) × (ι → Bool) => ∃ v ∉ Zs S ρ, bulk S v x ∧
      (∃ a ∈ S, x (a, v) = true) ∧ ob ρ v x = π.1 ∧ ib ρ v x = π.2) hD (by
        rintro ⟨π, hπ, hD', hP⟩; exact b2 ⟨π, hπ, hD', hP⟩) (o, i) (mem_univ _)
  · exact all_of_not' (P := fun π : (ι → Bool) × (ι → Bool) => ∃ v ∉ Zs S ρ, ¬ bulk S v x ∧
      ob ρ v x = π.1 ∧ ib ρ v x = π.2) hD (by
        rintro ⟨π, hπ, hD', hP⟩; exact b5 ⟨π, hπ, hD', hP⟩) (o, i) (by simpa using hf)
  · by_contra hb; exact bw0 ⟨hD, v, hvZ, hW, hb⟩
  · have : ¬ ∀ v ∈ Wset e S ρ x, x (u, v) = false := fun hall => bw1 ⟨hD, hmW, u, hu, hall⟩
    push_neg at this
    obtain ⟨v, hv', hx⟩ := this
    exact ⟨v, (mem_Wset.1 hv').1, (mem_Wset.1 hv').2, by simpa using hx⟩
  · exact all_of_not' (P := fun π : (ι → Bool) × (ι → Bool) => ∃ v ∉ Zs S ρ, bulk S v x ∧
      (∀ a ∈ S, x (a, v) = false) ∧ ob ρ v x = π.1 ∧ ib ρ v x = π.2) hD (by
        rintro ⟨π, hπ, hD', hP⟩; exact bw2 ⟨π, hπ, hD', hP⟩) (o, i) (mem_univ _)
  · have := all_of_not' (P := fun j => ¬ ∀ a ∈ S, x (ρ j, a) = false) hD (by
      rintro ⟨j, hj, hD', hP⟩; exact b6 ⟨j, hj, hD', not_not.1 hP⟩) j (by simpa using hj)
    push_neg at this
    obtain ⟨a, ha, hx⟩ := this
    exact ⟨a, ha, by simpa using hx⟩
  · have : ¬ ∀ a ∈ S, ¬ matchS e ρ B a x := fun hall => b6S ⟨hc, B, mem_univ _, hD, hall⟩
    push_neg at this
    obtain ⟨a, ha, hmatch⟩ := this
    refine ⟨a, ha, hmatch none, fun j hj => ?_⟩
    exact hmatch (some ⟨j, hj⟩)

lemma card_univ_pat' : ((univ : Finset ((ι → Bool) × (ι → Bool))).card : ℝ) =
    4 ^ Fintype.card ι := card_univ_pat

/-- **Lemma 2.** -/
theorem pr_bad7 (hv : Valid S ρ k) (hk : 1 ≤ k) (m : ℕ) (hm : (m : ℝ) < muW e n k) :
    pr (1 / 2) (fun x => D e.d S ρ x ∧ ¬ Good7 e S ρ x) ≤ PD e.d n k * eps7 e n k m := by
  classical
  set s := Fintype.card ι
  set N := n - (k + s)
  set t : ℝ := (1 / 2) ^ k with htdef
  have hP := (PD_nonneg (d := e.d) (n := n) (k := k))
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  have hq0 : (0 : ℝ) ≤ (1 / 4) ^ s := by positivity
  have hq1 : (1 / 4 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨a0, ha0⟩ := S_nonempty hv hk
  have hsub := pr_mono (p := (1 / 2 : ℝ)) half_pos' half_le_one'
    (A := fun x => D e.d S ρ x ∧ ¬ Good7 e S ρ x) (B := Bad7 e S ρ k m)
    (fun x ⟨hD, hG⟩ => by by_contra h; exact hG (good_of_not hm hD h))
  refine hsub.trans ?_
  have hor := fun A B => pr_or_le (p := (1 / 2 : ℝ)) (ι := Fin n × Fin n) half_pos'
    half_le_one' A B
  unfold Bad7
  refine (hor _ _).trans (add_le_add le_rfl ((hor _ _).trans (add_le_add le_rfl
    ((hor _ _).trans (add_le_add le_rfl ((hor _ _).trans (add_le_add le_rfl
    ((hor _ _).trans (add_le_add le_rfl ((hor _ _).trans (add_le_add le_rfl
    ((hor _ _).trans (add_le_add le_rfl ((hor _ _).trans (add_le_add le_rfl
    le_rfl))))))))))))))) |>.trans ?_
  -- (S1) at the points that are not roles
  have b1 : pr (1 / 2) (fun x => ∃ w ∈ univ.filter (fun w => w ∉ univ.image ρ),
      D e.d S ρ x ∧ ¬ ∃ v ∉ Zs S ρ, bulk S v x ∧ (∃ a ∈ S, x (a, v) = true) ∧
        x (w, v) = true) ≤ n * (PD e.d n k * (7 / 8) ^ N) := by
    refine (pr_exists_le half_pos' half_le_one' _ _).trans ?_
    refine (sum_le_card _ _ (PD e.d n k * (7 / 8) ^ N) fun w hw => ?_).trans ?_
    · have hw' : w ∉ univ.image ρ := (mem_filter.1 hw).2
      set a1 := if w ∈ S then w else a0
      have ha1 : a1 ∈ S := by simp only [a1]; split_ifs with h <;> assumption
      have h := pr_no_exists_col (e := e) hv
        (fun v x => bulk S v x ∧ (∃ a ∈ S, x (a, v) = true) ∧ x (w, v) = true)
        (fun v => S ×ˢ {v} ∪ {(w, v)})
        (Or.inl fun v _ a ha => by
          rcases mem_union.1 ha with ha | ha
          · obtain ⟨h1, h2⟩ := mem_product.1 ha
            exact ⟨mem_singleton.1 h2, S_notRole hv h1⟩
          · rw [mem_singleton.1 ha]; exact ⟨rfl, hw'⟩)
        (fun v _ x h => Or.inl h.1)
        (fun v hvZ => by
          intro x y h
          have h1 : ∀ c ∈ (↑(Kp S ρ v) : Set _), x c = y c := fun c hc =>
            h c (by simp only [coe_union]; exact Or.inl hc)
          simp only
          rw [dep_bulk v x y h1, h (w, v) (by simp)]
          refine and_congr_right fun _ => and_congr_left fun _ => exists_congr fun a =>
            and_congr_right fun ha => by rw [h (a, v) (by simp [ha])])
        (q := 1 / 8) (fun v hvZ => by
          have hC : ∀ c ∈ ({(a1, v), (w, v)} : Finset (Fin n × Fin n)), c ∉ Kp S ρ v := by
            intro c hc
            simp only [mem_insert, mem_singleton] at hc
            rcases hc with rfl | rfl
            · exact notMem_Kp_col' (S_notRole hv ha1) hvZ
            · exact notMem_Kp_col' hw' hvZ
          have h1 := pr_bulk_coins hv hvZ _ hC
          have h2 := pr_mono (p := (1 / 2 : ℝ)) half_pos' half_le_one'
            (A := fun x => bulk S v x ∧ ∀ c ∈ ({(a1, v), (w, v)} : Finset _), x c = true)
            (B := fun x => bulk S v x ∧ (∃ a ∈ S, x (a, v) = true) ∧ x (w, v) = true)
            (fun x h => ⟨h.1, ⟨a1, ha1, h.2 _ (by simp)⟩, h.2 _ (by simp)⟩)
          have hc2 : ({(a1, v), (w, v)} : Finset (Fin n × Fin n)).card ≤ 2 := card_le_two
          have h3 : (1 / 4 : ℝ) ≤ (1 / 2) ^ ({(a1, v), (w, v)} : Finset (Fin n × Fin n)).card :=
            le_trans (by norm_num) (pow_le_pow_of_le_one (by norm_num) (by norm_num) hc2)
          have h4 := half_le_bulk hk
          rw [h1] at h2
          nlinarith)
      rwa [show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num] at h
    · have : ((univ.filter fun w => w ∉ univ.image ρ).card : ℝ) ≤ n := by
        have := card_filter_le (univ : Finset (Fin n)) fun w => w ∉ univ.image ρ
        rw [card_univ, Fintype.card_fin] at this; exact_mod_cast this
      exact mul_le_mul_of_nonneg_right this (by positivity)
  -- (S1) at the bulk patterns
  have b2 : pr (1 / 2) (fun x => ∃ π ∈ (univ : Finset ((ι → Bool) × (ι → Bool))),
      D e.d S ρ x ∧ ¬ ∃ v ∉ Zs S ρ, bulk S v x ∧ (∃ a ∈ S, x (a, v) = true) ∧ ob ρ v x = π.1 ∧
        ib ρ v x = π.2) ≤ 4 ^ s * (PD e.d n k * (1 - (1 / 4) ^ s / 4) ^ N) := by
    refine (pr_exists_le half_pos' half_le_one' _ _).trans ?_
    refine (sum_le_card _ _ (PD e.d n k * (1 - (1 / 4) ^ s / 4) ^ N) fun π _ => ?_).trans
      (le_of_eq (by rw [card_univ_pat']))
    refine pr_no_exists_col (e := e) hv
      (fun v x => bulk S v x ∧ (∃ a ∈ S, x (a, v) = true) ∧ ob ρ v x = π.1 ∧ ib ρ v x = π.2)
      (fun v => S ×ˢ {v}) (regOK_KS hv) (fun v _ x h => Or.inl h.1)
      (fun v hvZ => by
        intro x y h
        have h1 : ∀ c ∈ (↑(Kp S ρ v) : Set _), x c = y c := fun c hc =>
          h c (by simp only [coe_union]; exact Or.inl hc)
        simp only
        rw [dep_bulk v x y h1, ob_eq h1, ib_eq h1]
        refine and_congr_right fun _ => and_congr_left fun _ => exists_congr fun a =>
          and_congr_right fun ha => by rw [h (a, v) (by simp [ha])])
      (fun v hvZ => ?_)
    have hC : ∀ c ∈ ({(a0, v)} : Finset (Fin n × Fin n)), c ∉ Kp S ρ v := by
      intro c hc; rw [mem_singleton.1 hc]; exact notMem_Kp_col' (S_notRole hv ha0) hvZ
    have h1 := pr_pat_coins hv hvZ (fun o i => o = π.1 ∧ i = π.2) _ hC (fun _ => true)
    rw [shareP_single, card_singleton, pow_one] at h1
    have h2 := pr_mono (p := (1 / 2 : ℝ)) half_pos' half_le_one'
      (A := fun x => (bulk S v x ∧ ob ρ v x = π.1 ∧ ib ρ v x = π.2) ∧
        ∀ c ∈ ({(a0, v)} : Finset _), x c = true)
      (B := fun x => bulk S v x ∧ (∃ a ∈ S, x (a, v) = true) ∧ ob ρ v x = π.1 ∧
        ib ρ v x = π.2)
      (fun x h => ⟨h.1.1, ⟨a0, ha0, h.2 _ (by simp)⟩, h.1.2⟩)
    have h4 := half_le_bulk hk
    rw [h1] at h2
    nlinarith
  -- (S5)
  have b5 : pr (1 / 2) (fun x => ∃ π ∈ (univ : Finset ((ι → Bool) × (ι → Bool))).filter
      (fun π => e.d.forb π.1 π.2 = false), D e.d S ρ x ∧
        ¬ ∃ v ∉ Zs S ρ, ¬ bulk S v x ∧ ob ρ v x = π.1 ∧ ib ρ v x = π.2) ≤
      4 ^ s * (PD e.d n k * (1 - t * (1 / 4) ^ s / 2) ^ N) := by
    refine (pr_exists_le half_pos' half_le_one' _ _).trans ?_
    refine (sum_le_card _ _ (PD e.d n k * (1 - t * (1 / 4) ^ s / 2) ^ N) fun π hπ => ?_).trans ?_
    · have hf := (mem_filter.1 hπ).2
      refine (pr_no_exists (d := e.d) hv (fun v x => ¬ bulk S v x ∧ ob ρ v x = π.1 ∧
        ib ρ v x = π.2) (fun v _ x h => Or.inr (by rw [h.2.1, h.2.2]; exact hf))
        (fun v _ => dep_pat v (fun b o i => ¬ b ∧ o = π.1 ∧ i = π.2)) (q := t * (1 / 4) ^ s / 2)
        (fun v hvZ => ?_)).trans ?_
      · rw [pr_pat_nb hv hvZ (fun o i => o = π.1 ∧ i = π.2), shareP_single]
        have : 0 ≤ t * (1 / 4) ^ s := by positivity
        linarith
      · exact le_rfl
    · have h1 : ((univ.filter fun π : (ι → Bool) × (ι → Bool) => e.d.forb π.1 π.2 = false).card
          : ℝ) ≤ 4 ^ s := by
        rw [← card_univ_pat']; exact_mod_cast card_filter_le _ _
      have : 0 ≤ 1 - t * (1 / 4) ^ s / 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right h1 (mul_nonneg hP (pow_nonneg this _))
  -- (W2)
  have bw2 : pr (1 / 2) (fun x => ∃ π ∈ (univ : Finset ((ι → Bool) × (ι → Bool))),
      D e.d S ρ x ∧ ¬ ∃ v ∉ Zs S ρ, bulk S v x ∧ (∀ a ∈ S, x (a, v) = false) ∧
        ob ρ v x = π.1 ∧ ib ρ v x = π.2) ≤
      4 ^ s * (PD e.d n k * (1 - t * (1 / 4) ^ s / 2) ^ N) := by
    refine (pr_exists_le half_pos' half_le_one' _ _).trans ?_
    refine (sum_le_card _ _ (PD e.d n k * (1 - t * (1 / 4) ^ s / 2) ^ N) fun π _ => ?_).trans
      (le_of_eq (by rw [card_univ_pat']))
    refine pr_no_exists_col (e := e) hv
      (fun v x => bulk S v x ∧ (∀ a ∈ S, x (a, v) = false) ∧ ob ρ v x = π.1 ∧ ib ρ v x = π.2)
      (fun v => S ×ˢ {v}) (regOK_KS hv) (fun v _ x h => Or.inl h.1)
      (fun v hvZ => by
        intro x y h
        have h1 : ∀ c ∈ (↑(Kp S ρ v) : Set _), x c = y c := fun c hc =>
          h c (by simp only [coe_union]; exact Or.inl hc)
        simp only
        rw [dep_bulk v x y h1, ob_eq h1, ib_eq h1]
        refine and_congr_right fun _ => and_congr_left fun _ => forall₂_congr fun a ha => by
          rw [h (a, v) (by simp [ha])])
      (fun v hvZ => ?_)
    have hC : ∀ c ∈ S ×ˢ {v}, c ∉ Kp S ρ v := by
      intro c hc
      obtain ⟨h1, h2⟩ := mem_product.1 hc
      rw [mem_singleton] at h2
      have : c = (c.1, v) := Prod.ext rfl h2
      rw [this]; exact notMem_Kp_col' (S_notRole hv h1) hvZ
    have h1 := pr_pat_coins hv hvZ (fun o i => o = π.1 ∧ i = π.2) _ hC (fun _ => false)
    rw [shareP_single, card_product, card_singleton, mul_one, hv.1] at h1
    have h2 := pr_mono (p := (1 / 2 : ℝ)) half_pos' half_le_one'
      (A := fun x => (bulk S v x ∧ ob ρ v x = π.1 ∧ ib ρ v x = π.2) ∧
        ∀ c ∈ S ×ˢ {v}, x c = false)
      (B := fun x => bulk S v x ∧ (∀ a ∈ S, x (a, v) = false) ∧ ob ρ v x = π.1 ∧
        ib ρ v x = π.2)
      (fun x h => ⟨h.1.1, fun a ha => h.2 _ (by simp [ha]), h.1.2⟩)
    have h4 := half_le_bulk hk
    rw [h1] at h2
    have : 0 ≤ (1 / 4 : ℝ) ^ s * t := by positivity
    nlinarith
  -- the others
  have bw0 := pr_w0 (e := e) hv hk
  have hμm : 0 < muW e n k - m := by linarith
  have bwc := pr_cheb_W (e := e) hv hk hμm
  have bw1 := pr_w1_miss (e := e) hv m
  have b6 : pr (1 / 2) (fun x => ∃ j ∈ univ.filter (fun j => e.d.cout j = false),
      D e.d S ρ x ∧ ∀ a ∈ S, x (ρ j, a) = false) ≤ s * (PD e.d n k * t) := by
    refine (pr_exists_le half_pos' half_le_one' _ _).trans ?_
    refine (sum_le_card _ _ (PD e.d n k * t) fun j hj => le_of_eq ?_).trans ?_
    · exact pr_noS hv (mem_filter.1 hj).2
    · have : ((univ.filter fun j => e.d.cout j = false).card : ℝ) ≤ s := by
        exact_mod_cast card_filter_le _ _
      exact mul_le_mul_of_nonneg_right this (by positivity)
  have b6S : pr (1 / 2) (fun x => e.d.cout e.d.r = false ∧ ∃ B ∈ (univ : Finset (ι → Bool)),
      D e.d S ρ x ∧ ∀ a ∈ S, ¬ matchS e ρ B a x) ≤
      2 ^ s * (PD e.d n k * (1 - (1 / 2) ^ (1 + s)) ^ k) := by
    rcases hc : e.d.cout e.d.r
    · refine (pr_mono half_pos' half_le_one' (B := fun x => ∃ B ∈ (univ : Finset (ι → Bool)),
        D e.d S ρ x ∧ ∀ a ∈ S, ¬ matchS e ρ B a x) fun x h => h.2).trans ?_
      refine (pr_exists_le half_pos' half_le_one' _ _).trans ?_
      refine (sum_le_card _ _ _ fun B _ => pr_h6S hv hc B).trans (le_of_eq ?_)
      rw [card_univ, Fintype.card_fun, Fintype.card_bool]; push_cast; ring
    · refine (pr_mono half_pos' half_le_one' (B := fun _ => False) fun x h => by
        simp at h).trans ?_
      rw [pr_false]
      have : (0 : ℝ) ≤ 1 - (1 / 2) ^ (1 + s) := by
        have : (1 / 2 : ℝ) ^ (1 + s) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      positivity
  have heq : PD e.d n k * eps7 e n k m = n * (PD e.d n k * (7 / 8) ^ N) +
      4 ^ s * (PD e.d n k * (1 - (1 / 4) ^ s / 4) ^ N) +
      4 ^ s * (PD e.d n k * (1 - t * (1 / 4) ^ s / 2) ^ N) +
      4 ^ s * (PD e.d n k * (1 - t * (1 / 4) ^ s / 2) ^ N) +
      PD e.d n k * ((N : ℝ) * (2 * (t * t))) +
      PD e.d n k * (muW e n k / (muW e n k - m) ^ 2) +
      PD e.d n k * ((N : ℝ) * (1 / 2) ^ m) + s * (PD e.d n k * t) +
      2 ^ s * (PD e.d n k * (1 - (1 / 2) ^ (1 + s)) ^ k) := by
    unfold eps7; simp only; ring
  rw [heq]
  linarith

end Modal.S227
