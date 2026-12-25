import Maths.Random.S104Good

/-!
# S104, part 5: the probability of one configuration, and the costs of the exclusions

Notation of `S104Defs.lean`; `q = 1 - p`, `t = k + c + b + r + e = |U|`,
`α = k² + ck + cb + mr + de = |A|` (`s104_card_A`), `e₀ = s062e0 q s rq` (the probability of the
eight requirements of an outside point, `s104_pr_E`).

* `s104_pr_core`: `Pr(Core G_ω) = q^α e₀^{n-t}`; `s104_pr_G_ge`: `Pr(G_ω) ≥ q^α e₀^{n-t}(1 - 8tε)`
  when every requirement class `X` has `q^{|X|} ≤ ε`.
* `s104_pr_kill_out`: for a set `Y ⊆ U` with `|Y| = |X|` for the class `X = ω a` of an outward
  requirement (`P` or `D`) and disjoint from the other outward classes,
  `Pr(G_ω ∧ every outside point sends an arrow into Y)`
  `≤ q^α (e₀ (1 - q^{|X|}(1 - q^{|Y \ X|})))^{n-t}`
  (at an outside point `Pr(→X ∧ →Y) = 1 - 2q^{|X|} + q^{|X ∪ Y|}`).
* `s104_pr_kill_abs`: `Pr(G_ω ∧ the arrows of K absent) ≤ q^α e₀^{n-t} q^{|K|}` for `K ⊆ U × U`
  disjoint from `A`.
-/

namespace Modal.S104

open Finset Modal Modal.Random Modal.S045 Modal.GenSM

variable {n : ℕ} {p : ℝ} {k c m b d r e : ℕ} {ω : Fin 7 → Finset (Fin n)}

lemma s104_card (hω : ω ∈ s062Cfg n (s104sz k c m b d r e)) (a : Fin 7) :
    (ω a).card = s104sz k c m b d r e a := (s062_mem_cfg.1 hω).1 a

lemma s104_card_U (hmb : m ≤ b) (hdr : d ≤ r) (hω : ω ∈ s062Cfg n (s104sz k c m b d r e)) :
    (s062U ω).card = k + c + b + r + e := by
  rw [s062_card_U hω, Fin.sum_univ_seven]
  simp only [s104sz, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  omega

lemma s104_sum_sz (hmb : m ≤ b) (hdr : d ≤ r) :
    ∑ a, s104sz k c m b d r e a = k + c + b + r + e := by
  rw [Fin.sum_univ_seven]
  simp only [s104sz, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  omega

/-- `|A| = k² + ck + cb + mr + de`. -/
lemma s104_card_A (hmb : m ≤ b) (hdr : d ≤ r) (hω : ω ∈ s062Cfg n (s104sz k c m b d r e)) :
    (s104A ω).card = k * k + c * k + c * b + m * r + d * e := by
  have hd := (s062_mem_cfg.1 hω).2
  have hc := s104_card hω
  have h01 := hd 0 1 (by decide); have h23 := hd 2 3 (by decide); have h45 := hd 4 5 (by decide)
  have hB : (ω 2 ∪ ω 3).card = b := by
    rw [card_union_of_disjoint h23, hc, hc]; simp [s104sz]; omega
  have hR : (ω 4 ∪ ω 5).card = r := by
    rw [card_union_of_disjoint h45, hc, hc]; simp [s104sz]; omega
  have d1 : Disjoint (ω 0 ×ˢ ω 0) (ω 1 ×ˢ ω 0) :=
    disjoint_product.2 (Or.inl (hd 0 1 (by decide)))
  have d2 : Disjoint (ω 0 ×ˢ ω 0 ∪ ω 1 ×ˢ ω 0) (ω 1 ×ˢ (ω 2 ∪ ω 3)) :=
    disjoint_union_left.2 ⟨disjoint_product.2 (Or.inl (hd 0 1 (by decide))),
      disjoint_product.2 (Or.inr (disjoint_union_right.2 ⟨hd 0 2 (by decide),
        hd 0 3 (by decide)⟩))⟩
  have d3 : Disjoint (ω 0 ×ˢ ω 0 ∪ ω 1 ×ˢ ω 0 ∪ ω 1 ×ˢ (ω 2 ∪ ω 3)) (ω 2 ×ˢ (ω 4 ∪ ω 5)) :=
    disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨disjoint_product.2
      (Or.inl (hd 0 2 (by decide))), disjoint_product.2 (Or.inl (hd 1 2 (by decide)))⟩,
      disjoint_product.2 (Or.inl (hd 1 2 (by decide)))⟩
  have d4 : Disjoint (ω 0 ×ˢ ω 0 ∪ ω 1 ×ˢ ω 0 ∪ ω 1 ×ˢ (ω 2 ∪ ω 3) ∪ ω 2 ×ˢ (ω 4 ∪ ω 5))
      (ω 4 ×ˢ ω 6) :=
    disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨disjoint_product.2
      (Or.inl (hd 0 4 (by decide))), disjoint_product.2 (Or.inl (hd 1 4 (by decide)))⟩,
      disjoint_product.2 (Or.inl (hd 1 4 (by decide)))⟩,
      disjoint_product.2 (Or.inl (hd 2 4 (by decide)))⟩
  unfold s104A
  rw [card_union_of_disjoint d4, card_union_of_disjoint d3, card_union_of_disjoint d2,
    card_union_of_disjoint d1]
  simp only [card_product, hB, hR, hc]
  simp [s104sz]

lemma s104_act_out {v : Fin n} (hv : v ∉ s062U ω) : (s104Spec ω).act v = univ := by
  ext r
  simp only [Spec.act, mem_filter, mem_univ, true_and, iff_true]
  exact fun h => hv (s104_req_O_sub ω r h)

lemma s104_H_eq (ω : Fin 7 → Finset (Fin n)) (v : Fin n) (r : Fin 8) :
    (s104req ω r).H v = s062H s104rq ω v r := by
  obtain ⟨e1, e2⟩ := s104_req_X ω r
  simp only [Req.H, s062H, e1, e2]

/-- At an outside point: `Pr(E_v) = e₀`. -/
lemma s104_pr_E (hω : ω ∈ s062Cfg n (s104sz k c m b d r e)) {v : Fin n} (hv : v ∉ s062U ω) :
    pr p ((s104Spec ω).E v) = s062e0 (1 - p) (s104sz k c m b d r e) s104rq := by
  rw [← s062_pr_E (p := p) hω s104_rq_inj hv]
  refine pr_congr fun x => ?_
  simp only [Spec.E, s104_act_out hv, mem_univ, forall_const, s062E]
  show (∀ r : Fin 8, ∃ i ∈ (s104req ω r).H v, x i = true) ↔ _
  simp only [s104_H_eq]

/-- `Pr(Core G_ω) = q^α e₀^{n-t}`. -/
lemma s104_pr_core (hmb : m ≤ b) (hdr : d ≤ r) (hω : ω ∈ s062Cfg n (s104sz k c m b d r e)) :
    pr p (s104Spec ω).Core = (1 - p) ^ (k * k + c * k + c * b + m * r + d * e) *
      s062e0 (1 - p) (s104sz k c m b d r e) s104rq ^ (n - (k + c + b + r + e)) := by
  rw [gsm_pr_core _ (s104_valid ω), show (s104Spec ω).U = s062U ω from rfl,
    Finset.prod_congr rfl fun v hv => s104_pr_E (p := p) hω (mem_sdiff.1 hv).2, Finset.prod_const]
  have h1 : (s104Spec ω).Pos.card = 0 := rfl
  have h2 : (s104Spec ω).Neg = s104A ω := rfl
  rw [h1, h2, s104_card_A hmb hdr hω, pow_zero, one_mul, card_sdiff, inter_univ, card_univ,
    Fintype.card_fin, s104_card_U hmb hdr hω]

/-- The requirements of the points of the configuration never use a forbidden arrow. -/
lemma s104_H_A (hω : ω ∈ s062Cfg n (s104sz k c m b d r e)) {v : Fin n} {rr : Fin 8}
    (hr : v ∉ (s104req ω rr).O) : Disjoint ((s104req ω rr).H v) (s104A ω) := by
  rw [Finset.disjoint_left]
  rintro ⟨u, w⟩ hi hA
  rw [s104_mem_A] at hA
  have dj := fun {a a'} (h : a ≠ a') {u} (hu : u ∈ ω a) => s104_dj hω h hu
  fin_cases rr <;> simp [s104req, Req.H] at hi hr <;>
    rcases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩ <;>
    obtain ⟨hx, rfl⟩ := hi <;>
    first
    | exact absurd h2 (s104_dj hω (by decide) hx)
    | exact absurd h1 (s104_dj hω (by decide) hx)
    | exact hr (s062_sub_U ω _ h2)
    | tauto

/-- **One configuration from below**: `Pr(G_ω) ≥ q^α e₀^{n-t} (1 - 8 t ε)`. -/
theorem s104_pr_G_ge (hp : 0 ≤ p) (hp1 : p ≤ 1) (hmb : m ≤ b) (hdr : d ≤ r)
    (hω : ω ∈ s062Cfg n (s104sz k c m b d r e)) {ε : ℝ}
    (hε : ∀ rr, (1 - p) ^ s104sz k c m b d r e (s104rq rr).1 ≤ ε) :
    (1 - p) ^ (k * k + c * k + c * b + m * r + d * e) *
      s062e0 (1 - p) (s104sz k c m b d r e) s104rq ^ (n - (k + c + b + r + e)) *
      (1 - 8 * (k + c + b + r + e : ℕ) * ε) ≤ pr p (s104G ω) := by
  have h := gsm_pr_holds_ge hp hp1 (s104Spec ω) (s104_valid ω)
  rw [s104_pr_core hmb hdr hω] at h
  have hc0 : 0 ≤ (1 - p) ^ (k * k + c * k + c * b + m * r + d * e) *
      s062e0 (1 - p) (s104sz k c m b d r e) s104rq ^ (n - (k + c + b + r + e)) :=
    mul_nonneg (pow_nonneg (by linarith) _)
      (pow_nonneg (s062e0_nonneg (by linarith) (by linarith) _ _) _)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hc0) h
  have hsum : ∑ v ∈ (s104Spec ω).U, ∑ rr ∈ (s104Spec ω).act v,
      (1 - p) ^ ((((s104Spec ω).req rr).H v) \ ((s104Spec ω).Pos ∪ (s104Spec ω).Neg)).card ≤
      ∑ v ∈ s062U ω, ∑ rr : Fin 8, ε := by
    have hε0 : 0 ≤ ε := le_trans (pow_nonneg (by linarith) _) (hε 0)
    refine Finset.sum_le_sum fun v _ => (Finset.sum_le_sum fun rr hrr => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hε0)
    have hO : v ∉ (s104req ω rr).O := (mem_filter.1 hrr).2
    have e1 : ((s104Spec ω).req rr).H v \ ((s104Spec ω).Pos ∪ (s104Spec ω).Neg) =
        (s104req ω rr).H v := by
      rw [show (s104Spec ω).Pos ∪ (s104Spec ω).Neg = s104A ω from empty_union _]
      exact sdiff_eq_self_of_disjoint (s104_H_A hω hO)
    rw [show (s104Spec ω).req rr = s104req ω rr from rfl] at e1 ⊢
    rw [e1, Req.card_H, (s104_req_X ω rr).1, s104_card hω]
    exact hε rr
  simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  push_cast at hsum
  rw [s104_card_U hmb hdr hω] at hsum
  have : (8 : ℝ) * ((k + c + b + r + e : ℕ) : ℝ) * ε = ((k + c + b + r + e : ℕ) : ℝ) * (8 * ε) :=
    by ring
  linarith

/-! ## The costs of the exclusions -/

/-- The point `v` sends an arrow into `Y`. -/
lemma s104_dep_to (v : Fin n) (Y : Finset (Fin n)) :
    Modal.Random.DependsOn (fun x : Fin n × Fin n → Bool => ∃ w ∈ Y, x (v, w) = true) ↑({v} ×ˢ Y) :=
  fun x y h => by
    constructor
    · rintro ⟨w, hw, hx⟩
      exact ⟨w, hw, by rw [← h (v, w) (by simp [hw])]; exact hx⟩
    · rintro ⟨w, hw, hx⟩
      exact ⟨w, hw, by rw [h (v, w) (by simp [hw])]; exact hx⟩

/-- **One outside point and a second set `Y` for an outward requirement.** -/
lemma s104_pr_EY (hp : 0 ≤ p) (hp1 : p ≤ 1) (hω : ω ∈ s062Cfg n (s104sz k c m b d r e))
    {v : Fin n} (hv : v ∉ s062U ω)
    {a : Fin 7} {rX : Fin 8} (hrX : s104rq rX = (a, true)) {Y : Finset (Fin n)}
    (hYc : Y.card = (ω a).card)
    (hY : ∀ rr, rr ≠ rX → (s104rq rr).2 = true → Disjoint (ω (s104rq rr).1) Y) :
    pr p (fun x => (s104Spec ω).E v x ∧ ∃ w ∈ Y, x (v, w) = true) ≤
      s062e0 (1 - p) (s104sz k c m b d r e) s104rq *
        (1 - (1 - p) ^ (ω a).card * (1 - (1 - p) ^ (Y \ ω a).card)) := by
  classical
  set q := 1 - p
  set H : Fin 8 → Finset (Fin n × Fin n) := fun rr => s062H s104rq ω v rr with hH
  set J := (univ : Finset (Fin 8)).erase rX
  have hHX : H rX = {v} ×ˢ ω a := by simp [hH, s062H, hrX]
  have hvU : ∀ a', v ∉ ω a' := fun a' h => hv (s062_sub_U ω a' h)
  -- the event as a conjunction
  have hiff : ∀ x, ((s104Spec ω).E v x ∧ ∃ w ∈ Y, x (v, w) = true) ↔
      ((∀ i ∈ (∅ : Finset (Fin n × Fin n)), x i = false) ∧ ∀ rr ∈ J, ∃ i ∈ H rr, x i = true) ∧
        ((∃ w ∈ ω a, x (v, w) = true) ∧ ∃ w ∈ Y, x (v, w) = true) := by
    intro x
    simp only [Spec.E, s104_act_out hv, mem_univ, forall_const]
    show (∀ r : Fin 8, ∃ i ∈ (s104req ω r).H v, x i = true) ∧ _ ↔ _
    simp only [s104_H_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨by simp, fun rr _ => h1 rr⟩, ?_, h2⟩
      obtain ⟨⟨u, w⟩, hi, hx⟩ := h1 rX
      rw [show s062H s104rq ω v rX = H rX from rfl, hHX, mem_product, mem_singleton] at hi
      obtain ⟨rfl, hw⟩ := hi
      exact ⟨w, hw, hx⟩
    · rintro ⟨⟨-, h1⟩, ⟨w, hw, hx⟩, h2⟩
      refine ⟨fun rr => ?_, h2⟩
      by_cases hr : rr = rX
      · rw [hr]
        exact ⟨(v, w), by rw [show s062H s104rq ω v rX = H rX from rfl, hHX]; simp [hw], hx⟩
      · exact h1 rr (mem_erase.2 ⟨hr, mem_univ _⟩)
  rw [pr_congr hiff]
  -- independence
  have hdep1 : Modal.Random.DependsOn (fun x : Fin n × Fin n → Bool =>
      (∀ i ∈ (∅ : Finset (Fin n × Fin n)), x i = false) ∧ ∀ rr ∈ J, ∃ i ∈ H rr, x i = true)
      (⋃ rr ∈ J, ↑(H rr)) := by
    have := DependsOn.forall_finset J (fun rr x => ∃ i ∈ H rr, x i = true) (fun rr => ↑(H rr))
      fun rr _ => dep_someTrue _
    intro x y hxy
    simp only [notMem_empty, IsEmpty.forall_iff, implies_true, true_and]
    exact this x y hxy
  have hdep2 : Modal.Random.DependsOn (fun x : Fin n × Fin n → Bool =>
      (∃ w ∈ ω a, x (v, w) = true) ∧ ∃ w ∈ Y, x (v, w) = true) (↑({v} ×ˢ (ω a ∪ Y))) := by
    have := (s104_dep_to v (ω a)).and (s104_dep_to v Y)
    refine this.mono ?_
    intro i hi
    simp only [Set.mem_union, mem_coe, mem_product, mem_singleton, mem_union] at hi ⊢
    tauto
  have hdisj : Disjoint (⋃ rr ∈ J, (↑(H rr) : Set (Fin n × Fin n))) ↑({v} ×ˢ (ω a ∪ Y)) := by
    refine Set.disjoint_iUnion₂_left.2 fun rr hrr => Finset.disjoint_coe.2 ?_
    have hne : rr ≠ rX := (mem_erase.1 hrr).1
    rw [Finset.disjoint_left]
    rintro ⟨u, w⟩ h1 h2
    simp only [mem_product, mem_singleton, mem_union] at h2
    obtain ⟨rfl, hw⟩ := h2
    simp only [hH, s062H] at h1
    split_ifs at h1 with ho
    · simp only [mem_product, mem_singleton] at h1
      have ha : (s104rq rr).1 ≠ a := fun e' => hne (s104_rq_inj (by
        rw [hrX]; exact Prod.ext e' ho))
      rcases hw with hw | hw
      · exact s104_dj hω ha h1.2 hw
      · exact Finset.disjoint_left.1 (hY rr hne ho) h1.2 hw
    · simp only [mem_product, mem_singleton] at h1
      exact hvU _ h1.1
  rw [pr_and hdep1 hdep2 hdisj]
  -- the two factors
  have hcardH : ∀ rr, (H rr).card = s104sz k c m b d r e (s104rq rr).1 := fun rr =>
    s062_card_H hω s104rq v rr
  have e7 := pr_req (p := p) (∅ : Finset (Fin n × Fin n)) J H (fun _ _ => disjoint_empty_left _)
    fun r1 _ r2 _ h => s062_H_disj hω s104_rq_inj hv h
  rw [e7, card_empty, pow_zero, one_mul]
  have hF := pr_row_both (p := p) v (ω a) Y
  rw [hF]
  have he0 : s062e0 q (s104sz k c m b d r e) s104rq =
      (1 - q ^ (ω a).card) * ∏ rr ∈ J, (1 - q ^ (H rr).card) := by
    unfold s062e0
    rw [← Finset.mul_prod_erase univ _ (mem_univ rX)]
    congr 1
    · rw [hrX, s104_card hω]
    · exact Finset.prod_congr rfl fun rr _ => by rw [hcardH]
  rw [he0]
  have hU : (ω a ∪ Y).card = (ω a).card + (Y \ ω a).card := by
    rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_self_eq_union]
  rw [hU, hYc, pow_add]
  have hq0 : 0 ≤ q := by simp only [q]; linarith
  have hq1 : q ≤ 1 := by simp only [q]; linarith
  have hP0 : 0 ≤ ∏ rr ∈ J, (1 - q ^ (H rr).card) :=
    Finset.prod_nonneg fun rr _ => sub_nonneg.2 (pow_le_one₀ hq0 hq1)
  have hB1 : q ^ (Y \ ω a).card ≤ 1 := pow_le_one₀ hq0 hq1
  have key : ((1 - q ^ (ω a).card) * ∏ rr ∈ J, (1 - q ^ (H rr).card)) *
      (1 - q ^ (ω a).card * (1 - q ^ (Y \ ω a).card)) -
      (∏ rr ∈ J, (1 - q ^ (H rr).card)) * (1 - q ^ (ω a).card - q ^ (ω a).card +
        q ^ (ω a).card * q ^ (Y \ ω a).card) =
      (∏ rr ∈ J, (1 - q ^ (H rr).card)) * ((q ^ (ω a).card) ^ 2 *
        (1 - q ^ (Y \ ω a).card)) := by ring
  have := mul_nonneg hP0 (mul_nonneg (sq_nonneg (q ^ (ω a).card)) (sub_nonneg.2 hB1))
  linarith

/-- **The cost of a second set `Y` for an outward requirement** (`N2`, `N3`). -/
theorem s104_pr_kill_out (hp : 0 ≤ p) (hp1 : p ≤ 1) (hmb : m ≤ b) (hdr : d ≤ r)
    (hω : ω ∈ s062Cfg n (s104sz k c m b d r e)) {a : Fin 7} {rX : Fin 8}
    (hrX : s104rq rX = (a, true)) {Y : Finset (Fin n)} (hYU : Y ⊆ s062U ω)
    (hYc : Y.card = (ω a).card)
    (hY : ∀ rr, rr ≠ rX → (s104rq rr).2 = true → Disjoint (ω (s104rq rr).1) Y) :
    pr p (fun x => s104G ω x ∧ ∀ v ∉ s062U ω, ∃ w ∈ Y, x (v, w) = true) ≤
      (1 - p) ^ (k * k + c * k + c * b + m * r + d * e) *
        (s062e0 (1 - p) (s104sz k c m b d r e) s104rq *
          (1 - (1 - p) ^ (ω a).card * (1 - (1 - p) ^ (Y \ ω a).card))) ^
          (n - (k + c + b + r + e)) := by
  set σ := s104Spec ω
  have hv := s104_valid ω
  have hmono : pr p (fun x => s104G ω x ∧ ∀ v ∉ s062U ω, ∃ w ∈ Y, x (v, w) = true) ≤
      pr p (fun x => σ.Pre x ∧ ∀ v ∈ univ \ σ.U, σ.E v x ∧ ∃ w ∈ Y, x (v, w) = true) :=
    pr_mono hp hp1 fun x ⟨hg, hy⟩ => ⟨hg.1, fun v hvU => ⟨hg.2 v, hy v (mem_sdiff.1 hvU).2⟩⟩
  refine hmono.trans ?_
  have hA : Modal.Random.DependsOn σ.Pre ↑(σ.U ×ˢ σ.U) :=
    (gsm_dep_pre σ).mono (Finset.coe_subset.2 (gsm_pre_sub σ hv))
  rw [gsm_pr_in_out hA (fun v x => σ.E v x ∧ ∃ w ∈ Y, x (v, w) = true) fun v _ =>
    ((gsm_dep_E σ hv.X_sub v).and (s104_dep_to v Y)).mono (by
      refine Set.union_subset subset_rfl ?_
      intro i hi
      simp only [mem_coe, mem_product, mem_singleton] at hi
      simp only [s062KK, mem_coe, mem_union, mem_product, mem_singleton]
      exact Or.inl ⟨hi.1, hYU hi.2⟩)]
  rw [gsm_pr_pre σ hv, show σ.Pos.card = 0 from rfl, pow_zero, one_mul,
    show σ.Neg = s104A ω from rfl, s104_card_A hmb hdr hω]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) _)
  have hcard : (univ \ σ.U).card = n - (k + c + b + r + e) := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin,
      show σ.U = s062U ω from rfl, s104_card_U hmb hdr hω]
  rw [← hcard, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun v _ => pr_nonneg hp hp1 _) fun v hvU =>
    s104_pr_EY hp hp1 hω (mem_sdiff.1 hvU).2 hrX hYc hY

/-- **The cost of prescribed absent arrows** (`N4`). -/
theorem s104_pr_kill_abs (hp : 0 ≤ p) (hp1 : p ≤ 1) (hmb : m ≤ b) (hdr : d ≤ r)
    (hω : ω ∈ s062Cfg n (s104sz k c m b d r e)) {K : Finset (Fin n × Fin n)}
    (hK : K ⊆ s062U ω ×ˢ s062U ω) (hKA : Disjoint K (s104A ω)) :
    pr p (fun x => s104G ω x ∧ ∀ i ∈ K, x i = false) ≤
      (1 - p) ^ (k * k + c * k + c * b + m * r + d * e) *
        s062e0 (1 - p) (s104sz k c m b d r e) s104rq ^ (n - (k + c + b + r + e)) *
        (1 - p) ^ K.card := by
  have h := gsm_pr_core_absent (p := p) (s104Spec ω) (s104_valid ω) hK
    (by rw [show (s104Spec ω).Pos ∪ (s104Spec ω).Neg = s104A ω from empty_union _]; exact hKA)
  rw [s104_pr_core hmb hdr hω] at h
  rw [← h]
  exact pr_mono hp hp1 fun x ⟨hg, hk⟩ => ⟨Spec.holds_core hg, hk⟩

end Modal.S104
