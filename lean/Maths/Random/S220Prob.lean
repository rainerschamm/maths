import Maths.Random.S220Event
import Maths.Statements.S217.Bound

/-!
# S220: the probability of the event `F(D, pt)` at `p = 1/2`

For an admissible choice (`Valid`) with `|D| = s`, and `x = 2^{-s}`:

* the prescribed arrows are `s² + κ s` different arrows (`card_preSet`);
* the bad events of different points `v ∉ D ∪ pt(Sl Q)` are independent of each other and of the
  prescribed arrows;
* `Pr(Y = Y₀) = w(Y₀)` (`pr_Yof_eq`), so `Pr((h, b, Y) bad) = β_{hb}` for fixed `h, b`
  (`pr_bad_Yof`);
* `Pr(B_v) ≥ a(s) = λ x (1 - x) + (β₁₁ / 2)(1 - x)²` (`pr_badEv_ge`; the book's exact formulae
  for `Pr(B_v)` give this lower bound, and we prove the lower bound from the same decomposition);
* hence `Pr(F(D, pt)) ≤ 2^{-s²-κs} (1 - a(s))^{n-s-k}` (`pr_Fev_le`).
-/

namespace Modal.S220

open Finset Modal.Random

variable {τ : T3} {Q : Finset T2}

/-! ## Counting the slots -/

lemma card_out : (univ.filter fun j : Sl Q => outS τ Q j = true).card = kk τ Q := by
  rw [card_filter, Fintype.sum_option]
  simp only [outS, ↓reduceIte, sum_const, card_univ, Fintype.card_coe, smul_eq_mul, mul_one, kk]
  by_cases h : rho1 τ = d1 <;> simp [h, add_comm]

lemma card_lab (u : T1) :
    (univ.filter fun j : Sl Q => outS τ Q j = true ∧ labS τ Q j = u).card = mm τ Q u := by
  rw [card_filter, Fintype.sum_option]
  simp only [outS, labS, true_and, mm]
  rw [card_filter, ← sum_coe_sort Q]
  by_cases h : rho1 τ = d1 <;> simp [h]

lemma sum_cut :
    ∑ j : Sl Q, ((if inC τ Q j = true then 1 else 0) + (if outC τ Q j = true then 1 else 0)) =
      nu τ Q := by
  rw [Fintype.sum_option, nu, ← sum_coe_sort Q]
  congr 1
  · by_cases h : rho1 τ = d1
    · simp [inC, outC, h]
    · simp only [inC, outC, h, decide_false, Bool.not_false, Bool.true_and, ↓reduceIte, cutR]
      by_cases h1 : τ.1 = true <;> by_cases h2 : ∃ σ ∈ τ.2, tOf σ = d1 <;> simp [h1, h2]
  · refine sum_congr rfl fun σ _ => ?_
    simp only [inC, outC, cut]
    by_cases h1 : σ.1.1 = true <;> by_cases h2 : d1 ∈ σ.1.2 <;> simp [h1, h2]

lemma inC_out {j : Sl Q} (h : inC τ Q j = true) : outS τ Q j = true := by
  rcases j with _ | σ
  · simp only [inC, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    simp [outS, h.1]
  · rfl

lemma outC_out {j : Sl Q} (h : outC τ Q j = true) : outS τ Q j = true := by
  rcases j with _ | σ
  · simp only [outC, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    simp [outS, h.1]
  · rfl

/-! ## The weights -/

lemma wY_nonneg (Y : Finset T1) : 0 ≤ wY τ Q Y := by
  unfold wY
  refine mul_nonneg (prod_nonneg fun u _ => ?_) (prod_nonneg fun u _ => by positivity)
  have : (1 / 2 : ℚ) ^ mm τ Q u ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

lemma sum_wY : ∑ Y ∈ (UU τ Q).powerset, wY τ Q Y = 1 := by
  unfold wY
  rw [← Finset.prod_add]
  exact prod_eq_one fun u _ => by ring

lemma beta_nonneg (h b : Bool) : 0 ≤ beta τ Q h b :=
  sum_nonneg fun Y _ => by split_ifs; exacts [wY_nonneg Y, le_rfl]

lemma beta_le_one (h b : Bool) : beta τ Q h b ≤ 1 := by
  rw [← sum_wY (τ := τ) (Q := Q)]
  exact sum_le_sum fun Y _ => by split_ifs; exacts [le_rfl, wY_nonneg Y]

lemma lam_nonneg : 0 ≤ lam τ Q := by
  have := beta_nonneg (τ := τ) (Q := Q)
  unfold lam; split_ifs
  · linarith [this true false]
  · linarith [this true false, this false true]

lemma lam_le_one : lam τ Q ≤ 1 := by
  have := beta_le_one (τ := τ) (Q := Q)
  have h0 := beta_nonneg (τ := τ) (Q := Q)
  unfold lam; split_ifs
  · linarith [this true false, h0 true false]
  · linarith [this true false, this false true]

/-! ## The sets of arrows -/

variable {n : ℕ} {D : Finset (Fin n)} {pt : Sl Q → Fin n}

/-- `D` and the points of the slots. -/
def Sp (D : Finset (Fin n)) (pt : Sl Q → Fin n) : Finset (Fin n) := D ∪ univ.image pt

/-- The arrows that decide whether `v` is bad. -/
def Kv (D : Finset (Fin n)) (pt : Sl Q → Fin n) (v : Fin n) : Finset (Fin n × Fin n) :=
  Sp D pt ×ˢ {v} ∪ {v} ×ˢ Sp D pt

lemma mem_Sp_pt (j : Sl Q) : pt j ∈ Sp D pt := mem_union_right _ (mem_image_of_mem _ (mem_univ _))

lemma mem_Sp_D {u : Fin n} (hu : u ∈ D) : u ∈ Sp D pt := mem_union_left _ hu

lemma notMem_Sp {v : Fin n} (hv : v ∈ Rest Q D pt) : v ∉ Sp D pt := by
  simpa [Rest, Sp] using hv

lemma preSet_sub : preSet τ Q D pt ⊆ Sp D pt ×ˢ Sp D pt := by
  intro e he
  simp only [preSet, mem_union, mem_biUnion, mem_univ, true_and] at he
  rcases he with he | ⟨j, hj | hj⟩
  · obtain ⟨h1, h2⟩ := mem_product.1 he
    exact mem_product.2 ⟨mem_Sp_D h1, mem_Sp_D h2⟩
  · split_ifs at hj
    · obtain ⟨h1, h2⟩ := mem_product.1 hj
      rw [mem_singleton] at h2
      exact mem_product.2 ⟨mem_Sp_D h1, h2 ▸ mem_Sp_pt j⟩
    · simp at hj
  · split_ifs at hj
    · obtain ⟨h1, h2⟩ := mem_product.1 hj
      rw [mem_singleton] at h1
      exact mem_product.2 ⟨h1 ▸ mem_Sp_pt j, mem_Sp_D h2⟩
    · simp at hj

lemma disjoint_Kv_of_sub {A : Finset (Fin n × Fin n)} (hA : A ⊆ Sp D pt ×ˢ Sp D pt) {v : Fin n}
    (hv : v ∉ Sp D pt) : Disjoint (A : Set (Fin n × Fin n)) (Kv D pt v : Set _) := by
  rw [Set.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  obtain ⟨ha, hb⟩ := mem_product.1 (hA h1)
  simp only [Kv, coe_union, Set.mem_union, mem_coe, mem_product, mem_singleton] at h2
  rcases h2 with ⟨-, rfl⟩ | ⟨rfl, -⟩
  · exact hv hb
  · exact hv ha

lemma disjoint_Kv {v v' : Fin n} (hv : v ∉ Sp D pt) (hv' : v' ∉ Sp D pt) (h : v ≠ v') :
    Disjoint (Kv D pt v : Set (Fin n × Fin n)) (Kv D pt v' : Set _) := by
  rw [Set.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  simp only [Kv, coe_union, Set.mem_union, mem_coe, mem_product, mem_singleton] at h1 h2
  rcases h1 with ⟨ha, rfl⟩ | ⟨rfl, hb⟩ <;> rcases h2 with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
  · exact h hb'
  · exact hv' (ha' ▸ ha)
  · exact hv ha'
  · exact h ha'

/-- **The prescribed arrows are `s² + κ s` different arrows.** -/
lemma card_preSet (hV : Valid τ Q D pt) :
    (preSet τ Q D pt).card = D.card ^ 2 + nu τ Q * D.card := by
  classical
  obtain ⟨-, hinj, hout⟩ := hV
  have hin : ∀ j, inC τ Q j = true → pt j ∉ D := fun j h => (hout j).2 (inC_out h)
  have hou : ∀ j, outC τ Q j = true → pt j ∉ D := fun j h => (hout j).2 (outC_out h)
  set piece : Sl Q → Finset (Fin n × Fin n) := fun j =>
    (if inC τ Q j then D ×ˢ {pt j} else ∅) ∪ (if outC τ Q j then {pt j} ×ˢ D else ∅)
  have hmem : ∀ j e, e ∈ piece j ↔ (inC τ Q j = true ∧ e.1 ∈ D ∧ e.2 = pt j) ∨
      (outC τ Q j = true ∧ e.1 = pt j ∧ e.2 ∈ D) := by
    rintro j ⟨a, b⟩
    simp only [piece, mem_union]
    by_cases h1 : inC τ Q j = true <;> by_cases h2 : outC τ Q j = true <;>
      simp [h1, h2] <;> aesop
  have hpiece : ∀ j, (piece j).card =
      ((if inC τ Q j = true then 1 else 0) + (if outC τ Q j = true then 1 else 0)) * D.card := by
    intro j
    simp only [piece]
    rw [card_union_of_disjoint]
    · split_ifs <;> simp <;> ring
    · split_ifs with h1 h2
      · rw [disjoint_left]
        rintro ⟨a, b⟩ h3 h4
        simp only [mem_product, mem_singleton] at h3 h4
        exact hin j h1 (h4.1 ▸ h3.1)
      all_goals simp
  have hdisj : ((univ : Finset (Sl Q)) : Set (Sl Q)).PairwiseDisjoint piece := by
    intro j _ j' _ hjj'
    rw [Function.onFun, disjoint_left]
    intro e h1 h2
    rw [hmem] at h1 h2
    rcases h1 with ⟨i1, a1, b1⟩ | ⟨i1, a1, b1⟩ <;> rcases h2 with ⟨i2, a2, b2⟩ | ⟨i2, a2, b2⟩
    · exact hjj' (hinj (b1.symm.trans b2))
    · exact hou j' i2 (a2 ▸ a1)
    · exact hou j i1 (a1 ▸ a2)
    · exact hjj' (hinj (a1.symm.trans a2))
  have hD : Disjoint (D ×ˢ D) (univ.biUnion piece) := by
    rw [disjoint_left]
    intro e h1 h2
    obtain ⟨j, -, hj⟩ := mem_biUnion.1 h2
    obtain ⟨a1, b1⟩ := mem_product.1 h1
    rcases (hmem j e).1 hj with ⟨i, -, b⟩ | ⟨i, a, -⟩
    · exact hin j i (b ▸ b1)
    · exact hou j i (a ▸ a1)
  rw [preSet, card_union_of_disjoint hD, card_product, card_biUnion hdisj,
    sum_congr rfl fun j _ => hpiece j, ← sum_mul, sum_cut]
  ring

/-- At most `s + k` points are in `D` or special. -/
lemma card_Sp_le (hV : Valid τ Q D pt) : (Sp D pt).card ≤ D.card + kk τ Q := by
  classical
  obtain ⟨-, -, hout⟩ := hV
  have : Sp D pt ⊆ D ∪ (univ.filter fun j => outS τ Q j = true).image pt := by
    intro u hu
    rcases mem_union.1 hu with h | h
    · exact mem_union_left _ h
    · obtain ⟨j, -, rfl⟩ := mem_image.1 h
      by_cases hj : pt j ∈ D
      · exact mem_union_left _ hj
      · exact mem_union_right _ (mem_image_of_mem _ (by simpa using (hout j).1 hj))
  calc (Sp D pt).card ≤ (D ∪ (univ.filter fun j => outS τ Q j = true).image pt).card :=
        card_le_card this
    _ ≤ D.card + ((univ.filter fun j => outS τ Q j = true).image pt).card := card_union_le _ _
    _ ≤ D.card + kk τ Q := by
        rw [← card_out (τ := τ) (Q := Q)]
        exact Nat.add_le_add_left card_image_le _

lemma card_Rest_ge (hV : Valid τ Q D pt) : n - D.card - kk τ Q ≤ (Rest Q D pt).card := by
  have h := card_Sp_le hV
  have : Rest Q D pt = univ \ Sp D pt := rfl
  rw [this, card_sdiff, card_univ, Fintype.card_fin, inter_univ]
  omega

/-! ## General facts on `pr` -/

section general

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}

lemma pr_false : pr p (fun _ : ι → Bool => False) = 0 := by simp [pr]

lemma pr_or_disj {A B : (ι → Bool) → Prop} (h : ∀ x, ¬ (A x ∧ B x)) :
    pr p (fun x => A x ∨ B x) = pr p A + pr p B := by
  classical
  unfold pr
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hA : A x <;> by_cases hB : B x
  · exact absurd ⟨hA, hB⟩ (h x)
  all_goals simp [hA, hB]

lemma pr_eq_sum_fiber {β : Type*} [DecidableEq β] (A : (ι → Bool) → Prop) (f : (ι → Bool) → β)
    (P : Finset β) (hf : ∀ x, f x ∈ P) :
    pr p A = ∑ y ∈ P, pr p (fun x => A x ∧ f x = y) := by
  classical
  unfold pr
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases hA : A x
  · simp only [hA, true_and, ↓reduceIte]
    rw [sum_ite_eq P (f x) (fun _ => Modal.Random.wt p x)]
    simp [hf x]
  · simp [hA]

omit [Fintype ι] [DecidableEq ι] in
lemma dep_decide (K : Finset ι) (h : Bool) :
    Modal.Random.DependsOn (fun x : ι → Bool => decide (∃ i ∈ K, x i = true) = h) ↑K :=
  fun x y hxy => by
  have := Modal.S217.dep_someTrue K x y hxy
  show decide _ = h ↔ decide _ = h
  rw [Bool.decide_congr this]

/-- `Pr(some arrow of a set of `m` is present) = 1 - 2^{-m}`, and `2^{-m}` for none. -/
noncomputable def pH (h : Bool) (m : ℕ) : ℝ := if h then 1 - (1 / 2) ^ m else (1 / 2) ^ m

lemma pr_decide (K : Finset ι) (h : Bool) :
    pr (1 / 2) (fun x : ι → Bool => decide (∃ i ∈ K, x i = true) = h) = pH h K.card := by
  cases h
  · rw [pr_congr (fun x => by simp : ∀ x : ι → Bool,
      decide (∃ i ∈ K, x i = true) = false ↔ ∀ i ∈ K, x i = false), pr_allFalse]
    norm_num [pH]
  · rw [pr_congr (fun x => by simp : ∀ x : ι → Bool,
      decide (∃ i ∈ K, x i = true) = true ↔ ∃ i ∈ K, x i = true), pr_someTrue]
    norm_num [pH]

lemma pH_nonneg (h : Bool) (m : ℕ) : 0 ≤ pH h m := by
  have : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold pH; split_ifs
  · linarith
  · positivity

end general

/-! ## The law of `Y` -/

/-- The arrows from `v` to the special points of 1-type `u`. -/
def G (pt : Sl Q → Fin n) (v : Fin n) (u : T1) : Finset (Fin n × Fin n) :=
  (univ.filter fun j => outS τ Q j = true ∧ labS τ Q j = u).image fun j => (v, pt j)

/-- The arrows from `v` to the special points. -/
def KY (pt : Sl Q → Fin n) (v : Fin n) : Finset (Fin n × Fin n) :=
  {v} ×ˢ (univ.filter fun j => outS τ Q j = true).image pt

lemma Yof_sub (v : Fin n) (x : Fin n × Fin n → Bool) : Yof τ Q pt v x ⊆ UU τ Q := by
  intro u hu
  simp only [Yof, mem_filter, mem_univ, true_and] at hu
  obtain ⟨j, hj, hl, -⟩ := hu
  simp only [UU, mem_filter, mem_univ, true_and]
  rw [← card_lab (τ := τ) (Q := Q), card_pos]
  exact ⟨j, by simp [hj, hl]⟩

lemma dep_Yof (v : Fin n) (P : Finset T1 → Prop) :
    Modal.Random.DependsOn (fun x => P (Yof τ Q pt v x)) ↑(KY (τ := τ) pt v) := fun x y hxy => by
  have : Yof τ Q pt v x = Yof τ Q pt v y := by
    ext u
    simp only [Yof, mem_filter, mem_univ, true_and]
    refine exists_congr fun j => and_congr_right fun hj => and_congr_right fun _ => ?_
    rw [hxy (v, pt j) (by simp [KY]; exact ⟨j, hj, rfl⟩)]
  simp only [this]

lemma pr_Yof_eq (hinj : Function.Injective pt) (v : Fin n) (Y : Finset T1) :
    pr (1 / 2) (fun x => Yof τ Q pt v x = Y) = (wY τ Q Y : ℝ) := by
  classical
  set B : T1 → (Fin n × Fin n → Bool) → Prop := fun u x =>
    if u ∈ Y then ∃ i ∈ G (τ := τ) pt v u, x i = true else ∀ i ∈ G (τ := τ) pt v u, x i = false
  have hiff : ∀ x, Yof τ Q pt v x = Y ↔ ∀ u ∈ (univ : Finset T1), B u x := by
    intro x
    have hG : ∀ u, (∃ i ∈ G (τ := τ) pt v u, x i = true) ↔
        ∃ j, outS τ Q j = true ∧ labS τ Q j = u ∧ x (v, pt j) = true := fun u => by
      simp only [G, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨j, ⟨h1, h2⟩, rfl⟩, h3⟩; exact ⟨j, h1, h2, h3⟩
      · rintro ⟨j, h1, h2, h3⟩; exact ⟨_, ⟨j, ⟨h1, h2⟩, rfl⟩, h3⟩
    rw [Finset.ext_iff]
    refine forall_congr' fun u => ?_
    simp only [Yof, mem_filter, mem_univ, true_and, B]
    split_ifs with hu
    · rw [hG]; simp [hu]
    · have := hG u
      simp only [hu]
      rw [← this]
      simp
  rw [pr_congr hiff]
  have hGcard : ∀ u, (G (τ := τ) pt v u).card = mm τ Q u := fun u => by
    rw [G, card_image_of_injective _ (fun j j' h => hinj (Prod.ext_iff.1 h).2), card_lab]
  rw [pr_forall_finset univ B (fun u => ↑(G (τ := τ) pt v u))]
  · have hB : ∀ u, pr (1 / 2) (B u) =
        if u ∈ Y then 1 - (1 / 2 : ℝ) ^ mm τ Q u else (1 / 2 : ℝ) ^ mm τ Q u := by
      intro u
      simp only [B]
      by_cases hu : u ∈ Y
      · simp only [hu, ↓reduceIte]; rw [pr_someTrue, hGcard]; norm_num
      · simp only [hu, ↓reduceIte]; rw [pr_allFalse, hGcard]; norm_num
    simp only [hB]
    rw [← prod_sdiff (subset_univ Y)]
    have h1 : ∏ u ∈ Y, (if u ∈ Y then 1 - (1 / 2 : ℝ) ^ mm τ Q u else (1 / 2 : ℝ) ^ mm τ Q u) =
        ∏ u ∈ Y, (1 - (1 / 2 : ℝ) ^ mm τ Q u) := prod_congr rfl fun u hu => by simp [hu]
    have h2 : ∏ u ∈ univ \ Y,
        (if u ∈ Y then 1 - (1 / 2 : ℝ) ^ mm τ Q u else (1 / 2 : ℝ) ^ mm τ Q u) =
        ∏ u ∈ UU τ Q \ Y, (1 / 2 : ℝ) ^ mm τ Q u := by
      rw [prod_congr rfl fun u hu => (by simp only [(mem_sdiff.1 hu).2, ↓reduceIte] :
        (if u ∈ Y then 1 - (1 / 2 : ℝ) ^ mm τ Q u else (1 / 2 : ℝ) ^ mm τ Q u) =
          (1 / 2 : ℝ) ^ mm τ Q u)]
      refine (prod_subset (sdiff_subset_sdiff (subset_univ _) le_rfl) fun u hu hu' => ?_).symm
      have : u ∉ UU τ Q := fun h => hu' (mem_sdiff.2 ⟨h, (mem_sdiff.1 hu).2⟩)
      simp only [UU, mem_filter, mem_univ, true_and, not_lt, Nat.le_zero] at this
      simp [this]
    rw [h1, h2, wY]
    push_cast
    ring
  · intro u _
    simp only [B]
    split_ifs
    · exact Modal.S217.dep_someTrue _
    · exact Modal.S217.dep_allEq _ _
  · intro u _ u' _ huu'
    rw [Set.disjoint_left]
    intro e h1 h2
    simp only [G, coe_image, coe_filter, mem_univ, true_and, Set.mem_image,
      Set.mem_ofPred_eq] at h1 h2
    obtain ⟨j, ⟨-, hj⟩, rfl⟩ := h1
    obtain ⟨j', ⟨-, hj'⟩, he⟩ := h2
    have : j' = j := hinj (Prod.ext_iff.1 he).2
    subst this
    exact huu' (hj.symm.trans hj')

end Modal.S220

namespace Modal.S220

open Finset Modal.Random

variable {τ : T3} {Q : Finset T2} {n : ℕ} {D : Finset (Fin n)} {pt : Sl Q → Fin n}

/-- `Pr((h, b, Y) bad) = β_{hb}` for fixed `h, b`. -/
lemma pr_bad_Yof (hinj : Function.Injective pt) (v : Fin n) (h b : Bool) :
    pr (1 / 2) (fun x => Bad τ h b (Yof τ Q pt v x)) = (beta τ Q h b : ℝ) := by
  classical
  rw [pr_eq_sum_fiber _ (Yof τ Q pt v) (UU τ Q).powerset fun x => mem_powerset.2 (Yof_sub v x)]
  rw [beta]
  push_cast
  refine sum_congr rfl fun Y _ => ?_
  have hc : ∀ x, Bad τ h b (Yof τ Q pt v x) ∧ Yof τ Q pt v x = Y ↔
      Bad τ h b Y ∧ Yof τ Q pt v x = Y := fun x => by
    constructor
    · rintro ⟨h1, rfl⟩; exact ⟨h1, rfl⟩
    · rintro ⟨h1, rfl⟩; exact ⟨h1, rfl⟩
  rw [pr_congr hc]
  by_cases hB : Bad τ h b Y
  · simp only [hB, true_and, ↓reduceIte]
    exact pr_Yof_eq hinj v Y
  · simp only [hB, false_and, ↓reduceIte]
    exact pr_false

/-- The lower bound `a(s) = λ x (1 - x) + (β₁₁ / 2)(1 - x)²` for `Pr(B_v)`, `x = 2^{-s}`. -/
noncomputable def aS (τ : T3) (Q : Finset T2) (s : ℕ) : ℝ :=
  (lam τ Q : ℝ) * ((1 / 2 : ℝ) ^ s * (1 - (1 / 2) ^ s)) +
    (beta τ Q true true : ℝ) / 2 * (1 - (1 / 2 : ℝ) ^ s) ^ 2

/-- The event: `r → v`, the hit and sees values are `h` and `b`, and `(h, b, Y)` is bad. -/
def EvA (D : Finset (Fin n)) (pt : Sl Q → Fin n) (v : Fin n) (h b : Bool)
    (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ ({(pt none, v)} : Finset (Fin n × Fin n)), x i = true) ∧
    (decide (∃ i ∈ D ×ˢ {v}, x i = true) = h ∧
      (decide (∃ i ∈ {v} ×ˢ D, x i = true) = b ∧ Bad τ h b (Yof τ Q pt v x)))

/-- The same when `r ∈ D` (then `v` is hit). -/
def EvB (D : Finset (Fin n)) (pt : Sl Q → Fin n) (v : Fin n) (b : Bool)
    (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ ({(pt none, v)} : Finset (Fin n × Fin n)), x i = true) ∧
    (decide (∃ i ∈ {v} ×ˢ D, x i = true) = b ∧ Bad τ true b (Yof τ Q pt v x))

lemma hit_iff (v : Fin n) (x : Fin n × Fin n → Bool) :
    (∃ u ∈ D, x (u, v) = true) ↔ ∃ i ∈ D ×ˢ {v}, x i = true := by
  simp

lemma sees_iff (v : Fin n) (x : Fin n × Fin n → Bool) :
    (∃ u ∈ D, x (v, u) = true) ↔ ∃ i ∈ {v} ×ˢ D, x i = true := by
  simp

lemma EvA_bad {v : Fin n} {h b : Bool} {x : Fin n × Fin n → Bool}
    (hx : EvA (τ := τ) D pt v h b x) : badEv τ Q D pt v x := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  refine ⟨h1 _ (mem_singleton_self _), ?_⟩
  rw [Bool.decide_congr (hit_iff v x), Bool.decide_congr (sees_iff v x), h2, h3]
  exact h4

lemma EvB_bad {v : Fin n} {b : Bool} {x : Fin n × Fin n → Bool} (hr : pt none ∈ D)
    (hx : EvB (τ := τ) D pt v b x) : badEv τ Q D pt v x := by
  obtain ⟨h1, h3, h4⟩ := hx
  have hrv := h1 _ (mem_singleton_self _)
  refine ⟨hrv, ?_⟩
  rw [Bool.decide_congr (sees_iff v x), h3, decide_eq_true ⟨pt none, hr, hrv⟩]
  exact h4

/-- Disjointness of sets of arrows, from the positions of `r`, `v` and the special points. -/
macro "disj220" : tactic => `(tactic| (
  rw [Set.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  simp only [KY, coe_product, coe_singleton, coe_image, coe_filter, coe_union, Set.mem_union,
    Set.mem_prod, Set.mem_singleton_iff, Set.mem_image, Set.mem_ofPred_eq, mem_univ, true_and,
    mem_coe, Prod.mk.injEq] at h1 h2
  aesop))

lemma pr_EvA (hV : Valid τ Q D pt) {v : Fin n} (hv : v ∈ Rest Q D pt) (hr : pt none ∉ D)
    (h b : Bool) :
    pr (1 / 2) (EvA (τ := τ) D pt v h b) =
      1 / 2 * (pH h D.card * (pH b D.card * (beta τ Q h b : ℝ))) := by
  obtain ⟨-, hinj, hout⟩ := hV
  have hvS := notMem_Sp hv
  have hvD : v ∉ D := fun h => hvS (mem_Sp_D h)
  have hpv : ∀ j, pt j ≠ v := fun j h => hvS (h ▸ mem_Sp_pt j)
  have hoD : ∀ j, outS τ Q j = true → pt j ∉ D := fun j h => (hout j).2 h
  clear hout hv
  unfold EvA
  rw [pr_and (Modal.S217.dep_allEq _ _) ((dep_decide _ _).and ((dep_decide _ _).and
    (dep_Yof v _))) (by disj220)]
  rw [pr_and (dep_decide _ _) ((dep_decide _ _).and (dep_Yof v _)) (by disj220)]
  rw [pr_and (dep_decide _ _) (dep_Yof v _) (by disj220)]
  rw [pr_allTrue, pr_decide, pr_decide, pr_bad_Yof hinj]
  simp

lemma pr_EvB (hV : Valid τ Q D pt) {v : Fin n} (hv : v ∈ Rest Q D pt) (b : Bool) :
    pr (1 / 2) (EvB (τ := τ) D pt v b) = 1 / 2 * (pH b D.card * (beta τ Q true b : ℝ)) := by
  obtain ⟨-, hinj, hout⟩ := hV
  have hvS := notMem_Sp hv
  have hvD : v ∉ D := fun h => hvS (mem_Sp_D h)
  have hpv : ∀ j, pt j ≠ v := fun j h => hvS (h ▸ mem_Sp_pt j)
  have hoD : ∀ j, outS τ Q j = true → pt j ∉ D := fun j h => (hout j).2 h
  clear hout hv
  unfold EvB
  rw [pr_and (Modal.S217.dep_allEq _ _) ((dep_decide _ _).and (dep_Yof v _)) (by disj220)]
  rw [pr_and (dep_decide _ _) (dep_Yof v _) (by disj220)]
  rw [pr_allTrue, pr_decide, pr_bad_Yof hinj]
  simp

/-- **The lower bound for `Pr(B_v)`.** -/
lemma pr_badEv_ge (hV : Valid τ Q D pt) {v : Fin n} (hv : v ∈ Rest Q D pt) :
    aS τ Q D.card ≤ pr (1 / 2) (badEv τ Q D pt v) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set x : ℝ := (1 / 2 : ℝ) ^ D.card with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hb := fun h b => (Rat.cast_nonneg (K := ℝ)).2 (beta_nonneg (τ := τ) (Q := Q) h b)
  by_cases hr : rho1 τ = d1
  · have hrD : pt none ∈ D := by
      by_contra h
      have := (hV.2.2 none).1 h
      simp [outS, hr] at this
    have hdisj : ∀ x, ¬ (EvB (τ := τ) D pt v false x ∧ EvB (τ := τ) D pt v true x) :=
      fun x ⟨h1, h2⟩ => absurd (h1.2.1.symm.trans h2.2.1) (by decide)
    calc aS τ Q D.card ≤ 1 / 2 * (pH false D.card * (beta τ Q true false : ℝ)) +
          1 / 2 * (pH true D.card * (beta τ Q true true : ℝ)) := by
          simp only [aS, lam, hr, ↓reduceIte, pH, Bool.false_eq_true, ← hx]
          push_cast
          have h1 := hb true false
          have h2 := hb true true
          have : x * (1 - x) ≤ x := by nlinarith
          have : (1 - x) ^ 2 ≤ 1 - x := by nlinarith
          nlinarith
      _ = pr (1 / 2) (fun x => EvB (τ := τ) D pt v false x ∨ EvB (τ := τ) D pt v true x) := by
          rw [pr_or_disj hdisj, pr_EvB hV hv, pr_EvB hV hv]
      _ ≤ pr (1 / 2) (badEv τ Q D pt v) :=
          pr_mono hp hp1 fun x h => h.elim (EvB_bad hrD) (EvB_bad hrD)
  · have hrD : pt none ∉ D := (hV.2.2 none).2 (by simp [outS, hr])
    have hne : ∀ {h b h' b' : Bool} x, (h, b) ≠ (h', b') →
        ¬ (EvA (τ := τ) D pt v h b x ∧ EvA (τ := τ) D pt v h' b' x) := by
      intro h b h' b' x hne ⟨h1, h2⟩
      exact hne (Prod.ext (h1.2.1.symm.trans h2.2.1) (h1.2.2.1.symm.trans h2.2.2.1))
    have hd1 : ∀ x, ¬ (EvA (τ := τ) D pt v false true x ∧ EvA (τ := τ) D pt v true true x) :=
      fun x => hne x (by decide)
    have hd2 : ∀ x, ¬ (EvA (τ := τ) D pt v true false x ∧
        (EvA (τ := τ) D pt v false true x ∨ EvA (τ := τ) D pt v true true x)) :=
      fun x ⟨h1, h2⟩ => h2.elim (fun h => hne x (by decide) ⟨h1, h⟩)
        (fun h => hne x (by decide) ⟨h1, h⟩)
    calc aS τ Q D.card = 1 / 2 * (pH true D.card * (pH false D.card *
            (beta τ Q true false : ℝ))) +
          (1 / 2 * (pH false D.card * (pH true D.card * (beta τ Q false true : ℝ))) +
          1 / 2 * (pH true D.card * (pH true D.card * (beta τ Q true true : ℝ)))) := by
          simp only [aS, lam, hr, ↓reduceIte, pH, Bool.false_eq_true, ← hx]
          push_cast
          ring
      _ = pr (1 / 2) (fun x => EvA (τ := τ) D pt v true false x ∨
            (EvA (τ := τ) D pt v false true x ∨ EvA (τ := τ) D pt v true true x)) := by
          rw [pr_or_disj hd2, pr_or_disj hd1, pr_EvA hV hv hrD, pr_EvA hV hv hrD,
            pr_EvA hV hv hrD]
      _ ≤ pr (1 / 2) (badEv τ Q D pt v) :=
          pr_mono hp hp1 fun x h => h.elim EvA_bad fun h => h.elim EvA_bad EvA_bad

lemma aS_nonneg (s : ℕ) : 0 ≤ aS τ Q s := by
  have hx1 : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hx0 : (0 : ℝ) ≤ (1 / 2) ^ s := by positivity
  have h1 := (Rat.cast_nonneg (K := ℝ)).2 (lam_nonneg (τ := τ) (Q := Q))
  have h2 := (Rat.cast_nonneg (K := ℝ)).2 (beta_nonneg (τ := τ) (Q := Q) true true)
  unfold aS
  have : 0 ≤ (1 / 2 : ℝ) ^ s * (1 - (1 / 2) ^ s) := mul_nonneg hx0 (by linarith)
  positivity

lemma aS_le_one (s : ℕ) : aS τ Q s ≤ 1 := by
  have hx1 : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hx0 : (0 : ℝ) ≤ (1 / 2) ^ s := by positivity
  have h1 := (Rat.cast_nonneg (K := ℝ)).2 (lam_nonneg (τ := τ) (Q := Q))
  have h2 := (Rat.cast_nonneg (K := ℝ)).2 (beta_nonneg (τ := τ) (Q := Q) true true)
  have h1' : (lam τ Q : ℝ) ≤ 1 := by exact_mod_cast lam_le_one
  have h2' : (beta τ Q true true : ℝ) ≤ 1 := by exact_mod_cast beta_le_one true true
  unfold aS
  set x := (1 / 2 : ℝ) ^ s
  have e1 : x * (1 - x) ≤ 1 := by nlinarith
  have e2 : (1 - x) ^ 2 ≤ 1 := by nlinarith
  have e3 : 0 ≤ x * (1 - x) := by nlinarith
  nlinarith

lemma dep_badEv (v : Fin n) :
    Modal.Random.DependsOn (fun x => ¬ badEv τ Q D pt v x) ↑(Kv D pt v) := by
  intro x y hxy
  have hK1 : ∀ u ∈ Sp D pt, x (u, v) = y (u, v) := fun u hu => hxy _ (by simp [Kv, hu])
  have hK2 : ∀ u ∈ Sp D pt, x (v, u) = y (v, u) := fun u hu => hxy _ (by simp [Kv, hu])
  have e1 : x (pt none, v) = y (pt none, v) := hK1 _ (mem_Sp_pt none)
  have e2 : (∃ u ∈ D, x (u, v) = true) ↔ ∃ u ∈ D, y (u, v) = true :=
    exists_congr fun u => and_congr_right fun hu => by rw [hK1 u (mem_Sp_D hu)]
  have e3 : (∃ u ∈ D, x (v, u) = true) ↔ ∃ u ∈ D, y (v, u) = true :=
    exists_congr fun u => and_congr_right fun hu => by rw [hK2 u (mem_Sp_D hu)]
  have e4 : Yof τ Q pt v x = Yof τ Q pt v y := by
    ext u
    simp only [Yof, mem_filter, mem_univ, true_and]
    refine exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [hK2 _ (mem_Sp_pt j)]
  show (¬ badEv τ Q D pt v x) ↔ ¬ badEv τ Q D pt v y
  unfold badEv
  rw [e1, Bool.decide_congr e2, Bool.decide_congr e3, e4]

lemma pr_nonneg' (A : (Fin n × Fin n → Bool) → Prop) : 0 ≤ pr (1 / 2) A := by
  have := pr_mono (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (A := fun _ => False) (B := A)
    (fun _ h => h.elim)
  rwa [pr_false] at this

/-- **The probability of `F(D, pt)`**: at most `2^{-s²-κs} (1 - a(s))^{n-s-k}`. -/
theorem pr_Fev_le (hV : Valid τ Q D pt) :
    pr (1 / 2) (Fev τ Q D pt) ≤
      (1 / 2 : ℝ) ^ (D.card ^ 2 + nu τ Q * D.card) *
        (1 - aS τ Q D.card) ^ (n - D.card - kk τ Q) := by
  have hdep : ∀ v ∈ Rest Q D pt,
      Modal.Random.DependsOn (fun x => ¬ badEv τ Q D pt v x) ↑(Kv D pt v) :=
    fun v _ => dep_badEv v
  unfold Fev
  rw [pr_and (Modal.S217.dep_allEq _ _) (DependsOn.forall_finset _ _ _ hdep)
    (Set.disjoint_iUnion₂_right.2 fun v hv => disjoint_Kv_of_sub preSet_sub (notMem_Sp hv))]
  rw [pr_allFalse, card_preSet hV, pr_forall_finset _ _ _ hdep
    (fun v hv v' hv' h => disjoint_Kv (notMem_Sp hv) (notMem_Sp hv') h)]
  have ha0 := aS_nonneg (τ := τ) (Q := Q) D.card
  have ha1 := aS_le_one (τ := τ) (Q := Q) D.card
  have hle : ∀ v ∈ Rest Q D pt, pr (1 / 2) (fun x => ¬ badEv τ Q D pt v x) ≤ 1 - aS τ Q D.card :=
    fun v hv => by
      have := pr_add_not (p := (1 / 2 : ℝ)) (badEv τ Q D pt v)
      have := pr_badEv_ge hV hv
      linarith
  norm_num only
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∏ v ∈ Rest Q D pt, pr (1 / 2) (fun x => ¬ badEv τ Q D pt v x)
      ≤ ∏ v ∈ Rest Q D pt, (1 - aS τ Q D.card) :=
        Finset.prod_le_prod₀ (fun v _ => pr_nonneg' _) hle
    _ = (1 - aS τ Q D.card) ^ (Rest Q D pt).card := prod_const _
    _ ≤ (1 - aS τ Q D.card) ^ (n - D.card - kk τ Q) :=
        pow_le_pow_of_le_one (by linarith) (by linarith) (card_Rest_ge hV)

end Modal.S220
