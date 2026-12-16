import Maths.Random.S212Fail3

/-!
# S212: conditioning on the arrows with an end in `S ∪ {x₀, r}`; (h3)

`cond_restrict`: if `H` and `G` depend only on a set `K` of arrows, then
`P(H ∧ G ∧ Bad) ≤ P(H) · sup_{a : G a} P(Bad(a on K, x off K))` (the book's "given the sets,
the other arrows are fair coins"; a wrapper of `s055_pr_condition_mul`).

`K₀` (`Kz`): the arrows from `x₀` and the arrows into `S ∪ {x₀, r}`. `D_σ` and the sets `Q_{ab}`
depend only on `K₀`; the arrows from `S` to the outside do not. **(h3)** (`pr_D_h3bad`): every
point of `S` has an arrow into each `Q_{ab}`, outside probability `4k 2^{-L}` given the sizes.
-/

namespace Modal.S212

open Finset Modal.Random

variable {n : ℕ} {S : Finset (Fin n)} {x0 r : Fin n}

/-! ## Conditioning on a set of coordinates -/

section restrict

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- `a` on `K`, `x` off `K`. -/
noncomputable def merge (K : Set ι) (a x : ι → Bool) : ι → Bool :=
  fun i => if i ∈ K then a i else x i

open Classical in
/-- **Conditioning on `K`.** -/
theorem cond_restrict (K : Set ι) (H G Bad : (ι → Bool) → Prop) (hH : Random.DependsOn H K)
    (hG : Random.DependsOn G K) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ a, G a → pr (1 / 2) (fun x => Bad (merge K a x)) ≤ ε) :
    pr (1 / 2) (fun x => H x ∧ G x ∧ Bad x) ≤ pr (1 / 2) H * ε := by
  set g : (ι → Bool) → (ι → Bool) := fun x => merge K x (fun _ => false)
  have hgK : ∀ x, ∀ i ∈ K, g x i = x i := fun x i hi => by simp [g, merge, hi]
  have hmx : ∀ x, merge K (g x) x = x := fun x => by
    funext i; by_cases hi : i ∈ K <;> simp [merge, g, hi]
  have h := s055_pr_condition_mul (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) H hH g
    (fun x y hxy => by funext i; by_cases hi : i ∈ K <;> simp [g, merge, hi, hxy i])
    G (fun a x => Bad (merge K a x))
    (fun a _ x y hxy => by
      have : merge K a x = merge K a y := by
        funext i; by_cases hi : i ∈ K
        · simp [merge, hi]
        · simp [merge, hi, hxy i hi]
      show Bad (merge K a x) ↔ Bad (merge K a y)
      rw [this]) hε0 hε
  refine le_trans (le_of_eq (pr_congr fun x => ?_)) h
  rw [hmx x, hG (g x) x (fun i hi => hgK x i hi)]

omit [Fintype ι] [DecidableEq ι] in
lemma merge_on {K : Set ι} {a x : ι → Bool} {i : ι} (hi : i ∈ K) : merge K a x i = a i := by
  classical
  simp [merge, hi]

omit [Fintype ι] [DecidableEq ι] in
lemma merge_off {K : Set ι} {a x : ι → Bool} {i : ι} (hi : i ∉ K) : merge K a x i = x i := by
  classical
  simp [merge, hi]

end restrict

/-! ## `K₀` and (h3) -/

/-- `K₀`: the arrows from `x₀` and the arrows into `S ∪ {x₀, r}`. -/
def Kz (S : Finset (Fin n)) (x0 r : Fin n) : Set (Fin n × Fin n) :=
  {i | i.1 = x0 ∨ i.2 ∈ S ∨ i.2 = x0 ∨ i.2 = r}

lemma dep_Dev_Kz : Random.DependsOn (Dev S x0 r) (Kz S x0 r) := by
  intro x y h
  have e : ∀ a b, (a = x0 ∨ b ∈ S ∨ b = x0 ∨ b = r) → x (a, b) = y (a, b) :=
    fun a b hab => h (a, b) hab
  unfold Dev
  refine and_congr (forall₂_congr fun s hs => forall₂_congr fun s' hs' => by
      rw [e s s' (Or.inr (Or.inl hs'))])
    (and_congr (forall₂_congr fun s hs => by
      rw [e r s (Or.inr (Or.inl hs)), e s r (Or.inr (Or.inr (Or.inr rfl)))])
    (and_congr (by rw [e x0 r (Or.inl rfl)]) (forall_congr' fun v => imp_congr_right fun _ =>
      imp_congr_right fun _ => imp_congr (by rw [e x0 v (Or.inl rfl)])
        (exists_congr fun s => and_congr_right fun hs => by rw [e v s (Or.inr (Or.inl hs))]))))

lemma Qm_congr_Kz {x y : St n} (h : ∀ i ∈ Kz S x0 r, x i = y i) (a b : Bool) (v : Fin n) :
    Qm S x0 r a b v x ↔ Qm S x0 r a b v y := by
  unfold Qm P3
  rw [h (x0, v) (Or.inl rfl), h (v, x0) (Or.inr (Or.inr (Or.inl rfl))),
    h (v, r) (Or.inr (Or.inr (Or.inr rfl)))]
  exact and_congr_right fun _ => forall₂_congr fun s hs => by rw [h (v, s) (Or.inr (Or.inl hs))]

open Classical in
/-- The sizes of the sets `Q_{ab}` are at least `L`. -/
def QSz (S : Finset (Fin n)) (x0 r : Fin n) (L : ℕ) (x : St n) : Prop :=
  ∀ a b, L ≤ ((OutF S x0 r).filter fun v => Qm S x0 r a b v x).card

lemma dep_QSz (L : ℕ) : Random.DependsOn (QSz S x0 r L) (Kz S x0 r) := by
  classical
  intro x y h
  unfold QSz
  refine forall_congr' fun a => forall_congr' fun b => ?_
  rw [Finset.filter_congr fun v _ => Qm_congr_Kz h a b v]

/-- (h3). -/
def H3cond (S : Finset (Fin n)) (x0 r : Fin n) (x : St n) : Prop :=
  ∀ s ∈ S, ∀ a b, ¬ miss S x0 r x s (false, a, b)

variable (hS0 : x0 ∉ S) (hSr : r ∉ S) (hxr : x0 ≠ r)

include hS0 hSr hxr in
/-- **(h3)**: `P(D ∧ |Q_{ab}| ≥ L ∧ ¬(h3)) ≤ P(D) · 4k 2^{-L}`. -/
theorem pr_D_h3bad (L : ℕ) :
    pr (1 / 2) (fun x => Dev S x0 r x ∧ QSz S x0 r L x ∧ ¬ H3cond S x0 r x) ≤
      pr (1 / 2) (Dev S x0 r) * (4 * S.card * (1 / 2) ^ L) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  refine cond_restrict (Kz S x0 r) _ _ _ dep_Dev_Kz (dep_QSz L) (by positivity) fun a ha => ?_
  let y := fun x => merge (Kz S x0 r) a x
  -- the event, for a fixed `a`
  have hsub : ∀ x, ¬ H3cond S x0 r (y x) → ∃ i ∈ S ×ˢ (univ : Finset (Bool × Bool)),
      ∀ v ∈ (OutF S x0 r).filter (fun v => Qm S x0 r i.2.1 i.2.2 v a), x (i.1, v) = false := by
    intro x hx
    unfold H3cond at hx; push Not at hx
    obtain ⟨s, hs, a', b', hm⟩ := hx
    refine ⟨(s, a', b'), mem_product.2 ⟨hs, mem_univ _⟩, fun v hv => ?_⟩
    obtain ⟨hvO, hq⟩ := mem_filter.1 hv
    have hKz : ∀ i ∈ Kz S x0 r, y x i = a i := fun i hi => merge_on hi
    have hq' : smallIdx S x0 r (y x) v = some (false, a', b') :=
      (smallIdx_q hvO a' b').2 ((Qm_congr_Kz hKz a' b' v).2 hq)
    have := hm v hq'
    obtain ⟨hvS, hv0, hvr⟩ := mem_OutF.1 hvO
    show x (s, v) = false
    have e : y x (s, v) = x (s, v) := merge_off (by
      simp only [Kz, Set.mem_setOf_eq, not_or]
      exact ⟨fun h => hS0 (h ▸ hs), hvS, hv0, hvr⟩)
    rw [← e]; exact this
  calc pr (1 / 2) (fun x => ¬ H3cond S x0 r (y x))
      ≤ pr (1 / 2) (fun x => ∃ i ∈ S ×ˢ (univ : Finset (Bool × Bool)),
          ∀ v ∈ (OutF S x0 r).filter (fun v => Qm S x0 r i.2.1 i.2.2 v a), x (i.1, v) = false) :=
        pr_mono hp hp1 hsub
    _ ≤ ∑ i ∈ S ×ˢ (univ : Finset (Bool × Bool)), pr (1 / 2) (fun x =>
          ∀ v ∈ (OutF S x0 r).filter (fun v => Qm S x0 r i.2.1 i.2.2 v a), x (i.1, v) = false) :=
        pr_exists_le hp hp1 _ _
    _ ≤ ∑ _i ∈ S ×ˢ (univ : Finset (Bool × Bool)), (1 / 2 : ℝ) ^ L := by
        refine Finset.sum_le_sum fun i _ => ?_
        have := pr_allF_out ((OutF S x0 r).filter
          (fun v => Qm S x0 r i.2.1 i.2.2 v a)) i.1
        rw [this]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (ha i.2.1 i.2.2)
    _ = _ := by
        rw [Finset.sum_const, card_product, card_univ]
        simp; ring

end Modal.S212
