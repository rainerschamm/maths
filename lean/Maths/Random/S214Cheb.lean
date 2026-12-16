import Maths.Random.S214Part
import Maths.Random.S213Bad

/-!
# S214: the sizes of the blocks, given `E_τ` (Chebyshev)

For an event `A v` on the arrows between `v` and `S` that implies the condition `B` at `v` and
has the same probability `p` for every `v ∉ S` (`pr_Ev_all`):

  `P(E_τ ∧ A v for all v ∈ X) = 2^{-|S|²} p^{|X|} β^{N - |X|}`,

so, given `E_τ`, the events `A v` are independent with probability `p/β` and the count
`#{v ∉ S : A v}` satisfies Chebyshev (`cheb_E`). Applied to the four small blocks
(`p = 2^{-s-2}` for `Q_a`, `2^{-s-2}(1 - 2^{-s})` for `U_a`) and to the sets
`R_a = {v ∉ S : r → v, v → r iff a}` (`p = (1 - 2^{-s})/4`).
-/

namespace Modal.S214

open Modal.Random Modal.S213 Finset
open Modal.S207 (St Rx Kfull beta beta_pos s207_cheb)

variable {n : ℕ} {D : Finset (Fin n)} {r : Fin n}

/-- **The product formula with a block event at the points of `X`.** -/
theorem pr_Ev_all (A : Fin n → St n → Prop)
    (hA : ∀ v ∈ (Sg D r)ᶜ, Modal.Random.DependsOn (A v) ↑(Kfull (Sg D r) v))
    (hAc : ∀ v x, A v x → cnd D r v x) (p : ℝ) (hp : ∀ v ∈ (Sg D r)ᶜ, pr (1 / 2) (A v) = p)
    (X : Finset (Fin n)) (hX : X ⊆ (Sg D r)ᶜ) :
    pr (1 / 2) (fun x => Ev D r x ∧ ∀ v ∈ X, A v x) =
      (1 / 2) ^ ((Sg D r).card ^ 2) * p ^ X.card * beta D.card ^ ((Sg D r)ᶜ.card - X.card) := by
  classical
  set S := Sg D r
  have hcong : ∀ x, (Ev D r x ∧ ∀ v ∈ X, A v x) ↔
      ((∀ i ∈ S ×ˢ S, x i = pat r i) ∧ ∀ v ∈ Sᶜ,
        (fun v x => if v ∈ X then A v x else cnd D r v x) v x) := by
    intro x
    simp only [Ev, pre]
    constructor
    · rintro ⟨⟨hA', hB⟩, hU⟩
      refine ⟨hA', fun v hv => ?_⟩
      split_ifs with h
      · exact hU v h
      · exact hB v hv
    · rintro ⟨hA', h⟩
      refine ⟨⟨hA', fun v hv => ?_⟩, fun v hv => ?_⟩
      · have := h v hv
        split_ifs at this with h'
        · exact hAc v x this
        · exact this
      · have := h v (hX hv)
        simp only [hv, ↓reduceIte] at this
        exact this
  rw [pr_congr hcong, pr_prod S (pat r) _ (fun v hv => by
    by_cases h : v ∈ X
    · simp only [h, ↓reduceIte]; exact hA v hv
    · simp only [h, ↓reduceIte]; exact dep_cnd v)]
  rw [mul_assoc]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not Sᶜ (fun v => v ∈ X)]
  have h1 : Sᶜ.filter (fun v => v ∈ X) = X := by
    ext v; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hX h, h⟩⟩
  have h2 : (Sᶜ.filter (fun v => v ∉ X)).card = Sᶜ.card - X.card := by
    rw [Finset.filter_not, Finset.card_sdiff, h1, Finset.inter_eq_left.2 hX]
  have e1 : ∏ v ∈ Sᶜ.filter (fun v => v ∈ X),
      pr (1 / 2) (fun x => if v ∈ X then A v x else cnd D r v x) = p ^ X.card := by
    rw [Finset.prod_congr rfl (g := fun _ => p), Finset.prod_const, h1]
    intro v hv
    have hvX : v ∈ X := (mem_filter.1 hv).2
    simp only [hvX, ↓reduceIte]
    exact hp v (hX hvX)
  have e2 : ∏ v ∈ Sᶜ.filter (fun v => v ∉ X),
      pr (1 / 2) (fun x => if v ∈ X then A v x else cnd D r v x) =
        beta D.card ^ (Sᶜ.card - X.card) := by
    rw [Finset.prod_congr rfl (g := fun _ => beta D.card), Finset.prod_const, h2]
    intro v hv
    have hvX : v ∉ X := (mem_filter.1 hv).2
    simp only [hvX, ↓reduceIte]
    exact pr_cnd (mem_compl.1 (mem_filter.1 hv).1)
  rw [e1, e2]

open Classical in
/-- **Chebyshev given `E_τ`** for the count of the points with `A`. -/
theorem cheb_E (hr : r ∉ D) (A : Fin n → St n → Prop)
    (hA : ∀ v ∈ (Sg D r)ᶜ, Modal.Random.DependsOn (A v) ↑(Kfull (Sg D r) v))
    (hAc : ∀ v x, A v x → cnd D r v x) (p : ℝ) (hp0 : 0 ≤ p)
    (hp : ∀ v ∈ (Sg D r)ᶜ, pr (1 / 2) (A v) = p) {dev : ℝ} (hdev : 0 < dev) :
    pr (1 / 2) (fun x => Ev D r x ∧ dev ≤ |(((Sg D r)ᶜ.filter fun v => A v x).card : ℝ) -
      (Sg D r)ᶜ.card * (p / beta D.card)|) ≤
      pr (1 / 2) (Ev D r) * ((Sg D r)ᶜ.card * (p / beta D.card) / dev ^ 2) := by
  have hb := beta_pos D.card
  have hPE := pr_Ev (D := D) (r := r)
  refine s207_cheb ((Sg D r)ᶜ) (Ev D r) A (div_nonneg hp0 hb.le) (fun v hv => ?_)
    (fun v hv v' hv' hne => ?_) hdev
  · have h := pr_Ev_all A hA hAc p hp {v} (by simpa using hv)
    rw [pr_congr (B := fun x => Ev D r x ∧ ∀ u ∈ ({v} : Finset _), A u x)
      (fun x => by simp), h, hPE]
    have hN : 1 ≤ (Sg D r)ᶜ.card := Finset.card_pos.2 ⟨v, hv⟩
    obtain ⟨N', hN'⟩ : ∃ N', (Sg D r)ᶜ.card = N' + 1 := ⟨(Sg D r)ᶜ.card - 1, by omega⟩
    rw [card_singleton, hN', Nat.add_sub_cancel, pow_succ]
    field_simp
    ring
  · have hsub : ({v, v'} : Finset (Fin n)) ⊆ (Sg D r)ᶜ := by
      intro u hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    have h2 := pr_Ev_all A hA hAc p hp {v, v'} hsub
    rw [pr_congr (B := fun x => Ev D r x ∧ ∀ u ∈ ({v, v'} : Finset _), A u x)
      (fun x => by simp), h2, hPE]
    have hN : 2 ≤ (Sg D r)ᶜ.card := by
      have := Finset.card_le_card hsub; rwa [card_pair hne] at this
    obtain ⟨N', hN'⟩ : ∃ N', (Sg D r)ᶜ.card = N' + 2 := ⟨(Sg D r)ᶜ.card - 2, by omega⟩
    rw [card_pair hne, hN', Nat.add_sub_cancel, pow_add]
    field_simp

/-! ## The block events and their probabilities -/

section events

variable (D r)

/-- Membership in block `k`, as an event at `v`. -/
def Ablk (k : Bool × Bool) (v : Fin n) (x : St n) : Prop :=
  x (r, v) = false ∧ x (v, r) = k.2 ∧ (if k.1 then ¬ ev D x v ∧ bv D x v else ¬ bv D x v)

/-- The event of `R_a` at `v`. -/
def AR (a : Bool) (v : Fin n) (x : St n) : Prop :=
  cnd D r v x ∧ x (r, v) = true ∧ x (v, r) = a

open Classical in
/-- `R_a`. -/
noncomputable def Rset (x : St n) (a : Bool) : Finset (Fin n) :=
  (Sg D r)ᶜ.filter fun v => AR D r a v x

end events

open Classical in
lemma blk_eq (x : St n) (k : Bool × Bool) :
    blk D r x k = (Sg D r)ᶜ.filter fun v => Ablk D r k v x := by
  classical
  ext v; rw [mem_blk, mem_filter, mem_compl]; rfl

/-- The four groups of arrows at `v`. -/
lemma kfull_mem {v : Fin n} {i : Fin n × Fin n} (h : i = (r, v) ∨ i = (v, r) ∨
    (i.1 = v ∧ i.2 ∈ D) ∨ (i.1 ∈ D ∧ i.2 = v)) : i ∈ (↑(Kfull (Sg D r) v) : Set _) := by
  simp only [Kfull, coe_union, Set.mem_union, mem_coe, mem_product, mem_singleton]
  rcases h with rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨r_mem_Sg, rfl⟩
  · exact Or.inl ⟨rfl, r_mem_Sg⟩
  · exact Or.inl ⟨h1, D_sub_Sg h2⟩
  · exact Or.inr ⟨D_sub_Sg h1, h2⟩

lemma dep_Ablk (k : Bool × Bool) (v : Fin n) :
    Modal.Random.DependsOn (Ablk D r k v) ↑(Kfull (Sg D r) v) := by
  intro x y h
  have h1 : x (r, v) = y (r, v) := h _ (kfull_mem (Or.inl rfl))
  have h2 : x (v, r) = y (v, r) := h _ (kfull_mem (Or.inr (Or.inl rfl)))
  have h3 : ∀ d ∈ D, x (v, d) = y (v, d) := fun d hd => h _ (kfull_mem (Or.inr (Or.inr
    (Or.inl ⟨rfl, hd⟩))))
  have h4 : ∀ d ∈ D, x (d, v) = y (d, v) := fun d hd => h _ (kfull_mem (Or.inr (Or.inr
    (Or.inr ⟨hd, rfl⟩))))
  have hb : bv D x v ↔ bv D y v := by
    unfold bv; exact exists_congr fun d => and_congr_right fun hd => by rw [h3 d hd]
  have he : ev D x v ↔ ev D y v := by
    unfold ev; exact exists_congr fun d => and_congr_right fun hd => by rw [h4 d hd]
  simp only [Ablk, h1, h2]
  split_ifs <;> simp [hb, he]

lemma dep_AR (a : Bool) (v : Fin n) :
    Modal.Random.DependsOn (AR D r a v) ↑(Kfull (Sg D r) v) := by
  intro x y h
  have h1 : x (r, v) = y (r, v) := h _ (kfull_mem (Or.inl rfl))
  have h2 : x (v, r) = y (v, r) := h _ (kfull_mem (Or.inr (Or.inl rfl)))
  have hc := dep_cnd (D := D) (r := r) v x y h
  simp only [AR, h1, h2, hc]

lemma Ablk_cnd (k : Bool × Bool) (v : Fin n) (x : St n) (h : Ablk D r k v x) :
    cnd D r v x := fun h' => by rw [h.1] at h'; exact Bool.noConfusion h'.1

lemma AR_cnd (a : Bool) (v : Fin n) (x : St n) (h : AR D r a v x) : cnd D r v x := h.1

/-- Four disjoint groups of arrows at `v ∉ S`. -/
lemma disj_groups (hr : r ∉ D) {v : Fin n} (hv : v ∉ Sg D r) :
    Disjoint (↑({(r, v)} : Finset (Fin n × Fin n)) : Set (Fin n × Fin n))
      (↑({(v, r)} : Finset (Fin n × Fin n)) : Set (Fin n × Fin n)) ∧
    Disjoint (↑(({(r, v)} : Finset (Fin n × Fin n)) ∪ {(v, r)}) : Set (Fin n × Fin n))
      (↑(({v} : Finset (Fin n)) ×ˢ D ∪ D ×ˢ ({v} : Finset (Fin n))) : Set (Fin n × Fin n)) ∧
    Disjoint (↑(({v} : Finset (Fin n)) ×ˢ D) : Set (Fin n × Fin n))
      (↑(D ×ˢ ({v} : Finset (Fin n))) : Set (Fin n × Fin n)) := by
  have hvr : v ≠ r := fun e => hv (e ▸ r_mem_Sg)
  have hvD : v ∉ D := fun e => hv (D_sub_Sg e)
  refine ⟨?_, ?_, ?_⟩ <;> rw [Finset.disjoint_coe, Finset.disjoint_left] <;>
    rintro ⟨a, b⟩ h1 h2 <;>
    simp only [mem_singleton, mem_union, mem_product, Prod.mk.injEq] at h1 h2 <;> aesop

open Modal.S217 in
lemma pr_Ablk (hr : r ∉ D) (k : Bool × Bool) {v : Fin n} (hv : v ∉ Sg D r) :
    pr (1 / 2) (Ablk D r k v) =
      if k.1 then (1 / 2) ^ (D.card + 2) * (1 - (1 / 2) ^ D.card) else (1 / 2) ^ (D.card + 2) := by
  obtain ⟨d1, d2, d3⟩ := disj_groups hr hv
  have hrv : pr (1 / 2) (fun x : St n => x (r, v) = false) = 1 / 2 := by
    rw [pr_congr (B := fun x : St n => ∀ i ∈ ({(r, v)} : Finset _), x i = false)
      (fun x => by simp), pr_allFalse]; norm_num
  have hvr : pr (1 / 2) (fun x : St n => x (v, r) = k.2) = 1 / 2 := by
    rw [pr_congr (B := fun x : St n => ∀ i ∈ ({(v, r)} : Finset _), x i = k.2)
      (fun x => by simp), pr_allEq]; cases k.2 <;> simp [af] <;> norm_num
  have dep1 : Modal.Random.DependsOn (fun x : St n => x (r, v) = false)
      ↑({(r, v)} : Finset (Fin n × Fin n)) := fun x y h => by
    show x (r, v) = _ ↔ y (r, v) = _; rw [h (r, v) (by simp)]
  have dep2 : Modal.Random.DependsOn (fun x : St n => x (v, r) = k.2)
      ↑({(v, r)} : Finset (Fin n × Fin n)) := fun x y h => by
    show x (v, r) = _ ↔ y (v, r) = _; rw [h (v, r) (by simp)]
  have dep12 := (dep1.and dep2).mono (K' := ↑({(r, v)} ∪ {(v, r)} : Finset (Fin n × Fin n)))
    (by
    intro i hi; simp only [Set.mem_union, mem_coe, mem_singleton, coe_union] at hi ⊢; tauto)
  have hb : ∀ x, bv D x v ↔ ∃ i ∈ ({v} : Finset (Fin n)) ×ˢ D, x i = true := fun x => by
    simp [bv]
  have he : ∀ x, ¬ ev D x v ↔ ∀ i ∈ D ×ˢ ({v} : Finset (Fin n)), x i = false := fun x => by
    simp [ev]
  have hnb : ∀ x, ¬ bv D x v ↔ ∀ i ∈ ({v} : Finset (Fin n)) ×ˢ D, x i = false := fun x => by
    simp [bv]
  unfold Ablk
  obtain ⟨k1, k2⟩ := k
  cases k1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [pr_congr (B := fun x => (x (r, v) = false ∧ x (v, r) = k2) ∧
      ∀ i ∈ ({v} : Finset (Fin n)) ×ˢ D, x i = false) (fun x => by rw [hnb]; tauto)]
    rw [pr_and dep12 (dep_allEq _ _) (d2.mono_right (by simp)), pr_and dep1 dep2 d1, hrv,
      pr_allFalse]
    simp only at hvr
    rw [hvr, card_product, card_singleton, one_mul]; norm_num; ring
  · simp only [↓reduceIte]
    rw [pr_congr (B := fun x => (x (r, v) = false ∧ x (v, r) = k2) ∧
      ((∀ i ∈ D ×ˢ ({v} : Finset (Fin n)), x i = false) ∧
        ∃ i ∈ ({v} : Finset (Fin n)) ×ˢ D, x i = true)) (fun x => by rw [he, hb]; tauto)]
    rw [pr_and dep12 ((dep_allEq _ _).and (dep_someTrue _)) (d2.mono_right (by
      simp [Set.union_comm])), pr_and dep1 dep2 d1, hrv,
      pr_and (dep_allEq _ _) (dep_someTrue _) d3.symm, pr_allFalse, pr_someTrue]
    simp only at hvr
    rw [hvr, card_product, card_product, card_singleton, one_mul, mul_one]; norm_num; ring

open Modal.S217 in
lemma pr_AR (hr : r ∉ D) (a : Bool) {v : Fin n} (hv : v ∉ Sg D r) :
    pr (1 / 2) (AR D r a v) = (1 / 4) * (1 - (1 / 2) ^ D.card) := by
  obtain ⟨d1, d2, d3⟩ := disj_groups hr hv
  have dep1 : Modal.Random.DependsOn (fun x : St n => x (r, v) = true)
      ↑({(r, v)} : Finset (Fin n × Fin n)) := fun x y h => by
    show x (r, v) = _ ↔ y (r, v) = _; rw [h (r, v) (by simp)]
  have dep2 : Modal.Random.DependsOn (fun x : St n => x (v, r) = a)
      ↑({(v, r)} : Finset (Fin n × Fin n)) := fun x y h => by
    show x (v, r) = _ ↔ y (v, r) = _; rw [h (v, r) (by simp)]
  have dep12 := (dep1.and dep2).mono (K' := ↑({(r, v)} ∪ {(v, r)} : Finset (Fin n × Fin n)))
    (by
    intro i hi; simp only [Set.mem_union, mem_coe, mem_singleton, coe_union] at hi ⊢; tauto)
  have hrv : pr (1 / 2) (fun x : St n => x (r, v) = true) = 1 / 2 := by
    rw [pr_congr (B := fun x : St n => ∀ i ∈ ({(r, v)} : Finset _), x i = true)
      (fun x => by simp), pr_allTrue]; norm_num
  have hvr : pr (1 / 2) (fun x : St n => x (v, r) = a) = 1 / 2 := by
    rw [pr_congr (B := fun x : St n => ∀ i ∈ ({(v, r)} : Finset _), x i = a)
      (fun x => by simp), pr_allEq]; cases a <;> simp [af] <;> norm_num
  rw [pr_congr (B := fun x => (x (r, v) = true ∧ x (v, r) = a) ∧
    ∃ i ∈ ({v} : Finset (Fin n)) ×ˢ D, x i = true) (fun x => by
      simp only [AR, cnd]
      constructor
      · rintro ⟨hc, h1, h2⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        simp only [h1, true_and, not_forall] at hc
        obtain ⟨d, hd, hxd⟩ := hc
        exact ⟨(v, d), by simp [hd], by simpa using hxd⟩
      · rintro ⟨⟨h1, h2⟩, ⟨⟨a', b⟩, hi, hx⟩⟩
        simp only [mem_product, mem_singleton] at hi
        obtain ⟨rfl, hb⟩ := hi
        exact ⟨fun h => by rw [h.2 b hb] at hx; exact Bool.noConfusion hx, h1, h2⟩)]
  rw [pr_and dep12 (dep_someTrue _) (d2.mono_right (by simp)), pr_and dep1 dep2 d1, hrv, hvr,
    pr_someTrue, card_product, card_singleton, one_mul]
  norm_num

end Modal.S214
