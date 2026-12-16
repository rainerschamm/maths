import Maths.Random.S214Frame
import Maths.Random.S213Event
import Maths.Statements.S038

/-!
# S214: the blocks of a pair, the event `H_τ`, and Lemma 2

For a pair `τ = (D, r)` (`S = D ∪ {r}`) and a point `v ∉ S`: `c(v)` is `r → v`, `a(v)` is
`v → r`, `b(v)` "`v` has an arrow into `D`", `e(v)` "`v` receives an arrow from `D`". The four
small blocks (`blk x k`, `k = (kind, a)`):

* `Q_a` (`k = (false, a)`): `c = 0`, `b = 0`, `a(v) = a`;
* `U_a` (`k = (true, a)`): `c = 0`, `e = 0`, `b = 1`, `a(v) = a`.

`Sm` is their union; `miss v k`: `v` has no arrow into block `k`; the big blocks
`Zs a mo` are the points outside `S ∪ Sm` with `a(v) = a` that miss exactly the block `mo`
(`mo = none`: none). The book's `H_τ` (`Hev`):

* (h1) a point outside `S ∪ Sm` misses at most one block; a point of `Sm` misses none;
* (h2) every point has an arrow into each of the ten big blocks;
* (h3) every point of `D` has an arrow into `Q₁` and into `Q₀`.

**Lemma 2** (`lemma2`): on `E_τ ∩ H_τ` the clusters `{r}`, `D`, `Q_a`, `U_a`, `Z_a^m` are an
`ℱ₂`-partition, so the frame maps onto `ℱ₂` (Lemma 38, `s038_pmorphism_iff`).
-/

namespace Modal.S214

open Modal.Random Modal.S213 Finset
open Modal.S207 (St Rx)

variable {n : ℕ}

section defs

variable (D : Finset (Fin n)) (r : Fin n)

/-- `b(v)`: an arrow into `D`. -/
def bv (x : St n) (v : Fin n) : Prop := ∃ d ∈ D, x (v, d) = true

/-- `e(v)`: an arrow from `D`. -/
def ev (x : St n) (v : Fin n) : Prop := ∃ d ∈ D, x (d, v) = true

open Classical in
/-- The small blocks. -/
noncomputable def blk (x : St n) (k : Bool × Bool) : Finset (Fin n) :=
  (Sg D r)ᶜ.filter fun v => x (r, v) = false ∧ x (v, r) = k.2 ∧
    (if k.1 then ¬ ev D x v ∧ bv D x v else ¬ bv D x v)

/-- `v` is in a small block. -/
def inSm (x : St n) (v : Fin n) : Prop := ∃ k, v ∈ blk D r x k

/-- `v` has no arrow into block `k`. -/
def miss (x : St n) (v : Fin n) (k : Bool × Bool) : Prop := ∀ w ∈ blk D r x k, x (v, w) = false

open Classical in
/-- The big blocks. -/
noncomputable def Zs (x : St n) (a : Bool) (mo : Option (Bool × Bool)) : Finset (Fin n) :=
  (Sg D r)ᶜ.filter fun v => ¬ inSm D r x v ∧ x (v, r) = a ∧ ∀ k, miss D r x v k ↔ mo = some k

/-- The book's `H_τ`. -/
def Hev (x : St n) : Prop :=
  (∀ v ∈ (Sg D r)ᶜ, ¬ inSm D r x v → ∀ k k', miss D r x v k → miss D r x v k' → k = k') ∧
  (∀ v, inSm D r x v → ∀ k, ¬ miss D r x v k) ∧
  (∀ y a mo, ∃ v ∈ Zs D r x a mo, x (y, v) = true) ∧
  (∀ d ∈ D, ∀ a, ∃ v ∈ blk D r x (false, a), x (d, v) = true)

/-- The clusters. -/
noncomputable def Pc (x : St n) : P2 → Set (Fin n)
  | .w => {r}
  | .j => ↑D
  | .q a => ↑(blk D r x (false, a))
  | .u a => ↑(blk D r x (true, a))
  | .z a mo => ↑(Zs D r x a mo)

end defs

variable {D : Finset (Fin n)} {r : Fin n} {x : St n}

lemma mem_blk {k : Bool × Bool} {v : Fin n} : v ∈ blk D r x k ↔
    v ∉ Sg D r ∧ x (r, v) = false ∧ x (v, r) = k.2 ∧
      (if k.1 then ¬ ev D x v ∧ bv D x v else ¬ bv D x v) := by
  classical
  unfold blk; rw [mem_filter, mem_compl]

lemma mem_Zs {a : Bool} {mo : Option (Bool × Bool)} {v : Fin n} : v ∈ Zs D r x a mo ↔
    v ∉ Sg D r ∧ ¬ inSm D r x v ∧ x (v, r) = a ∧ ∀ k, miss D r x v k ↔ mo = some k := by
  classical
  unfold Zs; rw [mem_filter, mem_compl]

lemma blk_disj {k k' : Bool × Bool} (h : k ≠ k') {v : Fin n} (h1 : v ∈ blk D r x k)
    (h2 : v ∈ blk D r x k') : False := by
  rw [mem_blk] at h1 h2
  obtain ⟨k1, k2⟩ := k
  obtain ⟨k1', k2'⟩ := k'
  have ha : k2 = k2' := h1.2.2.1.symm.trans h2.2.2.1
  subst ha
  have hk : k1 ≠ k1' := fun e => h (by rw [e])
  cases k1 <;> cases k1' <;> simp_all

@[simp] lemma Pc_w : Pc D r x .w = {r} := rfl
@[simp] lemma Pc_j : Pc D r x .j = ↑D := rfl
@[simp] lemma Pc_q (a : Bool) : Pc D r x (.q a) = ↑(blk D r x (false, a)) := rfl
@[simp] lemma Pc_u (a : Bool) : Pc D r x (.u a) = ↑(blk D r x (true, a)) := rfl
@[simp] lemma Pc_z (a : Bool) (mo : Option (Bool × Bool)) :
    Pc D r x (.z a mo) = ↑(Zs D r x a mo) := rfl

lemma Pc_rest {t : P2} (h1 : t ≠ .w) (h2 : t ≠ .j) {v : Fin n} (hv : v ∈ Pc D r x t) :
    v ∉ Sg D r := by
  cases t with
  | w => exact absurd rfl h1
  | j => exact absurd rfl h2
  | q a => exact (mem_blk.1 hv).1
  | u a => exact (mem_blk.1 hv).1
  | z a mo => exact (mem_Zs.1 hv).1

lemma Zs_disj {a b : Bool} {mo mo' : Option (Bool × Bool)} {v : Fin n}
    (hva : v ∈ Zs D r x a mo) (hvb : v ∈ Zs D r x b mo') : a = b ∧ mo = mo' := by
  obtain ⟨-, -, ha, hm⟩ := mem_Zs.1 hva
  obtain ⟨-, -, hb, hm'⟩ := mem_Zs.1 hvb
  refine ⟨ha.symm.trans hb, ?_⟩
  cases mo with
  | none =>
    cases mo' with
    | none => rfl
    | some k => exact absurd ((hm k).1 ((hm' k).2 rfl)) (by simp)
  | some k => exact ((hm' k).1 ((hm k).2 rfl)).symm

lemma Pc_disj (hr : r ∉ D) (a b : P2) (hab : a ≠ b) : Disjoint (Pc D r x a) (Pc D r x b) := by
  rw [Set.disjoint_left]
  intro v hva hvb
  have hrS : r ∈ Sg D r := r_mem_Sg
  -- `w` and `j` against the rest
  have key : ∀ t, t ≠ .w → t ≠ .j → v ∈ Pc D r x t → v ≠ r ∧ v ∉ D := fun t h1 h2 hv =>
    have h := Pc_rest h1 h2 hv
    ⟨fun e => h (e ▸ hrS), fun e => h (D_sub_Sg e)⟩
  cases a with
  | w =>
    simp only [Pc_w, Set.mem_singleton_iff] at hva; subst hva
    cases b with
    | w => exact hab rfl
    | j => exact hr hvb
    | _ => exact (key _ (by simp) (by simp) hvb).1 rfl
  | j =>
    simp only [Pc_j, mem_coe] at hva
    cases b with
    | w => simp only [Pc_w, Set.mem_singleton_iff] at hvb; subst hvb; exact hr hva
    | j => exact hab rfl
    | _ => exact (key _ (by simp) (by simp) hvb).2 hva
  | q a =>
    cases b with
    | w => exact (key _ (by simp) (by simp) hva).1 hvb
    | j => exact (key _ (by simp) (by simp) hva).2 hvb
    | q b => exact blk_disj (by simpa using hab) hva hvb
    | u b => exact blk_disj (by simp) hva hvb
    | z b mo => exact (mem_Zs.1 hvb).2.1 ⟨_, hva⟩
  | u a =>
    cases b with
    | w => exact (key _ (by simp) (by simp) hva).1 hvb
    | j => exact (key _ (by simp) (by simp) hva).2 hvb
    | q b => exact blk_disj (by simp) hva hvb
    | u b => exact blk_disj (by simpa using hab) hva hvb
    | z b mo => exact (mem_Zs.1 hvb).2.1 ⟨_, hva⟩
  | z a mo =>
    cases b with
    | w => exact (key _ (by simp) (by simp) hva).1 hvb
    | j => exact (key _ (by simp) (by simp) hva).2 hvb
    | q b => exact (mem_Zs.1 hva).2.1 ⟨_, hvb⟩
    | u b => exact (mem_Zs.1 hva).2.1 ⟨_, hvb⟩
    | z b mo' =>
      obtain ⟨h1, h2⟩ := Zs_disj hva hvb
      exact hab (by rw [h1, h2])

lemma Pc_cov (hH : Hev D r x) (v : Fin n) : ∃ t, v ∈ Pc D r x t := by
  classical
  obtain ⟨h1a, -, -, -⟩ := hH
  by_cases hvr : v = r
  · exact ⟨.w, by simp [hvr]⟩
  by_cases hvD : v ∈ D
  · exact ⟨.j, by simpa using hvD⟩
  have hvS : v ∉ Sg D r := fun h => (mem_Sg.1 h).elim hvr hvD
  by_cases hsm : inSm D r x v
  · obtain ⟨⟨k1, k2⟩, hk⟩ := hsm
    cases k1
    · exact ⟨.q k2, by simpa using hk⟩
    · exact ⟨.u k2, by simpa using hk⟩
  by_cases hm : ∃ k, miss D r x v k
  · obtain ⟨k, hk⟩ := hm
    refine ⟨.z (x (v, r)) (some k), ?_⟩
    simp only [Pc_z, mem_coe]
    refine mem_Zs.2 ⟨hvS, hsm, rfl, fun k' => ⟨fun h => ?_, fun h => ?_⟩⟩
    · rw [h1a v (mem_compl.2 hvS) hsm k k' hk h]
    · cases h; exact hk
  · push Not at hm
    refine ⟨.z (x (v, r)) none, ?_⟩
    simp only [Pc_z, mem_coe]
    exact mem_Zs.2 ⟨hvS, hsm, rfl, fun k => ⟨fun h => absurd h (hm k), fun h => by simp at h⟩⟩

lemma Pc_ne (hD : D.Nonempty) (hH : Hev D r x) (t : P2) : (Pc D r x t).Nonempty := by
  obtain ⟨-, -, h2, -⟩ := hH
  have hblk : ∀ k, (blk D r x k).Nonempty := by
    intro k
    obtain ⟨v, hv, -⟩ := h2 r true none
    have hnm : ¬ miss D r x v k := fun h => by
      have := ((mem_Zs.1 hv).2.2.2 k).1 h; simp at this
    simp only [miss, not_forall] at hnm
    obtain ⟨w, hw, -⟩ := hnm
    exact ⟨w, hw⟩
  cases t with
  | w => exact ⟨r, rfl⟩
  | j => obtain ⟨d, hd⟩ := hD; exact ⟨d, hd⟩
  | q a => obtain ⟨v, hv⟩ := hblk (false, a); exact ⟨v, hv⟩
  | u a => obtain ⟨v, hv⟩ := hblk (true, a); exact ⟨v, hv⟩
  | z a mo => obtain ⟨v, hv, -⟩ := h2 r a mo; exact ⟨v, hv⟩

/-- A point outside `S ∪ Sm` has an arrow into `D` (on `E_τ`). -/
lemma bv_of_notSm (hE : Ev D r x) {v : Fin n} (hv : v ∉ Sg D r) (hn : ¬ inSm D r x v) :
    bv D x v := by
  by_contra hb
  cases hc : x (r, v)
  · exact hn ⟨(false, x (v, r)), mem_blk.2 ⟨hv, hc, rfl, by simpa using hb⟩⟩
  · have := hE.2 v (mem_compl.2 hv)
    simp only [cnd, not_and, not_forall] at this
    obtain ⟨d, hd, hxd⟩ := this hc
    exact hb ⟨d, hd, by simpa using hxd⟩

/-- A point that misses no block has an arrow into each. -/
lemma sees_of_not_miss {v : Fin n} {k : Bool × Bool} (h : ¬ miss D r x v k) :
    ∃ w ∈ Pc D r x (sm k), Rx x v w := by
  simp only [miss, not_forall] at h
  obtain ⟨w, hw, hxw⟩ := h
  obtain ⟨k1, k2⟩ := k
  cases k1 <;> exact ⟨w, by simpa [sm] using hw, by simpa [Rx] using hxw⟩

lemma Pc_back (hr : r ∉ D) (hE : Ev D r x) (hH : Hev D r x) (c t : P2) (hct : R2 c t)
    (u : Fin n) (hu : u ∈ Pc D r x c) : ∃ v ∈ Pc D r x t, Rx x u v := by
  obtain ⟨-, h1b, h2, h3⟩ := hH
  have hrS : r ∈ Sg D r := r_mem_Sg
  have hz : ∀ (a : Bool) (mo : Option (Bool × Bool)), ∃ v ∈ Pc D r x (.z a mo), Rx x u v :=
    fun a mo => by obtain ⟨v, hv, hxv⟩ := h2 u a mo; exact ⟨v, hv, hxv⟩
  have hsm : ∀ (k : Bool × Bool), inSm D r x u → ∃ v ∈ Pc D r x (sm k), Rx x u v :=
    fun k h => sees_of_not_miss (h1b u h k)
  have hqk : ∀ b, Pc D r x (.q b) = Pc D r x (sm (false, b)) := fun b => rfl
  have huk : ∀ b, Pc D r x (.u b) = Pc D r x (sm (true, b)) := fun b => rfl
  cases c with
  | w =>
    simp only [Pc_w, Set.mem_singleton_iff] at hu; subst hu
    cases t <;> simp [R2, R2b] at hct
    · exact ⟨u, rfl, (pre_iff hE.1 hrS hrS).2 ⟨rfl, rfl⟩⟩
    · exact hz _ _
  | j =>
    simp only [Pc_j, mem_coe] at hu
    cases t <;> simp [R2, R2b] at hct
    · rename_i a
      obtain ⟨v, hv, hxv⟩ := h3 u hu a; exact ⟨v, hv, hxv⟩
    · exact hz _ _
  | q a =>
    simp only [Pc_q, mem_coe] at hu
    obtain ⟨-, -, hua, -⟩ := mem_blk.1 hu
    have hs : inSm D r x u := ⟨_, hu⟩
    cases t <;> simp [R2, R2b] at hct
    · exact ⟨r, rfl, by simp [Rx, hua, hct]⟩
    · rename_i b; rw [hqk]; exact hsm _ hs
    · rename_i b; rw [huk]; exact hsm _ hs
    · exact hz _ _
  | u a =>
    simp only [Pc_u, mem_coe] at hu
    obtain ⟨-, -, hua, hbe⟩ := mem_blk.1 hu
    simp only [↓reduceIte] at hbe
    have hs : inSm D r x u := ⟨_, hu⟩
    cases t <;> simp [R2, R2b] at hct
    · exact ⟨r, rfl, by simp [Rx, hua, hct]⟩
    · obtain ⟨d, hd, hxd⟩ := hbe.2; exact ⟨d, hd, hxd⟩
    · rename_i b; rw [hqk]; exact hsm _ hs
    · rename_i b; rw [huk]; exact hsm _ hs
    · exact hz _ _
  | z a mo =>
    simp only [Pc_z, mem_coe] at hu
    obtain ⟨huS, hs, hua, hm⟩ := mem_Zs.1 hu
    cases t <;> simp [R2, R2b] at hct
    · exact ⟨r, rfl, by simp [Rx, hua, hct]⟩
    · obtain ⟨d, hd, hxd⟩ := bv_of_notSm hE huS hs; exact ⟨d, hd, hxd⟩
    · rename_i b; rw [hqk]; exact sees_of_not_miss fun h => hct ((hm _).1 h)
    · rename_i b; rw [huk]; exact sees_of_not_miss fun h => hct ((hm _).1 h)
    · exact hz _ _

lemma Pc_forth (hr : r ∉ D) (hE : Ev D r x) (c t : P2) (hct : ¬ R2 c t)
    (u : Fin n) (hu : u ∈ Pc D r x c) (v : Fin n) (hv : v ∈ Pc D r x t) : ¬ Rx x u v := by
  intro huv
  simp only [Rx] at huv
  have hrS : r ∈ Sg D r := r_mem_Sg
  have hpre := hE.1
  cases c with
  | w =>
    simp only [Pc_w, Set.mem_singleton_iff] at hu; subst hu
    cases t <;> simp [R2, R2b] at hct
    · simp only [Pc_j, mem_coe] at hv
      have := (pre_iff hpre hrS (D_sub_Sg hv)).1 huv; exact hr (this.2 ▸ hv)
    · simp only [Pc_q, mem_coe] at hv
      rw [(mem_blk.1 hv).2.1] at huv; exact Bool.noConfusion huv
    · simp only [Pc_u, mem_coe] at hv
      rw [(mem_blk.1 hv).2.1] at huv; exact Bool.noConfusion huv
  | j =>
    simp only [Pc_j, mem_coe] at hu
    cases t <;> simp [R2, R2b] at hct
    · simp only [Pc_w, Set.mem_singleton_iff] at hv; subst hv
      have := (pre_iff hpre (D_sub_Sg hu) hrS).1 huv; exact hr (this.1 ▸ hu)
    · simp only [Pc_j, mem_coe] at hv
      have := (pre_iff hpre (D_sub_Sg hu) (D_sub_Sg hv)).1 huv; exact hr (this.1 ▸ hu)
    · simp only [Pc_u, mem_coe] at hv
      obtain ⟨-, -, -, hbe⟩ := mem_blk.1 hv
      simp only [↓reduceIte] at hbe
      exact hbe.1 ⟨u, hu, huv⟩
  | q a =>
    simp only [Pc_q, mem_coe] at hu
    obtain ⟨-, -, hua, hb⟩ := mem_blk.1 hu
    simp only [Bool.false_eq_true, ↓reduceIte] at hb
    cases t <;> simp [R2, R2b] at hct
    · simp only [Pc_w, Set.mem_singleton_iff] at hv; subst hv; subst hct
      rw [hua] at huv; exact Bool.noConfusion huv
    · simp only [Pc_j, mem_coe] at hv
      exact hb ⟨v, hv, huv⟩
  | u a =>
    simp only [Pc_u, mem_coe] at hu
    obtain ⟨-, -, hua, -⟩ := mem_blk.1 hu
    cases t <;> simp [R2, R2b] at hct
    simp only [Pc_w, Set.mem_singleton_iff] at hv; subst hv; subst hct
    rw [hua] at huv; exact Bool.noConfusion huv
  | z a mo =>
    simp only [Pc_z, mem_coe] at hu
    obtain ⟨-, -, hua, hm⟩ := mem_Zs.1 hu
    cases t <;> simp [R2, R2b] at hct
    · simp only [Pc_w, Set.mem_singleton_iff] at hv; subst hv; subst hct
      rw [hua] at huv; exact Bool.noConfusion huv
    · rename_i b
      simp only [Pc_q, mem_coe] at hv
      have := (hm (false, b)).2 hct
      rw [this v hv] at huv; exact Bool.noConfusion huv
    · rename_i b
      simp only [Pc_u, mem_coe] at hv
      have := (hm (true, b)).2 hct
      rw [this v hv] at huv; exact Bool.noConfusion huv

/-- **Lemma 2**: on `E_τ ∩ H_τ` (`|D| ≥ 1`) the frame maps onto `ℱ₂`. -/
theorem lemma2 (hr : r ∉ D) (hD : D.Nonempty) (hE : Ev D r x) (hH : Hev D r x) :
    MapsOnto (Rx x) R2 := by
  have hcond : s038PartCond (Rx x) R2 (Pc D r x) := fun c t =>
    ⟨fun hct u hu => Pc_back hr hE hH c t hct u hu,
      fun hct u hu v hv => Pc_forth hr hE c t hct u hu v hv⟩
  obtain ⟨f, hf, hfib⟩ :=
    (s038_pmorphism_iff (Pc_disj hr) (Pc_cov hH)).2 hcond
  refine ⟨f, fun t => ?_, hf⟩
  obtain ⟨v, hv⟩ := Pc_ne hD hH t
  rw [hfib t] at hv
  exact ⟨v, hv⟩

end Modal.S214
