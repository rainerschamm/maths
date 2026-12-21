import Maths.Random.S238Cond
import Maths.Random.S235Lim

/-!
# S238, part 6: the cores of Theorem 235 with a marked point `r` and the shape conditions

For a core `ω = (D₀, E₀, {c}, {b})` of Theorem 235 (`Maths/Random/S235Defs.lean`) and a point
`r` outside it, `s238_AR` prescribes the arrows of the core and the arrows from `r` into the
core:

* `r → c`, `r → b`;
* `υ₂` (`fD`): no arrow from `r` into `D₀`, and arrows to the `j` points of a fixed subset
  `E_m ⊆ E₀` (`s238_Em`);
* `ψ₃` (no flag): arrows from `r` to all points of `D₀` and of `E_m`;
* `υ₃` (`fE`): no arrow from `r` into `E₀`, and a loop at `r`.

With `j = m + 1 - k` these are `m + 2` arrows in each case, so that the expected number of such
points `r` is about `n 2^{-(m+2)} < 1/2`: this replaces the book's "let `r` be the first
candidate" (for `υ₂`, `ψ₃`) and "`|Q| = 1`" (for `υ₃`) by a condition that makes `r` almost
unique, at the price of a constant.

`s238_Good ω`: for some `r` outside the core, `s238_AR`, the rows of the other points, and the
shape conditions (`s238_ConcF`, `s238_GoodF`).

* `s238_good_maps`: on `Good ω` the frame maps onto some `𝓗^τ_{S,f}` with `S` admissible;
* `s238_good_holds`: `Good ω` implies the event `F_ω` counted by `Y` of Theorem 235;
* `s238_pr_good`: a lower bound for `P(Good ω)`, by Bonferroni's inequality over `r`
  (`s238_bonferroni`) and `s238_shape_fail`;
* `s238_pz`: Paley–Zygmund for the number `W` of good cores with the second moment of `Y`.
-/

namespace Modal.S238

open Finset Modal.Random Modal.S045 Modal.GenSM Modal.S229B Modal.S235 Modal.S230 Modal.S234

local notation "Dep" => Modal.Random.DependsOn

variable {n : ℕ}

/-- A subset of `E` with `j` points. -/
noncomputable def s238_Em (j : ℕ) (E : Finset (Fin n)) : Finset (Fin n) :=
  if h : j ≤ E.card then (Finset.exists_subset_card_eq h).choose else ∅

lemma s238_Em_sub (j : ℕ) (E : Finset (Fin n)) : s238_Em j E ⊆ E := by
  unfold s238_Em
  split_ifs with h
  · exact (Finset.exists_subset_card_eq h).choose_spec.1
  · exact empty_subset _

lemma s238_Em_card {j : ℕ} {E : Finset (Fin n)} (h : j ≤ E.card) : (s238_Em j E).card = j := by
  unfold s238_Em
  split_ifs
  exact (Finset.exists_subset_card_eq h).choose_spec.2

/-- The targets of the prescribed arrows from `r`. -/
noncomputable def s238_Zp (fD fE : Bool) (j : ℕ) (ω : Fin 4 → Finset (Fin n)) (r c b : Fin n) :
    Finset (Fin n) :=
  {c, b} ∪ (if fE then {r} else s238_Em j (ω 1) ∪ (if fD then ∅ else ω 0))

/-- The targets of the prescribed absent arrows from `r`. -/
def s238_Zn (fD fE : Bool) (ω : Fin 4 → Finset (Fin n)) : Finset (Fin n) :=
  if fE then ω 1 else if fD then ω 0 else ∅

/-- The points that must see every `E`-class by free arrows. -/
def s238_XE (fE : Bool) (ω : Fin 4 → Finset (Fin n)) (r : Fin n) : Finset (Fin n) :=
  ω 0 ∪ ω 1 ∪ (if fE then ∅ else {r})

/-- The points that must see every `D`-class by free arrows. -/
def s238_XD (fE : Bool) (r : Fin n) : Finset (Fin n) := if fE then {r} else ∅

/-- The prescribed arrows from `r`. -/
noncomputable def s238_KM (fD fE : Bool) (j : ℕ) (ω : Fin 4 → Finset (Fin n)) (r c b : Fin n) :
    Finset (Fin n × Fin n) :=
  ({r} : Finset (Fin n)) ×ˢ (s238_Zp fD fE j ω r c b ∪ s238_Zn fD fE ω)

/-- The prescribed arrows. -/
noncomputable def s238_KA (fD fE : Bool) (j : ℕ) (ω : Fin 4 → Finset (Fin n)) (r c b : Fin n) :
    Finset (Fin n × Fin n) :=
  s235_Neg ω ∪ s238_KM fD fE j ω r c b

/-- The values of the prescribed arrows. -/
noncomputable def s238_cs (fD fE : Bool) (j : ℕ) (ω : Fin 4 → Finset (Fin n)) (r c b : Fin n)
    (p : Fin n × Fin n) : Bool :=
  decide (p.1 = r ∧ p.2 ∈ s238_Zp fD fE j ω r c b)

/-- The marker of `r`: its prescribed arrows. -/
def s238_Mk (fD fE : Bool) (j : ℕ) (ω : Fin 4 → Finset (Fin n)) (r c b : Fin n)
    (x : s234_St n) : Prop :=
  ∀ p ∈ s238_KM fD fE j ω r c b, x p = s238_cs fD fE j ω r c b p

/-- The event `A`: the prescribed arrows of the core and of `r`. -/
def s238_AR (fD fE : Bool) (j : ℕ) (ω : Fin 4 → Finset (Fin n)) (r c b : Fin n)
    (x : s234_St n) : Prop :=
  ∀ p ∈ s238_KA fD fE j ω r c b, x p = s238_cs fD fE j ω r c b p

/-- The good event of a core with the point `r`. -/
def s238_GoodR (fD fE : Bool) (j smin h1 s0 s1 : ℕ) (ω : Fin 4 → Finset (Fin n))
    (r c b : Fin n) (x : s234_St n) : Prop :=
  s238_Core (ω 0) (ω 1) r c b (s238_AR fD fE j ω r c b) x ∧
  s238_ConcF (ω 0) (ω 1) (s238_Em j (ω 1)) r c b smin h1 s0 s1
    (s238_KS (ω 0) (ω 1) r c b x) x ∧
  s238_GoodF (ω 0) (ω 1) (s238_Em j (ω 1)) (s238_XE fE ω r) (s238_XD fE r) r c b s0
    (s238_KS (ω 0) (ω 1) r c b x) x

/-- The good event of a core. -/
def s238_Good (fD fE : Bool) (j smin h1 s0 s1 : ℕ) (ω : Fin 4 → Finset (Fin n))
    (x : s234_St n) : Prop :=
  ∃ r c b, ω 2 = {c} ∧ ω 3 = {b} ∧ r ∉ s062U ω ∧ s238_GoodR fD fE j smin h1 s0 s1 ω r c b x

lemma s238_flags {fD fE : Bool} (hf : ¬ (fD = true ∧ fE = true)) :
    (fD = true ∧ fE = false) ∨ (fD = false ∧ fE = true) ∨ (fD = false ∧ fE = false) := by
  cases fD <;> cases fE <;> simp at hf ⊢

lemma s238_pr_allEq {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι) (cs : ι → Bool) :
    pr (1 / 2) (fun x : ι → Bool => ∀ i ∈ K, x i = cs i) = (1 / 2 : ℝ) ^ K.card := by
  rw [pr_allEq, ← Finset.prod_const]
  exact Finset.prod_congr rfl fun i _ => by unfold af; split_ifs <;> norm_num

lemma s238_dep_allEq {ι : Type*} (K : Finset ι) (cs : ι → Bool) :
    Dep (fun x : ι → Bool => ∀ i ∈ K, x i = cs i) ↑K := fun x y h =>
  forall₂_congr fun i hi => by rw [h i (mem_coe.2 hi)]

section cfg

variable {k m j : ℕ} {ω : Fin 4 → Finset (Fin n)} {r c b : Fin n} {fD fE : Bool}

/-- The hypotheses on a core with a point `r`. -/
structure s238_W0 (k m : ℕ) (ω : Fin 4 → Finset (Fin n)) (r c b : Fin n) : Prop where
  hω : ω ∈ s062Cfg n (s235_sz k m)
  hc : ω 2 = {c}
  hb : ω 3 = {b}
  hr : r ∉ s062U ω

lemma s238_mem_U0 (h : s238_W0 k m ω r c b) {u : Fin n} :
    u ∈ s062U ω ↔ u ∈ ω 0 ∨ u ∈ ω 1 ∨ u = c ∨ u = b := by
  rw [s229b_mem_U, h.hc, h.hb, mem_singleton, mem_singleton]

lemma s238_cf (h : s238_W0 k m ω r c b) : s238_Cf (ω 0) (ω 1) r c b := by
  have hc2 : c ∈ ω 2 := by rw [h.hc]; exact mem_singleton_self _
  have hb3 : b ∈ ω 3 := by rw [h.hb]; exact mem_singleton_self _
  have hU := fun u => s238_mem_U0 h (u := u)
  have hd : ∀ {a a' : Fin 4}, a ≠ a' → ∀ {u}, u ∈ ω a → u ∈ ω a' → False := fun hne _ h1 h2 =>
    Finset.disjoint_left.1 (s235_disj h.hω hne) h1 h2
  exact ⟨fun e => h.hr ((hU _).2 (Or.inr (Or.inr (Or.inl e)))),
    fun e => h.hr ((hU _).2 (Or.inr (Or.inr (Or.inr e)))),
    fun e => hd (a := 2) (a' := 3) (by decide) hc2 (e ▸ hb3),
    fun e => h.hr ((hU _).2 (Or.inl e)),
    fun e => hd (a := 0) (a' := 2) (by decide) e hc2,
    fun e => hd (a := 0) (a' := 3) (by decide) e hb3,
    fun e => h.hr ((hU _).2 (Or.inr (Or.inl e))),
    fun e => hd (a := 1) (a' := 2) (by decide) e hc2,
    fun e => hd (a := 1) (a' := 3) (by decide) e hb3,
    s235_disj h.hω (by decide)⟩

lemma s238_mem_U' (h : s238_W0 k m ω r c b) {u : Fin n} :
    u ∈ s238_U (ω 0) (ω 1) r c b ↔ u = r ∨ u ∈ s062U ω := by
  rw [s238_mem_U, s238_mem_U0 h]; tauto

lemma s238_mem_Neg (h : s238_W0 k m ω r c b) {p : Fin n × Fin n} :
    p ∈ s235_Neg ω ↔ (p.1 ∈ s062U ω ∧ (p.2 ∈ ω 0 ∨ p.2 = c)) ∨
      ((p.1 = c ∨ p.1 = b) ∧ (p.2 ∈ ω 1 ∨ p.2 = b)) := by
  unfold s235_Neg s235_D s235_E
  simp only [mem_union, mem_product, h.hc, h.hb, mem_singleton]

lemma s238_mem_Zp {z : Fin n} : z ∈ s238_Zp fD fE j ω r c b ↔
    z = c ∨ z = b ∨ (fE = true ∧ z = r) ∨
      (fE = false ∧ (z ∈ s238_Em j (ω 1) ∨ (fD = false ∧ z ∈ ω 0))) := by
  unfold s238_Zp
  cases fD <;> cases fE <;> simp

lemma s238_mem_Zn {z : Fin n} : z ∈ s238_Zn fD fE ω ↔
    (fE = true ∧ z ∈ ω 1) ∨ (fE = false ∧ fD = true ∧ z ∈ ω 0) := by
  unfold s238_Zn
  cases fD <;> cases fE <;> simp

lemma s238_Z_disj (h : s238_W0 k m ω r c b) :
    Disjoint (s238_Zp fD fE j ω r c b) (s238_Zn fD fE ω) := by
  have hcf := s238_cf h
  rw [Finset.disjoint_left]
  intro z hp hn
  have hEm : z ∈ s238_Em j (ω 1) → z ∈ ω 1 := fun hz => s238_Em_sub _ _ hz
  rcases s238_mem_Zn.1 hn with ⟨hE, hz⟩ | ⟨hE, hD, hz⟩
  · rcases s238_mem_Zp.1 hp with rfl | rfl | ⟨-, rfl⟩ | ⟨hE', -⟩
    · exact hcf.hcE hz
    · exact hcf.hbE hz
    · exact hcf.hrE hz
    · rw [hE] at hE'; cases hE'
  · rcases s238_mem_Zp.1 hp with rfl | rfl | ⟨hE', -⟩ | ⟨-, hz' | ⟨hD', -⟩⟩
    · exact hcf.hcD hz
    · exact hcf.hbD hz
    · rw [hE] at hE'; cases hE'
    · exact Finset.disjoint_left.1 hcf.hDE hz (hEm hz')
    · rw [hD] at hD'; cases hD'

/-- The number of prescribed arrows from `r` is `m + 2`. -/
lemma s238_card_Z (h : s238_W0 k m ω r c b) (hf : ¬ (fD = true ∧ fE = true)) (hk : 2 ≤ k)
    (hkm : k ≤ m) (hj : j + k = m + 1) :
    (s238_Zp fD fE j ω r c b ∪ s238_Zn fD fE ω).card = m + 2 := by
  have hcf := s238_cf h
  have h0 := s235_card0 h.hω
  have h1 := s235_card1 h.hω
  have hEm := s238_Em_card (j := j) (E := ω 1) (by omega)
  have hEs := s238_Em_sub j (ω 1)
  have hcb : ({c, b} : Finset (Fin n)).card = 2 := card_pair hcf.hcb
  rw [card_union_of_disjoint (s238_Z_disj h)]
  have hEmD : Disjoint (s238_Em j (ω 1)) (ω 0) :=
    (disjoint_of_subset_left hEs hcf.hDE.symm)
  have hcbE : Disjoint ({c, b} : Finset (Fin n)) (s238_Em j (ω 1)) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    rcases mem_insert.1 hz with rfl | hz
    · exact hcf.hcE (hEs hz')
    · rw [mem_singleton.1 hz] at hz'; exact hcf.hbE (hEs hz')
  have hcbD : Disjoint ({c, b} : Finset (Fin n)) (ω 0) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    rcases mem_insert.1 hz with rfl | hz
    · exact hcf.hcD hz'
    · rw [mem_singleton.1 hz] at hz'; exact hcf.hbD hz'
  have hcbr : Disjoint ({c, b} : Finset (Fin n)) {r} := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    rw [mem_singleton.1 hz'] at hz
    rcases mem_insert.1 hz with e | hz
    · exact hcf.hrc e
    · exact hcf.hrb (mem_singleton.1 hz)
  rcases s238_flags hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [s238_Zp, s238_Zn, ↓reduceIte, Bool.false_eq_true, union_empty]
    rw [card_union_of_disjoint hcbE, hcb, hEm, h0]
    omega
  · simp only [s238_Zp, s238_Zn, ↓reduceIte]
    rw [card_union_of_disjoint hcbr, hcb, card_singleton, h1]
    omega
  · simp only [s238_Zp, s238_Zn, ↓reduceIte, Bool.false_eq_true, card_empty]
    rw [card_union_of_disjoint (disjoint_union_right.2 ⟨hcbE, hcbD⟩),
      card_union_of_disjoint hEmD, hcb, hEm, h0]
    omega

lemma s238_card_KM (h : s238_W0 k m ω r c b) (hf : ¬ (fD = true ∧ fE = true)) (hk : 2 ≤ k)
    (hkm : k ≤ m) (hj : j + k = m + 1) : (s238_KM fD fE j ω r c b).card = m + 2 := by
  unfold s238_KM
  rw [card_product, card_singleton, one_mul, s238_card_Z h hf hk hkm hj]

lemma s238_KM_disj (h : s238_W0 k m ω r c b) :
    Disjoint (s235_Neg ω) (s238_KM fD fE j ω r c b) := by
  have hcf := s238_cf h
  rw [Finset.disjoint_left]
  rintro p hp hp'
  have hpr : p.1 = r := mem_singleton.1 (mem_product.1 hp').1
  rcases (s238_mem_Neg h).1 hp with ⟨h1, -⟩ | ⟨h1 | h1, -⟩
  · exact h.hr (hpr ▸ h1)
  · exact hcf.hrc (hpr.symm.trans h1)
  · exact hcf.hrb (hpr.symm.trans h1)

lemma s238_card_KA (h : s238_W0 k m ω r c b) (hf : ¬ (fD = true ∧ fE = true)) (hk : 2 ≤ k)
    (hkm : k ≤ m) (hj : j + k = m + 1) :
    (s238_KA fD fE j ω r c b).card = (k + m) * k + 2 * m + (m + 2) := by
  unfold s238_KA
  rw [card_union_of_disjoint (s238_KM_disj h), s238_card_KM h hf hk hkm hj,
    s235_card_Neg h.hω (by omega) (by omega)]

/-- `P(A) = 2^{-|Neg| - (m + 2)}`. -/
lemma s238_pr_AR (h : s238_W0 k m ω r c b) (hf : ¬ (fD = true ∧ fE = true)) (hk : 2 ≤ k)
    (hkm : k ≤ m) (hj : j + k = m + 1) :
    pr (1 / 2) (s238_AR fD fE j ω r c b) = (1 / 2 : ℝ) ^ ((k + m) * k + 2 * m + (m + 2)) := by
  unfold s238_AR
  rw [s238_pr_allEq, s238_card_KA h hf hk hkm hj]

lemma s238_pr_Mk (h : s238_W0 k m ω r c b) (hf : ¬ (fD = true ∧ fE = true)) (hk : 2 ≤ k)
    (hkm : k ≤ m) (hj : j + k = m + 1) :
    pr (1 / 2) (s238_Mk fD fE j ω r c b) = (1 / 2 : ℝ) ^ (m + 2) := by
  unfold s238_Mk
  rw [s238_pr_allEq, s238_card_KM h hf hk hkm hj]

lemma s238_AR_Mk {x : s234_St n} (hA : s238_AR fD fE j ω r c b x) :
    s238_Mk fD fE j ω r c b x := fun p hp => hA p (mem_union_right _ hp)

lemma s238_AR_true {x : s234_St n} (hA : s238_AR fD fE j ω r c b x) {z : Fin n}
    (hz : z ∈ s238_Zp fD fE j ω r c b) : x (r, z) = true := by
  have := hA (r, z) (mem_union_right _ (mem_product.2 ⟨mem_singleton_self _,
    mem_union_left _ hz⟩))
  rw [this]
  simp [s238_cs, hz]

lemma s238_AR_false (h : s238_W0 k m ω r c b)
    {x : s234_St n} (hA : s238_AR fD fE j ω r c b x) {z : Fin n}
    (hz : z ∈ s238_Zn fD fE ω) : x (r, z) = false := by
  have := hA (r, z) (mem_union_right _ (mem_product.2 ⟨mem_singleton_self _,
    mem_union_right _ hz⟩))
  rw [this]
  have hz' : z ∉ s238_Zp fD fE j ω r c b := fun hp =>
    Finset.disjoint_left.1 (s238_Z_disj h) hp hz
  simp [s238_cs, hz']

lemma s238_AR_neg (h : s238_W0 k m ω r c b) {x : s234_St n}
    (hA : s238_AR fD fE j ω r c b x) {p : Fin n × Fin n} (hp : p ∈ s235_Neg ω) :
    x p = false := by
  have hcf := s238_cf h
  rw [hA p (mem_union_left _ hp)]
  have hpr : p.1 ≠ r := by
    intro hpr
    rcases (s238_mem_Neg h).1 hp with ⟨h1, -⟩ | ⟨h1 | h1, -⟩
    · exact h.hr (hpr ▸ h1)
    · exact hcf.hrc (hpr.symm.trans h1)
    · exact hcf.hrb (hpr.symm.trans h1)
  simp [s238_cs, hpr]

/-- The prescribed arrows give the conditions of Lemma 1. -/
lemma s238_base (h : s238_W0 k m ω r c b) (hf : ¬ (fD = true ∧ fE = true)) {x : s234_St n}
    (hA : s238_AR fD fE j ω r c b x) :
    s238_Base (ω 0) (ω 1) (s238_XE fE ω r) (s238_XD fE r) r c b fD fE x := by
  have hU := fun u => s238_mem_U0 h (u := u)
  refine ⟨fun u hu d hd => s238_AR_neg h hA ((s238_mem_Neg h).2 (Or.inl ⟨?_, ?_⟩)),
    fun u hu e he => s238_AR_neg h hA ((s238_mem_Neg h).2 (Or.inr ⟨?_, ?_⟩)),
    s238_AR_true hA (s238_mem_Zp.2 (Or.inl rfl)),
    s238_AR_true hA (s238_mem_Zp.2 (Or.inr (Or.inl rfl))), ?_, ?_, ?_, ?_⟩
  · simp only [mem_union, mem_insert, mem_singleton] at hu
    exact (hU _).2 (by tauto)
  · simpa [or_comm] using hd
  · simpa using hu
  · simpa [or_comm] using he
  · intro hD d hd
    have hE : fE = false := by
      cases hfE : fE
      · rfl
      · exact absurd ⟨hD, hfE⟩ hf
    exact s238_AR_false h hA (s238_mem_Zn.2 (Or.inr ⟨hE, hD, hd⟩))
  · intro hD
    cases hfE : fE
    · right
      intro d hd
      exact s238_AR_true hA (s238_mem_Zp.2 (Or.inr (Or.inr (Or.inr ⟨hfE, Or.inr ⟨hD, hd⟩⟩))))
    · left
      simp [s238_XD]
  · intro hE e he
    exact s238_AR_false h hA (s238_mem_Zn.2 (Or.inl ⟨hE, he⟩))
  · intro hE
    simp [s238_XE, hE]

/-- The prescribed arrows are inside `U` and are not used elsewhere. -/
lemma s238_aok (h : s238_W0 k m ω r c b) :
    s238_AOk (ω 0) (ω 1) (s238_Em j (ω 1)) (s238_XE fE ω r) (s238_XD fE r) r c b
      (↑(s238_KA fD fE j ω r c b) : Set (Fin n × Fin n)) := by
  have hcf := s238_cf h
  have hU' := fun u => s238_mem_U' h (u := u)
  have hEs := s238_Em_sub j (ω 1)
  have hZ : ∀ z, z ∈ s238_Zp fD fE j ω r c b ∪ s238_Zn fD fE ω →
      z ∈ s238_U (ω 0) (ω 1) r c b := by
    intro z hz
    rw [s238_mem_U]
    rcases mem_union.1 hz with hz | hz
    · rcases s238_mem_Zp.1 hz with h1 | h1 | ⟨-, h1⟩ | ⟨-, h1 | ⟨-, h1⟩⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h1)))
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inl (hEs h1))
      · exact Or.inl h1
    · rcases s238_mem_Zn.1 hz with ⟨-, h1⟩ | ⟨-, -, h1⟩
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h1
  have hKM : ∀ {p : Fin n × Fin n}, p ∈ s238_KM fD fE j ω r c b →
      p.1 = r ∧ p.2 ∈ s238_Zp fD fE j ω r c b ∪ s238_Zn fD fE ω := fun hp =>
    ⟨mem_singleton.1 (mem_product.1 hp).1, (mem_product.1 hp).2⟩
  refine ⟨fun p hp => ?_, fun p hp ⟨h1, h2⟩ => ?_, fun p hp ⟨h1, h2⟩ => ?_,
    fun p hp ⟨h1, h2⟩ => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · rcases mem_union.1 (mem_coe.1 hp) with hp | hp
    · have := mem_product.1 (s235_neg_sub ω hp)
      exact mem_coe.2 (mem_product.2 ⟨(hU' _).2 (Or.inr this.1), (hU' _).2 (Or.inr this.2)⟩)
    · obtain ⟨e, hz⟩ := hKM hp
      exact mem_coe.2 (mem_product.2 ⟨(hU' _).2 (Or.inl e), hZ _ hz⟩)
  · rcases mem_union.1 (mem_coe.1 hp) with hp | hp
    · rcases (s238_mem_Neg h).1 hp with ⟨-, h3 | h3⟩ | ⟨h3 | h3, -⟩
      · rcases h2 with h2 | h2
        · exact hcf.hrD (h2 ▸ h3)
        · exact hcf.hbD (h2 ▸ h3)
      · rcases h2 with h2 | h2
        · exact hcf.hrc (h2.symm.trans h3)
        · exact hcf.hcb (h3.symm.trans h2)
      · rcases mem_union.1 h1 with h1 | h1
        · exact hcf.hcD (h3 ▸ h1)
        · exact hcf.hcE (h3 ▸ h1)
      · rcases mem_union.1 h1 with h1 | h1
        · exact hcf.hbD (h3 ▸ h1)
        · exact hcf.hbE (h3 ▸ h1)
    · rw [(hKM hp).1] at h1
      rcases mem_union.1 h1 with h1 | h1
      · exact hcf.hrD h1
      · exact hcf.hrE h1
  · obtain ⟨h2E, h2m⟩ := mem_sdiff.1 h2
    have hXE : p.1 ∈ ω 0 ∨ p.1 ∈ ω 1 ∨ (fE = false ∧ p.1 = r) := by
      unfold s238_XE at h1
      cases fE <;> simp at h1 ⊢ <;> tauto
    rcases mem_union.1 (mem_coe.1 hp) with hp | hp
    · rcases (s238_mem_Neg h).1 hp with ⟨-, h3 | h3⟩ | ⟨h3 | h3, -⟩
      · exact Finset.disjoint_left.1 hcf.hDE h3 h2E
      · exact hcf.hcE (h3 ▸ h2E)
      · rcases hXE with h4 | h4 | ⟨-, h4⟩
        · exact hcf.hcD (h3 ▸ h4)
        · exact hcf.hcE (h3 ▸ h4)
        · exact hcf.hrc (h4.symm.trans h3)
      · rcases hXE with h4 | h4 | ⟨-, h4⟩
        · exact hcf.hbD (h3 ▸ h4)
        · exact hcf.hbE (h3 ▸ h4)
        · exact hcf.hrb (h4.symm.trans h3)
    · obtain ⟨e, hz⟩ := hKM hp
      have hfE : fE = false := by
        rcases hXE with h4 | h4 | ⟨h4, -⟩
        · exact absurd (e ▸ h4) hcf.hrD
        · exact absurd (e ▸ h4) hcf.hrE
        · exact h4
      rcases mem_union.1 hz with hz | hz
      · rcases s238_mem_Zp.1 hz with h3 | h3 | ⟨h3, -⟩ | ⟨-, h3 | ⟨-, h3⟩⟩
        · exact hcf.hcE (h3 ▸ h2E)
        · exact hcf.hbE (h3 ▸ h2E)
        · rw [hfE] at h3; cases h3
        · exact h2m h3
        · exact Finset.disjoint_left.1 hcf.hDE h3 h2E
      · rcases s238_mem_Zn.1 hz with ⟨h3, -⟩ | ⟨-, -, h3⟩
        · rw [hfE] at h3; cases h3
        · exact Finset.disjoint_left.1 hcf.hDE h3 h2E
  · have hXD : fE = true ∧ p.1 = r := by
      unfold s238_XD at h1
      cases fE <;> simp at h1 ⊢
      exact h1
    obtain ⟨hfE, e⟩ := hXD
    rcases mem_union.1 (mem_coe.1 hp) with hp | hp
    · rcases (s238_mem_Neg h).1 hp with ⟨h3, -⟩ | ⟨h3 | h3, -⟩
      · exact h.hr (e ▸ h3)
      · exact hcf.hrc (e.symm.trans h3)
      · exact hcf.hrb (e.symm.trans h3)
    · obtain ⟨-, hz⟩ := hKM hp
      rcases mem_union.1 hz with hz | hz
      · rcases s238_mem_Zp.1 hz with h3 | h3 | ⟨-, h3⟩ | ⟨h3, -⟩
        · exact hcf.hcD (h3 ▸ h2)
        · exact hcf.hbD (h3 ▸ h2)
        · exact hcf.hrD (h3 ▸ h2)
        · rw [hfE] at h3; cases h3
      · rcases s238_mem_Zn.1 hz with ⟨-, h3⟩ | ⟨h3, -⟩
        · exact Finset.disjoint_left.1 hcf.hDE h2 h3
        · rw [hfE] at h3; cases h3
  · unfold s238_XE at hu
    rw [s238_mem_U]
    cases fE <;> simp at hu <;> tauto
  · unfold s238_XD at hu
    rw [s238_mem_U]
    cases fE <;> simp at hu
    exact Or.inr (Or.inr (Or.inl hu))

lemma s238_XE_sup : ω 0 ∪ ω 1 ⊆ s238_XE fE ω r := subset_union_left

lemma s238_card_U (h : s238_W0 k m ω r c b) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (s238_U (ω 0) (ω 1) r c b).card = k + m + 1 := by
  have e : s238_U (ω 0) (ω 1) r c b = insert r (s062U ω) := by
    ext u; rw [s238_mem_U' h, mem_insert]
  rw [e, card_insert_of_notMem h.hr, s235_card_U h.hω hk hm]

lemma s238_card_T (h : s238_W0 k m ω r c b) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (s238_T (ω 0) (ω 1) r c b).card = n - (k + m) - 1 := by
  unfold s238_T
  rw [card_compl, s238_card_U h hk hm, Fintype.card_fin]
  omega

end cfg

/-! ## Bonferroni's inequality -/

lemma s238_pr_exists_disj {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (R : Finset κ) (H : κ → (ι → Bool) → Prop)
    (hd : ∀ r ∈ R, ∀ r' ∈ R, r ≠ r' → ∀ x, ¬ (H r x ∧ H r' x)) :
    pr (1 / 2) (fun x => ∃ r ∈ R, H r x) = ∑ r ∈ R, pr (1 / 2) (H r) := by
  induction R using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, ← pr_false (p := (1 / 2 : ℝ)) (ι := ι)]
    exact pr_congr fun x => by simp
  | insert a R ha ih =>
    rw [Finset.sum_insert ha, ← ih (fun r hr r' hr' =>
      hd r (mem_insert_of_mem hr) r' (mem_insert_of_mem hr')),
      ← s230_pr_or_disj (A := H a) (B := fun x => ∃ r ∈ R, H r x)]
    · exact pr_congr fun x => by simp
    · rintro x ⟨h1, r, hr, h2⟩
      exact hd a (mem_insert_self _ _) r (mem_insert_of_mem hr) (fun e => ha (e ▸ hr)) x
        ⟨h1, h2⟩

/-- **Bonferroni**: `P(∃ r, G_r) ≥ ∑_r (P(G_r) - ∑_{r' ≠ r} P(G_r ∧ G_{r'}))`. -/
theorem s238_bonferroni {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (R : Finset κ) (G : κ → (ι → Bool) → Prop) :
    ∑ r ∈ R, (pr (1 / 2) (G r) - ∑ r' ∈ R.erase r, pr (1 / 2) (fun x => G r x ∧ G r' x)) ≤
      pr (1 / 2) (fun x => ∃ r ∈ R, G r x) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hdisj : ∀ r ∈ R, ∀ r' ∈ R, r ≠ r' → ∀ x,
      ¬ ((G r x ∧ ∀ r'' ∈ R.erase r, ¬ G r'' x) ∧ (G r' x ∧ ∀ r'' ∈ R.erase r', ¬ G r'' x)) := by
    rintro r hr r' hr' hne x ⟨⟨h1, -⟩, ⟨-, h4⟩⟩
    exact h4 r (mem_erase.2 ⟨hne, hr⟩) h1
  have h1 : pr (1 / 2) (fun x => ∃ r ∈ R, G r x ∧ ∀ r'' ∈ R.erase r, ¬ G r'' x) ≤
      pr (1 / 2) (fun x => ∃ r ∈ R, G r x) :=
    pr_mono hp hp1 fun x ⟨r, hr, h⟩ => ⟨r, hr, h.1⟩
  rw [s238_pr_exists_disj R (fun r x => G r x ∧ ∀ r'' ∈ R.erase r, ¬ G r'' x) hdisj] at h1
  refine le_trans (Finset.sum_le_sum fun r _ => ?_) h1
  have h2 : pr (1 / 2) (G r) ≤ pr (1 / 2) (fun x => G r x ∧ ∀ r'' ∈ R.erase r, ¬ G r'' x) +
      pr (1 / 2) (fun x => ∃ r' ∈ R.erase r, G r x ∧ G r' x) := by
    refine (pr_mono hp hp1 fun x hx => ?_).trans (pr_or_le hp hp1 _ _)
    by_cases h : ∀ r'' ∈ R.erase r, ¬ G r'' x
    · exact Or.inl ⟨hx, h⟩
    · push Not at h
      obtain ⟨r', hr', hG⟩ := h
      exact Or.inr ⟨r', hr', hx, hG⟩
  have h3 := pr_exists_le hp hp1 (R.erase r) (fun r' x => G r x ∧ G r' x)
  linarith

/-! ## The good event -/

/-- `g` for the sizes `k`, `m`. -/
noncomputable def s238_gK (k m : ℕ) : ℝ :=
  (1 - (1 / 2 : ℝ) ^ (k - 1)) * (1 - (1 / 2 : ℝ) ^ (m - 1))

/-- `ρ` for the sizes `k`, `m`. -/
noncomputable def s238_rhoK (k m : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k - 1 + 1) + s238_gK k m

/-- The bound for the failure of the shape conditions. -/
noncomputable def s238_delta (n k m w smin s0 s1 : ℕ) (s ε : ℝ) : ℝ :=
  ((n - (k + m) - 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (k - 1 + 1) / s238_rhoK k m) / s ^ 2 +
    (12 * (smin : ℝ) + 32768 * ((s1 - s0 : ℕ) : ℝ)) * (2 / w) + ε

section good

variable {k m j smin h1 s0 s1 : ℕ} {ω : Fin 4 → Finset (Fin n)} {fD fE : Bool}

/-- **On the good event the frame maps onto some `𝓗^τ_{S,f}`** (Lemma 1). -/
theorem s238_Good_maps (hω : ω ∈ s062Cfg n (s235_sz k m)) (hf : ¬ (fD = true ∧ fE = true))
    {x : s234_St n} (h : s238_Good fD fE j smin h1 s0 s1 ω x) :
    ∃ (fC fB fr : Bool) (S : Finset s238_Lab), s238_Adm S ∧
      MapsOnto (fun u v : Fin n => x (u, v) = true) (s238_H fD fE fC fB fr S) := by
  obtain ⟨r, c, b, hc, hb, hr, hCore, hConc, hGood⟩ := h
  have hW : s238_W0 k m ω r c b := ⟨hω, hc, hb, hr⟩
  obtain ⟨S, hS, hM⟩ := s238_good_maps (s238_cf hW) s238_XE_sup (s238_base hW hf hCore.1)
    hCore.2 hConc hGood
  exact ⟨_, _, _, S, hS, hM⟩

/-- The good event implies the event `F_ω` of Theorem 235. -/
lemma s238_Good_holds (hω : ω ∈ s062Cfg n (s235_sz k m)) {x : s234_St n}
    (h : s238_Good fD fE j smin h1 s0 s1 ω x) : (s235_spec ω).Holds x := by
  obtain ⟨r, c, b, hc, hb, hr, hCore, -, -⟩ := h
  have hW : s238_W0 k m ω r c b := ⟨hω, hc, hb, hr⟩
  rw [s235_holds_iff]
  refine ⟨⟨fun i hi => absurd hi (notMem_empty _), fun i hi => s238_AR_neg hW hCore.1 hi⟩,
    fun v hv ρ _ => ?_⟩
  have hvU : v ∉ s062U ω := (mem_sdiff.1 hv).2
  have hmem : ∀ d, d ∈ s235_D ω → x (v, d) = true → ∃ i ∈ ((s235_spec ω).req ρ).H v,
      x i = true := fun d hd hx => ⟨(v, d), by
    change (v, d) ∈ ({v} : Finset (Fin n)) ×ˢ s235_D ω
    exact mem_product.2 ⟨mem_singleton_self _, hd⟩, hx⟩
  have hcD : c ∈ s235_D ω := s235_mem_D.2 (Or.inr (by rw [hc]; exact mem_singleton_self _))
  by_cases hvr : v = r
  · subst hvr
    exact hmem c hcD (s238_AR_true hCore.1 (s238_mem_Zp.2 (Or.inl rfl)))
  · have hvT : v ∈ s238_T (ω 0) (ω 1) r c b :=
      mem_compl.2 fun hU => ((s238_mem_U' hW).1 hU).elim hvr hvU
    rcases hCore.2 v hvT with hK | hG
    · exact hmem c hcD hK.1
    · obtain ⟨d, hd, hx⟩ := hG.1
      exact hmem d (s235_mem_D.2 (Or.inl hd)) hx

/-- **The probability of the good event.** -/
theorem s238_pr_good (hω : ω ∈ s062Cfg n (s235_sz k m)) (hf : ¬ (fD = true ∧ fE = true))
    (hk : 2 ≤ k) (hkm : k ≤ m) (hn : k + m + 2 ≤ n) (hj : j + k = m + 1) {w h0 : ℕ}
    {s ε : ℝ} (hw : 0 < w) (hD : 16 * w ^ 2 ≤ k - 2) (hK : 16 * w ^ 2 ≤ h0) (hs1 : s1 ≤ h0)
    (hs0 : 3 ≤ s0) (hsmin : 1 ≤ smin) (hs : 0 < s)
    (hμ0 : (h0 : ℝ) + s ≤
      ((n - (k + m) - 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (k - 1 + 1) / s238_rhoK k m))
    (hμ1 : ((n - (k + m) - 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (k - 1 + 1) / s238_rhoK k m) + s ≤ h1)
    (hε0 : 0 ≤ ε)
    (hε : ∀ bb kk : ℕ, bb + kk = n - (k + m) - 1 → kk ≤ h1 →
      s238_gK k m ^ bb * ((4 * (((k + m : ℕ) : ℝ) + kk) + 4 +
        4 * (((k + m + 1 : ℕ) : ℝ) + kk)) * (1 / 2 : ℝ) ^ smin) +
        s238_eps3 n bb s0 s1 (s238_gK k m) ≤ s238_gK k m ^ bb * ε) :
    ((n - (k + m) : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ ((k + m) * k + 2 * m + (m + 2)) *
        s238_rhoK k m ^ (n - (k + m) - 1 - 1) *
        (s238_rhoK k m * (1 - s238_delta n k m w smin s0 s1 s ε) -
          ((n - (k + m) - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m + 2))) ≤
      pr (1 / 2) (s238_Good fD fE j smin h1 s0 s1 ω) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  obtain ⟨c, hc⟩ := card_eq_one.1 (s235_card2 hω)
  obtain ⟨b, hb⟩ := card_eq_one.1 (s235_card3 hω)
  set R := (s062U ω)ᶜ with hR
  have hRcard : R.card = n - (k + m) := by
    rw [hR, card_compl, s235_card_U hω (by omega) (by omega), Fintype.card_fin]
  set G : Fin n → s234_St n → Prop := fun r => s238_GoodR fD fE j smin h1 s0 s1 ω r c b with hG
  have hstep : pr (1 / 2) (fun x => ∃ r ∈ R, G r x) ≤
      pr (1 / 2) (s238_Good fD fE j smin h1 s0 s1 ω) :=
    pr_mono hp hp1 fun x ⟨r, hr, h⟩ => ⟨r, c, b, hc, hb, mem_compl.1 hr, h⟩
  refine le_trans ?_ ((s238_bonferroni R G).trans hstep)
  set ρ := s238_rhoK k m with hρ
  set PA : ℝ := (1 / 2 : ℝ) ^ ((k + m) * k + 2 * m + (m + 2)) with hPA
  set t := n - (k + m) - 1 with ht
  have ht1 : t = (t - 1) + 1 := by omega
  have hterm : ∀ r ∈ R, PA * ρ ^ (t - 1) *
      (ρ * (1 - s238_delta n k m w smin s0 s1 s ε) - (t : ℝ) * (1 / 2 : ℝ) ^ (m + 2)) ≤
      pr (1 / 2) (G r) - ∑ r' ∈ R.erase r, pr (1 / 2) (fun x => G r x ∧ G r' x) := by
    intro r hr
    have hW : s238_W0 k m ω r c b := ⟨hω, hc, hb, mem_compl.1 hr⟩
    have hcf := s238_cf hW
    have hok := s238_aok (j := j) (fD := fD) (fE := fE) hW
    have hA : Dep (s238_AR fD fE j ω r c b) ↑(s238_KA fD fE j ω r c b) :=
      s238_dep_allEq _ _
    have h0c := s235_card0 hω
    have h1c := s235_card1 hω
    have hTc := s238_card_T hW (by omega) (by omega)
    have hgeq : s238_g (ω 0) (ω 1) = s238_gK k m := by
      unfold s238_g s238_gK; rw [h0c, h1c]
    have hkeq : s238_kap (ω 0) = (1 / 2 : ℝ) ^ (k - 1 + 1) := by
      unfold s238_kap; rw [h0c]
    have hρeq : s238_rho (ω 0) (ω 1) = ρ := by
      unfold s238_rho; rw [hgeq, hkeq, hρ]; rfl
    have hPAr := s238_pr_AR hW hf hk hkm hj
    have hCore : pr (1 / 2) (s238_Core (ω 0) (ω 1) r c b (s238_AR fD fE j ω r c b)) =
        PA * ρ ^ t := by
      rw [s238_pr_Core hcf _ hA hok.sub, hPAr, hρeq, hTc]
    -- the shape conditions
    have hEmc : (ω 1 \ s238_Em j (ω 1)).card = k - 2 := by
      have h1 := card_sdiff_add_card_eq_card (s238_Em_sub j (ω 1))
      have h2 := s238_Em_card (j := j) (E := ω 1) (by omega)
      omega
    have hXEc : ((s238_XE fE ω r).card : ℝ) ≤ ((k + m : ℕ) : ℝ) := by
      have h1 : (s238_XE fE ω r).card ≤ (ω 0 ∪ ω 1).card + 1 := by
        unfold s238_XE
        refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
        cases fE <;> simp
      have h2 := card_union_le (ω 0) (ω 1)
      exact_mod_cast (by omega : (s238_XE fE ω r).card ≤ k + m)
    have hXDc : ((s238_XD fE r).card : ℝ) ≤ 1 := by
      have : (s238_XD fE r).card ≤ 1 := by
        unfold s238_XD; cases fE <;> simp
      exact_mod_cast this
    have hUc := s238_card_U hW (by omega : 1 ≤ k) (by omega : 1 ≤ m)
    have hfail := s238_shape_fail hcf (s238_AR fD fE j ω r c b) hA hok hw
      (by rw [h0c]; omega) (by rw [hEmc]; exact hD) hK hs1 hs0 hsmin hs
      (by rw [hTc, hkeq, hρeq]; exact hμ0) (by rw [hTc, hkeq, hρeq]; exact hμ1) hε0
      (by
        intro bb kk hbk hkk
        rw [hTc] at hbk
        rw [hgeq, hUc]
        refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_
          (by positivity)) (pow_nonneg (by rw [← hgeq]; exact s238_g_nonneg) _)) le_rfl)
          (hε bb kk hbk hkk)
        linarith) (h1 := h1)
    rw [hTc, hkeq, hρeq, hCore] at hfail
    have hsum := s230_pr_or_disj
      (A := fun x : s234_St n => G r x)
      (B := fun x : s234_St n => s238_Core (ω 0) (ω 1) r c b (s238_AR fD fE j ω r c b) x ∧
        ¬ (s238_ConcF (ω 0) (ω 1) (s238_Em j (ω 1)) r c b smin h1 s0 s1
            (s238_KS (ω 0) (ω 1) r c b x) x ∧
          s238_GoodF (ω 0) (ω 1) (s238_Em j (ω 1)) (s238_XE fE ω r) (s238_XD fE r) r c b s0
            (s238_KS (ω 0) (ω 1) r c b x) x))
      (fun x ⟨h1, h2⟩ => h2.2 h1.2)
    rw [pr_congr (fun x : s234_St n => (by
      rw [hG]; unfold s238_GoodR; tauto :
      (G r x ∨ (s238_Core (ω 0) (ω 1) r c b (s238_AR fD fE j ω r c b) x ∧
        ¬ (s238_ConcF (ω 0) (ω 1) (s238_Em j (ω 1)) r c b smin h1 s0 s1
            (s238_KS (ω 0) (ω 1) r c b x) x ∧
          s238_GoodF (ω 0) (ω 1) (s238_Em j (ω 1)) (s238_XE fE ω r) (s238_XD fE r) r c b s0
            (s238_KS (ω 0) (ω 1) r c b x) x))) ↔
      s238_Core (ω 0) (ω 1) r c b (s238_AR fD fE j ω r c b) x)), hCore] at hsum
    -- pairs
    have hpair : ∀ r' ∈ R.erase r, pr (1 / 2) (fun x => G r x ∧ G r' x) ≤
        PA * ρ ^ (t - 1) * (1 / 2 : ℝ) ^ (m + 2) := by
      intro r' hr'
      have hne : r' ≠ r := ne_of_mem_erase hr'
      have hr'U : r' ∉ s062U ω := mem_compl.1 (mem_of_mem_erase hr')
      have hW' : s238_W0 k m ω r' c b := ⟨hω, hc, hb, hr'U⟩
      have hr'T : r' ∈ s238_T (ω 0) (ω 1) r c b :=
        mem_compl.2 fun hU => ((s238_mem_U' hW).1 hU).elim hne hr'U
      have e := s238_pr_prod hcf (s238_AR fD fE j ω r c b) (s238_Mk fD fE j ω r' c b) hA
        hok.sub ((s238_T (ω 0) (ω 1) r c b).erase r') (erase_subset _ _)
        ↑(s238_KM fD fE j ω r' c b) (s238_dep_allEq _ _) (fun p hp hpA => by
          have hp1 : p.1 = r' := mem_singleton.1 (mem_product.1 (mem_coe.1 hp)).1
          rcases mem_union.1 (mem_coe.1 hpA) with h | h
          · rcases (s238_mem_Neg hW).1 h with ⟨h3, -⟩ | ⟨h3 | h3, -⟩
            · exact hr'U (hp1 ▸ h3)
            · exact (s238_cf hW').hrc (hp1.symm.trans h3)
            · exact (s238_cf hW').hrb (hp1.symm.trans h3)
          · exact hne (hp1.symm.trans (mem_singleton.1 (mem_product.1 h).1)))
        (fun p hp => Or.inl fun hm =>
          (ne_of_mem_erase hm) (mem_singleton.1 (mem_product.1 (mem_coe.1 hp)).1))
      rw [card_erase_of_mem hr'T, hTc, hPAr, hρeq, s238_pr_Mk hW' hf hk hkm hj] at e
      rw [← e]
      refine pr_mono hp hp1 fun x ⟨h1, h2⟩ => ⟨h1.1.1, fun w hw => h1.1.2 w
        (mem_of_mem_erase hw), s238_AR_Mk h2.1.1⟩
    have hsumpair : ∑ r' ∈ R.erase r, pr (1 / 2) (fun x => G r x ∧ G r' x) ≤
        (t : ℝ) * (PA * ρ ^ (t - 1) * (1 / 2 : ℝ) ^ (m + 2)) := by
      refine (Finset.sum_le_sum hpair).trans (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul, card_erase_of_mem hr, hRcard]
    have hρt : ρ ^ t = ρ ^ (t - 1) * ρ := by rw [← pow_succ, ← ht1]
    rw [hρt] at hsum hfail
    unfold s238_delta
    rw [← hρ, ← ht]
    have hmain : PA * (ρ ^ (t - 1) * ρ) * (1 - ((t : ℝ) * ((1 / 2 : ℝ) ^ (k - 1 + 1) / ρ) /
        s ^ 2 + (12 * (smin : ℝ) + 32768 * ((s1 - s0 : ℕ) : ℝ)) * (2 / w) + ε)) ≤
        pr (1 / 2) (G r) := by linarith
    linarith
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum hterm)
  rw [Finset.sum_const, nsmul_eq_mul, hRcard]

end good

/-! ## The count -/

/-- `W`: the number of good cores. -/
noncomputable def s238_W (fD fE : Bool) (j smin h1 s0 s1 n k m : ℕ) (x : s234_St n) : ℝ :=
  gsm_W (s062Cfg n (s235_sz k m)) (fun _ => (1 : ℝ))
    (fun ω => s238_Good fD fE j smin h1 s0 s1 ω) x

section count

variable {fD fE : Bool} {j smin h1 s0 s1 k m : ℕ}

lemma s238_W_nonneg (x : s234_St n) : 0 ≤ s238_W fD fE j smin h1 s0 s1 n k m x :=
  gsm_W_nonneg (fun _ _ => zero_le_one) _ x

lemma s238_W_le_Y (x : s234_St n) : s238_W fD fE j smin h1 s0 s1 n k m x ≤ s235_Y n k m x := by
  classical
  unfold s238_W s235_Y gsm_W
  refine Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left ?_ zero_le_one
  unfold ind
  by_cases h : s238_Good fD fE j smin h1 s0 s1 ω x
  · simp only [h, s238_Good_holds hω h, ↓reduceIte, le_refl]
  · simp only [h, ↓reduceIte]; split_ifs <;> norm_num

/-- **Paley–Zygmund** for `W`, with the second moment of `Y`. -/
theorem s238_pz :
    ex (1 / 2) (s238_W fD fE j smin h1 s0 s1 n k m) ^ 2 ≤
      ex (1 / 2) (fun x => s235_Y n k m x ^ 2) *
        pr (1 / 2) (fun x => s238_W fD fE j smin h1 s0 s1 n k m x ≠ 0) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  refine (gsm_pz hp hp1 (s238_W fD fE j smin h1 s0 s1 n k m)).trans ?_
  refine mul_le_mul_of_nonneg_right (ex_mono hp hp1 fun x => ?_) (pr_nonneg hp hp1 _)
  exact pow_le_pow_left₀ (s238_W_nonneg x) (s238_W_le_Y x) 2

/-- The first moment of `W`. -/
lemma s238_ex_W_ge {c : ℝ}
    (h : ∀ ω ∈ s062Cfg n (s235_sz k m), c ≤ pr (1 / 2) (s238_Good fD fE j smin h1 s0 s1 ω)) :
    ((s062Cfg n (s235_sz k m)).card : ℝ) * c ≤
      ex (1 / 2) (s238_W fD fE j smin h1 s0 s1 n k m) := by
  unfold s238_W
  rw [gsm_ex_W, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun ω hω => by rw [one_mul]; exact h ω hω

end count

end Modal.S238
