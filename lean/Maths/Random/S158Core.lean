import Maths.Random.S158Spec
import Maths.Statements.S156

/-!
# S158, part 2: the cores, their event, the shared forbidden arrows and the partition

A core is `ω = (S, C, R)` (`ω 0, ω 1, ω 2`) of sizes `(k, c, s)`, with the forbidden arrows
`S×S ∪ C×S ∪ C×R` (`s120Forb s156P`, the forbidden pairs of Lemma 156). The event `G_ω`
(`s158G`) is the book's: (f) no forbidden arrow; (d0) every point outside `S ∪ C` sends an arrow
into `S`; (d1) every point sends an arrow into `C`; (m) every point outside the core receives an
arrow from `C`. It is written in the form of `S062Req` (`s158rq`, `s158J`). The good event of a
core (`s158Good`) is `G_ω ∧ Q_ω`, `Q_ω` the existence of a completion (`s158Q`).

* `s158_valid`: the properties `S062Data.Valid` (the seed determines the core: `C = cls(S)`, `R`
  the points outside `S ∪ C` without an arrow from `C`).
* `s158_Lam`: `64 |A ∩ A'| ≤ 63 M |U ∩ U'|` for `4|S ∩ S'| ≤ 3M`, `|S|, |C| ≤ M`, `|U| ≤ 4M`
  (Lemma 156, both alternatives).
* `s158_map`: a core with `G_ω`, a completion with `H⁻_τ ∧ K_τ`, and a point outside the clusters
  seen by every point give a partition of class 16121695 (Lemma 38).
-/

namespace Modal.Random

open Finset Modal.S045 Modal.GenSM

variable {n : ℕ}

/-- The requirements: into `S`, into `C`, from `C`. -/
def s158rq : Fin 3 → Fin 3 × Bool := ![(0, true), (1, true), (1, false)]

lemma s158_rq_inj : Function.Injective s158rq := by decide

/-- The requirement slots: into `S` for the points outside `S ∪ C`, into `C` for all points,
from `C` for the points outside the core. -/
def s158J (ω : Fin 3 → Finset (Fin n)) : Finset (Fin n × Fin 3) :=
  univ.filter fun ur => (ur.2 = 0 → ur.1 ∉ ω 0 ∪ ω 1) ∧ (ur.2 = 2 → ur.1 ∉ s062U ω)

/-- `G_ω`. -/
def s158G (ω : Fin 3 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ s120Forb s156P ω, x i = false) ∧
    ∀ ur ∈ s158J ω, ∃ i ∈ s062H s158rq ω ur.1 ur.2, x i = true

/-- The good event of a core: `G_ω ∧ Q_ω`. -/
def s158Good (y a m : ℕ) (ω : Fin 3 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  s158G ω x ∧ s158Q (ω 0) (ω 1) (ω 2) y a m x

/-- The data. -/
def s158D (n k c s y a m : ℕ) : S062Data n 3 3 where
  s := ![k, c, s]
  a0 := 0
  rq := s158rq
  A := s120Forb s156P
  Good := s158Good y a m

/-- The data with the event `G_ω` only. -/
def s158DG (n k c s : ℕ) : S062Data n 3 3 where
  s := ![k, c, s]
  a0 := 0
  rq := s158rq
  A := s120Forb s156P
  Good := s158G

/-! ## Unfolding -/

section Unfold

variable {ω : Fin 3 → Finset (Fin n)} {x : Fin n × Fin n → Bool}

lemma s158_mem_A {u v : Fin n} : (u, v) ∈ s120Forb s156P ω ↔
    (u ∈ ω 0 ∧ v ∈ ω 0) ∨ (u ∈ ω 1 ∧ v ∈ ω 0) ∨ (u ∈ ω 1 ∧ v ∈ ω 2) := by
  simp only [s120Forb, s156P, mem_biUnion, mem_univ, true_and, mem_product]
  constructor
  · rintro ⟨e, he⟩
    fin_cases e <;> simp_all
  · rintro (h | h | h)
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
    · exact ⟨2, by simpa using h⟩

lemma s158_A_sub : s120Forb s156P ω ⊆ s062U ω ×ˢ s062U ω := by
  rintro ⟨u, v⟩ h
  rw [mem_product]
  rcases s158_mem_A.1 h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨s062_sub_U ω 0 a, s062_sub_U ω 0 b⟩
  · exact ⟨s062_sub_U ω 1 a, s062_sub_U ω 0 b⟩
  · exact ⟨s062_sub_U ω 1 a, s062_sub_U ω 2 b⟩

lemma s158_H0 (v : Fin n) : s062H s158rq ω v 0 = {v} ×ˢ ω 0 := rfl
lemma s158_H1 (v : Fin n) : s062H s158rq ω v 1 = {v} ×ˢ ω 1 := rfl
lemma s158_H2 (v : Fin n) : s062H s158rq ω v 2 = ω 1 ×ˢ {v} := rfl

lemma s158_ex_out (v : Fin n) (X : Finset (Fin n)) :
    (∃ i ∈ ({v} ×ˢ X : Finset (Fin n × Fin n)), x i = true) ↔ s055Sees x v X := by
  constructor
  · rintro ⟨⟨a, b⟩, hi, hx⟩
    simp only [mem_product, mem_singleton] at hi
    obtain ⟨rfl, hb⟩ := hi
    exact ⟨b, hb, hx⟩
  · rintro ⟨w, hw, hx⟩
    exact ⟨(v, w), by simp [hw], hx⟩

lemma s158_ex_in (v : Fin n) (X : Finset (Fin n)) :
    (∃ i ∈ (X ×ˢ {v} : Finset (Fin n × Fin n)), x i = true) ↔ ∃ w ∈ X, x (w, v) = true := by
  constructor
  · rintro ⟨⟨a, b⟩, hi, hx⟩
    simp only [mem_product, mem_singleton] at hi
    obtain ⟨ha, rfl⟩ := hi
    exact ⟨a, ha, hx⟩
  · rintro ⟨w, hw, hx⟩
    exact ⟨(w, v), by simp [hw], hx⟩

/-- `G_ω`, unfolded. -/
lemma s158_G_iff : s158G ω x ↔ (∀ u v, (u, v) ∈ s120Forb s156P ω → x (u, v) = false) ∧
    (∀ v, v ∉ ω 0 ∪ ω 1 → s055Sees x v (ω 0)) ∧ (∀ v, s055Sees x v (ω 1)) ∧
    (∀ v, v ∉ s062U ω → ∃ w ∈ ω 1, x (w, v) = true) := by
  constructor
  · rintro ⟨hA, hJ⟩
    refine ⟨fun u v h => hA _ h, fun v hv => ?_, fun v => ?_, fun v hv => ?_⟩
    · have := hJ (v, 0) (by
        simp only [s158J, mem_filter, mem_univ, true_and]
        exact ⟨fun _ => hv, fun h => absurd h (by decide)⟩)
      rwa [s158_H0, s158_ex_out] at this
    · have := hJ (v, 1) (by
        simp only [s158J, mem_filter, mem_univ, true_and]
        exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩)
      rwa [s158_H1, s158_ex_out] at this
    · have := hJ (v, 2) (by
        simp only [s158J, mem_filter, mem_univ, true_and]
        exact ⟨fun h => absurd h (by decide), fun _ => hv⟩)
      rwa [s158_H2, s158_ex_in] at this
  · rintro ⟨hA, h0, h1, h2⟩
    refine ⟨fun i hi => hA i.1 i.2 hi, fun ⟨v, r⟩ hr => ?_⟩
    simp only [s158J, mem_filter, mem_univ, true_and] at hr
    fin_cases r
    · show ∃ i ∈ s062H s158rq ω v 0, x i = true
      rw [s158_H0, s158_ex_out]
      exact h0 v (hr.1 rfl)
    · show ∃ i ∈ s062H s158rq ω v 1, x i = true
      rw [s158_H1, s158_ex_out]
      exact h1 v
    · show ∃ i ∈ s062H s158rq ω v 2, x i = true
      rw [s158_H2, s158_ex_in]
      exact h2 v (hr.2 rfl)

end Unfold

/-! ## Validity -/

lemma s158_cfg {k c s : ℕ} {ω : Fin 3 → Finset (Fin n)} (hω : ω ∈ s062Cfg n ![k, c, s]) :
    (ω 0).card = k ∧ (ω 1).card = c ∧ (ω 2).card = s ∧ Disjoint (ω 0) (ω 1) ∧
      Disjoint (ω 0) (ω 2) ∧ Disjoint (ω 1) (ω 2) := by
  obtain ⟨h1, h2⟩ := s062_mem_cfg.1 hω
  exact ⟨h1 0, h1 1, h1 2, h2 0 1 (by decide), h2 0 2 (by decide), h2 1 2 (by decide)⟩

/-- On `G_ω`, the seed determines the class and the region. -/
lemma s158_det {k c s : ℕ} {ω : Fin 3 → Finset (Fin n)} (hω : ω ∈ s062Cfg n ![k, c, s])
    {x : Fin n × Fin n → Bool} (hG : s158G ω x) :
    ω 1 = s055cls x (ω 0) ∧
      ω 2 = univ.filter fun v => v ∉ ω 0 ∧ v ∉ ω 1 ∧ ∀ w ∈ ω 1, x (w, v) = false := by
  obtain ⟨-, -, -, d01, d02, d12⟩ := s158_cfg hω
  obtain ⟨hA, h0, -, h2⟩ := s158_G_iff.1 hG
  constructor
  · ext v
    rw [s055_mem_cls, s055_mem_Z]
    constructor
    · intro hv
      exact ⟨fun w hw => hA _ _ (s158_mem_A.2 (Or.inr (Or.inl ⟨hv, hw⟩))),
        fun h => Finset.disjoint_left.1 d01 h hv⟩
    · rintro ⟨hno, hvS⟩
      by_contra hvC
      obtain ⟨w, hw, hx⟩ := h0 v (by simp [hvS, hvC])
      rw [hno w hw] at hx; exact Bool.false_ne_true hx
  · ext v
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hv
      exact ⟨fun h => Finset.disjoint_left.1 d02 h hv, fun h => Finset.disjoint_left.1 d12 h hv,
        fun w hw => hA _ _ (s158_mem_A.2 (Or.inr (Or.inr ⟨hw, hv⟩)))⟩
    · rintro ⟨hvS, hvC, hno⟩
      by_contra hvR
      have hU : v ∉ s062U ω := fun h => by
        rcases s062_mem_U3.1 h with h | h | h
        · exact hvS h
        · exact hvC h
        · exact hvR h
      obtain ⟨w, hw, hx⟩ := h2 v hU
      rw [hno w hw] at hx; exact Bool.false_ne_true hx

/-- **Validity** of the data (for `s184_present_half`). -/
theorem s158_valid (n k c s y a m : ℕ) : (s158D n k c s y a m).Valid where
  rq_inj := s158_rq_inj
  A_sub := fun ω _ => s158_A_sub
  ind_sub := fun ω _ ⟨u, v⟩ h => by
    rw [mem_product] at h
    exact s158_mem_A.2 (Or.inl h)
  good_A := fun ω _ x hg i hi => hg.1.1 i hi
  good_E := by
    intro ω _ x hg v hv r
    obtain ⟨-, h0, h1, h2⟩ := s158_G_iff.1 hg.1
    have hv01 : v ∉ ω 0 ∪ ω 1 := fun h => hv (by
      rcases mem_union.1 h with h | h
      · exact s062_sub_U ω 0 h
      · exact s062_sub_U ω 1 h)
    fin_cases r
    · show ∃ i ∈ s062H s158rq ω v 0, x i = true
      rw [s158_H0, s158_ex_out]; exact h0 v hv01
    · show ∃ i ∈ s062H s158rq ω v 1, x i = true
      rw [s158_H1, s158_ex_out]; exact h1 v
    · show ∃ i ∈ s062H s158rq ω v 2, x i = true
      rw [s158_H2, s158_ex_in]; exact h2 v hv
  uniq := by
    intro ω hω ω' hω' x hg hg' h0
    have e := s158_det hω hg.1
    have e' := s158_det hω' hg'.1
    change ω 0 = ω' 0 at h0
    have e1 : ω 1 = ω' 1 := by rw [e.1, e'.1, h0]
    have e2 : ω 2 = ω' 2 := by rw [e.2, e'.2, h0, e1]
    funext j
    fin_cases j
    · exact h0
    · exact e1
    · exact e2
  close := by
    intro ω hω u hu w hw
    obtain ⟨-, -, -, d01, -, -⟩ := s158_cfg hω
    refine ⟨fun hU => ⟨fun h => hU (mem_product.1 (s158_A_sub h)).1,
      fun h => hU (mem_product.1 (s158_A_sub h)).2⟩, Or.inr fun h => ?_⟩
    rcases s158_mem_A.1 h with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact hu h
    · exact Finset.disjoint_left.1 d01 hw h
    · exact Finset.disjoint_left.1 d01 hw h

/-! ## The shared forbidden arrows -/

/-- **Lemma 156, as used**: `64 |A ∩ A'| ≤ 63 M |U ∩ U'|`. -/
theorem s158_Lam {k c s M : ℕ} {ω ω' : Fin 3 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n ![k, c, s]) (hω' : ω' ∈ s062Cfg n ![k, c, s]) (hk : k ≤ M)
    (hc : c ≤ M) (ht : k + c + s ≤ 4 * M) (hi : 4 * (ω 0 ∩ ω' 0).card ≤ 3 * M) :
    64 * (s120Forb s156P ω ∩ s120Forb s156P ω').card ≤
      63 * M * (s062U ω ∩ s062U ω').card := by
  have hd : s120Disj ω := fun i j h => (s062_mem_cfg.1 hω).2 i j h
  have hd' : s120Disj ω' := fun i j h => (s062_mem_cfg.1 hω').2 i j h
  obtain ⟨c0, c1, c2, -, -, -⟩ := s158_cfg hω
  obtain ⟨c0', c1', -, -, -, -⟩ := s158_cfg hω'
  have hL := s156_lemma156 hd hd' (M := M) (by omega) (by omega) (by omega) (by omega) hi
  rw [s120_tot_eq hd hd'] at hL
  have hh : (s062U ω ∩ s062U ω').card ≤ 4 * M := by
    calc (s062U ω ∩ s062U ω').card ≤ (s062U ω).card := card_le_card inter_subset_left
      _ = k + c + s := by
          rw [s062_card_U hω]; simp [Fin.sum_univ_three]
      _ ≤ 4 * M := ht
  change 14 * _ ≤ M * (s062U ω ∩ s062U ω').card ∨ 16 * _ + M ^ 2 ≤
    16 * M * (s062U ω ∩ s062U ω').card at hL
  set Λ := (s120Forb s156P ω ∩ s120Forb s156P ω').card
  set h := (s062U ω ∩ s062U ω').card
  rcases hL with hL | hL
  · nlinarith
  · have : M * h ≤ 4 * M * M := by nlinarith
    nlinarith

/-! ## The partition -/

/-- The frame of class 16121695 and its absent arrows (`y₂ → y₁`, `y₂ → y₃`, `y₄ → y₃`,
`y₄ → y₅`, `y₅ → y₅`). -/
lemma s158_frame_iff (a b : Option (Fin 5)) :
    s017codeFrame 5 16121695 a b ↔ ¬ ((a = some 1 ∧ b = some 0) ∨ (a = some 1 ∧ b = some 2) ∨
      (a = some 3 ∧ b = some 2) ∨ (a = some 3 ∧ b = some 4) ∨ (a = some 4 ∧ b = some 4)) := by
  revert a b
  decide

section Holds

variable {C O T B V : Finset (Fin n)} {x : Fin n × Fin n → Bool}

lemma s158_act (v : Fin n) (r : Fin 4) :
    r ∈ (s158σ C O T B V).act v ↔ v ∉ (s158req C O T B V r).O := by
  show r ∈ (univ : Finset (Fin 4)).filter (fun r => v ∉ (s158req C O T B V r).O) ↔ _
  simp

lemma s158_req_out {r : Fin 4} (h : (s158req C O T B V r).out = true)
    (hx : (s158σ C O T B V).Holds x) {v : Fin n} (hv : v ∉ (s158req C O T B V r).O) :
    s055Sees x v (s158req C O T B V r).X := by
  obtain ⟨⟨w1, w2⟩, hw, hx'⟩ := hx.2 v r ((s158_act v r).2 hv)
  change (w1, w2) ∈ (s158req C O T B V r).H v at hw
  simp only [Req.H, h, ite_true, mem_product, mem_singleton] at hw
  obtain ⟨rfl, hw2⟩ := hw
  exact ⟨w2, hw2, hx'⟩

/-- (h1): every point outside `C ∪ B` sends an arrow into `T`. -/
lemma s158_h1 (hx : (s158σ C O T B V).Holds x) {v : Fin n} (hv : v ∉ C ∪ B) :
    s055Sees x v T := s158_req_out (r := 0) rfl hx hv

/-- (h2): every point outside `C` sends an arrow into `B`. -/
lemma s158_h2 (hx : (s158σ C O T B V).Holds x) {v : Fin n} (hv : v ∉ C) :
    s055Sees x v B := s158_req_out (r := 1) rfl hx hv

/-- (h4): every point outside `B ∪ C` sends an arrow into `V`. -/
lemma s158_h4 (hx : (s158σ C O T B V).Holds x) {v : Fin n} (hv : v ∉ B ∪ C) :
    s055Sees x v V := s158_req_out (r := 3) rfl hx hv

/-- The absent arrows `B → T ∪ V`. -/
lemma s158_neg (hx : (s158σ C O T B V).Holds x) {u v : Fin n} (hu : u ∈ B)
    (hv : v ∈ T ∨ v ∈ V) : x (u, v) = false :=
  hx.1.2 (u, v) (by
    simp only [s158σ, mem_union, mem_product]
    rcases hv with hv | hv
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩)

end Holds

/-- **A good core, a completion and a central point give a partition** of class 16121695
(Lemma 38), with the clusters `V, B, T, C, S` of `y₁, …, y₅`. -/
theorem s158_map {k c s y a m : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c) (hy : 1 ≤ y) (ha : 1 ≤ a)
    (hm : 1 ≤ m) {x : Fin n × Fin n → Bool} {ω : Fin 3 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n ![k, c, s]) (hG : s158G ω x)
    {T B V : Finset (Fin n)} (hτ : (T, B, V) ∈ s158Comp (ω 2) (s158O (ω 0) (ω 1) (ω 2)) y a m)
    (hH : (s158σ (ω 1) (s158O (ω 0) (ω 1) (ω 2)) T B V).Holds x)
    (hK : s158K (ω 1) B V x)
    (hEv : ∀ u, ∃ w, x (u, w) = true ∧ w ∉ ω 0 ∪ ω 1 ∪ T ∪ B ∪ V) :
    Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) (s017codeFrame 5 16121695) := by
  classical
  obtain ⟨c0, c1, -, d01, d02, d12⟩ := s158_cfg hω
  obtain ⟨hA, h0, h1, -⟩ := s158_G_iff.1 hG
  set S := ω 0
  set C := ω 1
  set R := ω 2
  set O := s158O S C R
  simp only [s158Comp, mem_filter, mem_product, mem_powersetCard] at hτ
  obtain ⟨⟨⟨hTR, hTy⟩, ⟨hBO, hBa⟩, ⟨hVO, hVm⟩⟩, dBV⟩ := hτ
  have mO : ∀ v, v ∈ O ↔ v ∉ S ∧ v ∉ C ∧ v ∉ R := fun v => by
    simp [O, s158O, not_or, and_assoc]
  have hBo : ∀ v ∈ B, v ∉ S ∧ v ∉ C ∧ v ∉ R := fun v h => (mO v).1 (hBO h)
  have hVo : ∀ v ∈ V, v ∉ S ∧ v ∉ C ∧ v ∉ R := fun v h => (mO v).1 (hVO h)
  have dj : ∀ (P Q : Finset (Fin n)), (∀ v ∈ P, v ∉ Q) → Disjoint P Q :=
    fun P Q h => Finset.disjoint_left.2 h
  set X : Fin 5 → Finset (Fin n) := ![V, B, T, C, S] with hXdef
  have dVB : Disjoint V B := dBV.symm
  have dVT : Disjoint V T := dj _ _ fun v h ht => (hVo v h).2.2 (hTR ht)
  have dVC : Disjoint V C := dj _ _ fun v h => (hVo v h).2.1
  have dVS : Disjoint V S := dj _ _ fun v h => (hVo v h).1
  have dBT : Disjoint B T := dj _ _ fun v h ht => (hBo v h).2.2 (hTR ht)
  have dBC : Disjoint B C := dj _ _ fun v h => (hBo v h).2.1
  have dBS : Disjoint B S := dj _ _ fun v h => (hBo v h).1
  have dTC : Disjoint T C := dj _ _ fun v h hc => Finset.disjoint_left.1 d12 hc (hTR h)
  have dTS : Disjoint T S := dj _ _ fun v h hs => Finset.disjoint_left.1 d02 hs (hTR h)
  have dCS : Disjoint C S := d01.symm
  have hX : ∀ i j, i ≠ j → Disjoint (X i) (X j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;>
      simp only [hXdef, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val] <;>
      first
      | exact dVB | exact dVT | exact dVC | exact dVS | exact dBT | exact dBC | exact dBS
      | exact dTC | exact dTS | exact dCS | exact dVB.symm | exact dVT.symm | exact dVC.symm
      | exact dVS.symm | exact dBT.symm | exact dBC.symm | exact dBS.symm | exact dTC.symm
      | exact dTS.symm | exact dCS.symm
  have hmem : ∀ u (i : Fin 5), s059toF X u = some i ↔ u ∈ X i := fun u i =>
    s059toF_eq_some hX u i
  have hne : ∀ i, (X i).Nonempty := by
    intro i
    fin_cases i
    · rw [← Finset.card_pos]; show 0 < V.card; omega
    · rw [← Finset.card_pos]; show 0 < B.card; omega
    · rw [← Finset.card_pos]; show 0 < T.card; omega
    · rw [← Finset.card_pos]; show 0 < C.card; omega
    · rw [← Finset.card_pos]; show 0 < S.card; omega
  have hout : ∀ w, w ∉ S ∪ C ∪ T ∪ B ∪ V → ∀ i, w ∉ X i := by
    intro w hw i hi
    simp only [mem_union, not_or] at hw
    fin_cases i
    · exact hw.2 hi
    · exact hw.1.2 hi
    · exact hw.1.1.2 hi
    · exact hw.1.1.1.2 hi
    · exact hw.1.1.1.1 hi
  have hA' : ∀ u v, (u ∈ S ∧ v ∈ S) ∨ (u ∈ C ∧ v ∈ S) ∨ (u ∈ C ∧ v ∈ R) → x (u, v) = false :=
    fun u v h => hA u v (s158_mem_A.2 h)
  obtain ⟨u0, -⟩ := hne 0
  refine s059_mapsOnto_toF (s017codeFrame 5 16121695) x X hX hne ?_ ?_ ?_
  · obtain ⟨w, -, hw⟩ := hEv u0
    exact ⟨w, hout w hw⟩
  · -- no arrow where the frame has none
    intro u v hno
    rw [s158_frame_iff, not_not] at hno
    rcases hno with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact s158_neg hH ((hmem u 1).1 h1) (Or.inr ((hmem v 0).1 h2))
    · exact s158_neg hH ((hmem u 1).1 h1) (Or.inl ((hmem v 2).1 h2))
    · exact hA' u v (Or.inr (Or.inr ⟨(hmem u 3).1 h1, hTR ((hmem v 2).1 h2)⟩))
    · exact hA' u v (Or.inr (Or.inl ⟨(hmem u 3).1 h1, (hmem v 4).1 h2⟩))
    · exact hA' u v (Or.inl ⟨(hmem u 4).1 h1, (hmem v 4).1 h2⟩)
  · -- arrows into every cluster that the frame asks for
    intro u t ht
    have sees : ∀ (i : Fin 5), s055Sees x u (X i) → ∃ v, s059toF X v = some i ∧ x (u, v) = true :=
      fun i ⟨w, hw, hx⟩ => ⟨w, (hmem w i).2 hw, hx⟩
    have nm : ∀ (i : Fin 5), ¬ s059toF X u = some i → u ∉ X i := fun i h hu =>
      h ((hmem u i).2 hu)
    rw [s158_frame_iff] at ht
    rcases t with _ | j
    · obtain ⟨w, hx, hw⟩ := hEv u
      exact ⟨w, s059toF_none (hout w hw), hx⟩
    · fin_cases j
      · -- into `V`: `u ∉ B`
        have hb := nm 1 fun h => ht (Or.inl ⟨h, rfl⟩)
        refine sees 0 ?_
        by_cases hu : u ∈ C
        · exact (hK u hu).2
        · exact s158_h4 hH (by rw [mem_union, not_or]; exact ⟨hb, hu⟩)
      · -- into `B`
        refine sees 1 ?_
        by_cases hu : u ∈ C
        · exact (hK u hu).1
        · exact s158_h2 hH hu
      · -- into `T`: `u ∉ B`, `u ∉ C`
        have hb := nm 1 fun h => ht (Or.inr (Or.inl ⟨h, rfl⟩))
        have hc' := nm 3 fun h => ht (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))
        exact sees 2 (s158_h1 hH (by rw [mem_union, not_or]; exact ⟨hc', hb⟩))
      · exact sees 3 (h1 u)
      · -- into `S`: `u ∉ C`, `u ∉ S`
        have hc' := nm 3 fun h => ht (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))))
        have hs := nm 4 fun h => ht (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, rfl⟩))))
        exact sees 4 (h0 u (by rw [mem_union, not_or]; exact ⟨hs, hc'⟩))

end Modal.Random
