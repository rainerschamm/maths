import Maths.Random.S186Pair
import Maths.Random.S187CDefs

/-!
# S187D, part 1: Theorem 186 with the tiny cluster of a source (definitions)

Theorem 187 (monograph chapter 6, `\stno{187}`, the book's Theorem 6.60) for a tiny-hosted point
`t` with a source `Y`, over Theorem 186 (one chosen cluster). The configurations are those of
the scheme with one choice `ch` (`Fin (m + 1)` clusters: the frame points and `Q`) together with
the cluster `P_t` of `t`, the last index of `Fin (m + 1 + 1)`. The old clusters are
`s187cRes ω` (`ω a.castSucc`).

The event `G⁺_ω` (`s187dG`) is the `GenSM` specification `s187dSpec`:
* forbidden arrows `s187dA`: those of the scheme on the old clusters (`s186gA` of `s187cRes ω`),
  `P_t × P_Y`, and `P_t × P_t` if `t` has no loop (`lp = false`);
* the requirements of the scheme ((R2) for every frame point, (R3) for every point with a
  `D`-child), with the old exempt sets and, for (R2) of `Y`, also `P_t` exempt (`s187dXO`);
* (R2) for `t` only for the points of the old clusters (and of `P_t` if `t` has a loop):
  every such point sends an arrow into `P_t` (`s187dTr`).
At a point outside all clusters the requirements are exactly those of the old specification
(`s187d_E_out`, `s187d_act_out`).
-/

namespace Modal.GenSM

open Finset Modal.Random Modal.S045

variable {m n : ℕ}

/-- The tiny cluster. -/
abbrev s187dP (ω : Fin (m + 1 + 1) → Finset (Fin n)) : Finset (Fin n) := ω (Fin.last (m + 1))

/-- The extra forbidden arrows: `P_t × P_Y`, and `P_t × P_t` if `t` has no loop. -/
def s187dE (Y : Fin m) (lp : Bool) (ω : Fin (m + 1 + 1) → Finset (Fin n)) :
    Finset (Fin n × Fin n) :=
  s187dP ω ×ˢ ω Y.castSucc.castSucc ∪ (if lp then ∅ else s187dP ω ×ˢ s187dP ω)

/-- **The forbidden arrows.** -/
def s187dA (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (ch : S186gScheme m) (Y : Fin m) (lp : Bool) (ω : Fin (m + 1 + 1) → Finset (Fin n)) :
    Finset (Fin n × Fin n) :=
  s186gA RF ch (s187cRes ω) ∪ s187dE Y lp ω

/-- The extra exempt set: `P_t` for (R2) of `Y`. -/
def s187dXO (Y : Fin m) (ω : Fin (m + 1 + 1) → Finset (Fin n)) (r : Fin m ⊕ Fin m) :
    Finset (Fin n) :=
  if r = .inl Y then s187dP ω else ∅

/-- The old requirements, with the extra exempt set. -/
def s187dOld (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (ch : S186gScheme m) (Y : Fin m) (ω : Fin (m + 1 + 1) → Finset (Fin n)) (r : Fin (m + m)) :
    Req n :=
  ⟨(s186gReq RF ch (s187cRes ω) (finSumFinEquiv.symm r)).out,
    (s186gReq RF ch (s187cRes ω) (finSumFinEquiv.symm r)).X,
    (s186gReq RF ch (s187cRes ω) (finSumFinEquiv.symm r)).O ∪
      s187dXO Y ω (finSumFinEquiv.symm r)⟩

/-- (R2) for `t`, only for the points of the old clusters (and of `P_t` if `t` has a loop). -/
def s187dTr (lp : Bool) (ω : Fin (m + 1 + 1) → Finset (Fin n)) : Req n :=
  ⟨true, s187dP ω, univ \ (if lp then s062U ω else s062U (s187cRes ω))⟩

/-- The requirements. -/
def s187dReq (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (ch : S186gScheme m) (Y : Fin m) (lp : Bool) (ω : Fin (m + 1 + 1) → Finset (Fin n)) :
    Fin (m + m + 1) → Req n :=
  Fin.lastCases (s187dTr lp ω) (s187dOld RF ch Y ω)

/-- **The specification of `G⁺_ω`.** -/
abbrev s187dSpec (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (ch : S186gScheme m) (Y : Fin m) (lp : Bool) (ω : Fin (m + 1 + 1) → Finset (Fin n)) :
    Spec n where
  U := s062U ω
  Pos := ∅
  Neg := s187dA RF ch Y lp ω
  R := m + m + 1
  req := s187dReq RF ch Y lp ω

/-- **The good event.** -/
def s187dG (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (ch : S186gScheme m) (Y : Fin m) (lp : Bool) (ω : Fin (m + 1 + 1) → Finset (Fin n))
    (x : Fin n × Fin n → Bool) : Prop :=
  (s187dSpec RF ch Y lp ω).Holds x

/-- **`W`**: the number of good configurations with sizes `k`. -/
noncomputable def s187dW (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (ch : S186gScheme m) (Y : Fin m) (lp : Bool) (k : Fin (m + 1 + 1) → ℕ)
    (x : Fin n × Fin n → Bool) : ℝ :=
  gsm_W (s062Cfg n k) (fun _ => 1) (s187dG RF ch Y lp) x

section basic

variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {ch : S186gScheme m}
variable {Y : Fin m} {lp : Bool}

@[simp] lemma s187d_req_last (ω : Fin (m + 1 + 1) → Finset (Fin n)) :
    s187dReq RF ch Y lp ω (Fin.last (m + m)) = s187dTr lp ω := by
  simp [s187dReq]

@[simp] lemma s187d_req_cs (ω : Fin (m + 1 + 1) → Finset (Fin n)) (r : Fin (m + m)) :
    s187dReq RF ch Y lp ω r.castSucc = s187dOld RF ch Y ω r := by
  simp [s187dReq]

lemma s187d_U_res (ω : Fin (m + 1 + 1) → Finset (Fin n)) :
    s062U (s187cRes ω) ⊆ s062U ω := fun v hv => by
  obtain ⟨a, ha⟩ := s062_mem_U.1 hv
  exact s062_sub_U ω _ ha

lemma s187d_P_U (ω : Fin (m + 1 + 1) → Finset (Fin n)) : s187dP ω ⊆ s062U ω :=
  s062_sub_U ω _

/-- `U = U_old ∪ P_t`. -/
lemma s187d_U_eq (ω : Fin (m + 1 + 1) → Finset (Fin n)) :
    s062U ω = s062U (s187cRes ω) ∪ s187dP ω := by
  ext v
  simp only [mem_union, s062_mem_U, s187cRes]
  constructor
  · rintro ⟨a, ha⟩
    induction a using Fin.lastCases with
    | last => exact Or.inr ha
    | cast a => exact Or.inl ⟨a, ha⟩
  · rintro (⟨a, ha⟩ | h)
    · exact ⟨_, ha⟩
    · exact ⟨_, h⟩

/-- The old clusters and `P_t` are disjoint. -/
lemma s187d_P_disj {k : Fin (m + 1 + 1) → ℕ} {ω : Fin (m + 1 + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) : Disjoint (s062U (s187cRes ω)) (s187dP ω) := by
  rw [Finset.disjoint_left]
  intro v hv hP
  obtain ⟨a, ha⟩ := s062_mem_U.1 hv
  exact Finset.disjoint_left.1 ((s062_mem_cfg.1 hω).2 _ _ (Fin.castSucc_ne_last a)) ha hP

lemma s187d_old_H (ω : Fin (m + 1 + 1) → Finset (Fin n)) (r : Fin (m + m)) (v : Fin n) :
    (s187dOld RF ch Y ω r).H v = ((s186gSpec RF ch (s187cRes ω)).req r).H v := rfl

lemma s187d_old_X (ω : Fin (m + 1 + 1) → Finset (Fin n)) (r : Fin (m + m)) :
    (s187dOld RF ch Y ω r).X = ((s186gSpec RF ch (s187cRes ω)).req r).X := rfl

lemma s187d_E_sub (ω : Fin (m + 1 + 1) → Finset (Fin n)) :
    s187dE Y lp ω ⊆ s062U ω ×ˢ s062U ω := by
  intro i hi
  unfold s187dE at hi
  rcases mem_union.1 hi with h | h
  · obtain ⟨h1, h2⟩ := mem_product.1 h
    exact mem_product.2 ⟨s187d_P_U ω h1, s062_sub_U ω _ h2⟩
  · split_ifs at h
    · exact absurd h (notMem_empty _)
    · obtain ⟨h1, h2⟩ := mem_product.1 h
      exact mem_product.2 ⟨s187d_P_U ω h1, s187d_P_U ω h2⟩

lemma s187d_valid (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (ch : S186gScheme m) (Y : Fin m) (lp : Bool) (ω : Fin (m + 1 + 1) → Finset (Fin n)) :
    (s187dSpec RF ch Y lp ω).Valid where
  pos_sub := empty_subset _
  neg_sub := by
    intro i hi
    rcases mem_union.1 hi with h | h
    · have := (s186g_valid RF ch (s187cRes ω)).neg_sub h
      obtain ⟨h1, h2⟩ := mem_product.1 this
      exact mem_product.2 ⟨s187d_U_res ω h1, s187d_U_res ω h2⟩
    · exact s187d_E_sub ω h
  X_sub r := by
    induction r using Fin.lastCases with
    | last => simp only [s187dSpec, s187d_req_last, s187dTr]; exact s187d_P_U ω
    | cast r =>
      simp only [s187dSpec, s187d_req_cs]
      rw [s187d_old_X]
      exact ((s186g_valid RF ch (s187cRes ω)).X_sub r).trans (s187d_U_res ω)
  disj := disjoint_empty_left _

end basic

/-! ## The facts of a good configuration -/

section good

variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {ch : S186gScheme m}
variable {Y : Fin m} {lp : Bool}

lemma s187d_neg {ω : Fin (m + 1 + 1) → Finset (Fin n)} {x : Fin n × Fin n → Bool}
    (h : s187dG RF ch Y lp ω x) {i : Fin n × Fin n} (hi : i ∈ s187dA RF ch Y lp ω) :
    x i = false := h.1.2 i hi

lemma s187d_negA {ω : Fin (m + 1 + 1) → Finset (Fin n)} {x : Fin n × Fin n → Bool}
    (h : s187dG RF ch Y lp ω x) {i : Fin n × Fin n} (hi : i ∈ s186gA RF ch (s187cRes ω)) :
    x i = false := s187d_neg h (mem_union_left _ hi)

lemma s187d_negPY {ω : Fin (m + 1 + 1) → Finset (Fin n)} {x : Fin n × Fin n → Bool}
    (h : s187dG RF ch Y lp ω x) {u v : Fin n} (hu : u ∈ s187dP ω)
    (hv : v ∈ ω Y.castSucc.castSucc) : x (u, v) = false :=
  s187d_neg h (mem_union_right _ (mem_union_left _ (mem_product.2 ⟨hu, hv⟩)))

lemma s187d_negPP {ω : Fin (m + 1 + 1) → Finset (Fin n)} {x : Fin n × Fin n → Bool}
    (h : s187dG RF ch Y lp ω x) (hl : lp = false) {u v : Fin n} (hu : u ∈ s187dP ω)
    (hv : v ∈ s187dP ω) : x (u, v) = false :=
  s187d_neg h (mem_union_right _ (mem_union_right _ (by
    rw [hl]; exact mem_product.2 ⟨hu, hv⟩)))

/-- The requirement `r` of a good configuration at a point where it applies. -/
lemma s187d_req {ω : Fin (m + 1 + 1) → Finset (Fin n)} {x : Fin n × Fin n → Bool}
    (h : s187dG RF ch Y lp ω x) (r : Fin (m + m + 1)) (u : Fin n)
    (hu : u ∉ (s187dReq RF ch Y lp ω r).O) :
    ∃ i ∈ (s187dReq RF ch Y lp ω r).H u, x i = true :=
  h.2 u r (mem_filter.2 ⟨mem_univ _, hu⟩)

/-- (R2) at an old frame point. -/
lemma s187d_R2 {ω : Fin (m + 1 + 1) → Finset (Fin n)} {x : Fin n × Fin n → Bool}
    (h : s187dG RF ch Y lp ω x) (a : Fin m) (u : Fin n)
    (hu : u ∉ s186gNin RF ch (s187cRes ω) a) (hY : a = Y → u ∉ s187dP ω) :
    ∃ w ∈ ω a.castSucc.castSucc, x (u, w) = true := by
  have hr := s187d_req h (finSumFinEquiv (.inl a)).castSucc u (by
    simp only [s187d_req_cs, s187dOld, Equiv.symm_apply_apply, s186gReq, mem_union, s187dXO]
    rintro (h1 | h2)
    · exact hu h1
    · split_ifs at h2 with he
      · exact hY (Sum.inl.inj he) h2
      · exact notMem_empty _ h2)
  simp only [s187d_req_cs, s187d_old_H] at hr
  simp only [s186gSpec, Equiv.symm_apply_apply, s186gReq, Req.H, ite_true, mem_product,
    mem_singleton] at hr
  obtain ⟨⟨a', b⟩, ⟨rfl, hb⟩, hx⟩ := hr
  exact ⟨b, hb, hx⟩

/-- (R3) at an old frame point with a `D`-child. -/
lemma s187d_R3 {ω : Fin (m + 1 + 1) → Finset (Fin n)} {x : Fin n × Fin n → Bool}
    (h : s187dG RF ch Y lp ω x) {a : Fin m} (ha : ch.sc.HasD a) (u : Fin n)
    (hu : u ∉ s186gNout RF ch (s187cRes ω) a) :
    ∃ w ∈ ω a.castSucc.castSucc, x (w, u) = true := by
  have hr := s187d_req h (finSumFinEquiv (.inr a)).castSucc u (by
    simp only [s187d_req_cs, s187dOld, Equiv.symm_apply_apply, s186gReq, ha, ite_true,
      mem_union, s187dXO, reduceCtorEq, ite_false]
    rintro (h1 | h2)
    · exact hu h1
    · exact notMem_empty _ h2)
  simp only [s187d_req_cs, s187d_old_H] at hr
  simp only [s186gSpec, Equiv.symm_apply_apply, s186gReq, Req.H, Bool.false_eq_true,
    ite_false, mem_product, mem_singleton] at hr
  obtain ⟨⟨b, a'⟩, ⟨hb, rfl⟩, hx⟩ := hr
  exact ⟨b, hb, hx⟩

/-- (R2) for `t` at the points of the old clusters. -/
lemma s187d_hit {ω : Fin (m + 1 + 1) → Finset (Fin n)} {x : Fin n × Fin n → Bool}
    (h : s187dG RF ch Y lp ω x) {u : Fin n} (hu : u ∈ s062U (s187cRes ω)) :
    ∃ w ∈ s187dP ω, x (u, w) = true := by
  have hr := s187d_req h (Fin.last (m + m)) u (by
    simp only [s187d_req_last, s187dTr, mem_sdiff, mem_univ, true_and, not_not]
    split_ifs
    · exact s187d_U_res ω hu
    · exact hu)
  simp only [s187d_req_last, s187dTr, Req.H, ite_true, mem_product, mem_singleton] at hr
  obtain ⟨⟨a', b⟩, ⟨rfl, hb⟩, hx⟩ := hr
  exact ⟨b, hb, hx⟩

/-- (R2) for `t` at the points of `P_t`, if `t` has a loop. -/
lemma s187d_loop {ω : Fin (m + 1 + 1) → Finset (Fin n)} {x : Fin n × Fin n → Bool}
    (h : s187dG RF ch Y lp ω x) (hl : lp = true) {u : Fin n} (hu : u ∈ s187dP ω) :
    ∃ w ∈ s187dP ω, x (u, w) = true := by
  have hr := s187d_req h (Fin.last (m + m)) u (by
    simp only [s187d_req_last, s187dTr, mem_sdiff, mem_univ, true_and, not_not, hl, ite_true]
    exact s187d_P_U ω hu)
  simp only [s187d_req_last, s187dTr, Req.H, ite_true, mem_product, mem_singleton] at hr
  obtain ⟨⟨a', b⟩, ⟨rfl, hb⟩, hx⟩ := hr
  exact ⟨b, hb, hx⟩

/-- The points that send no arrow into `P_a`: the old clusters `b ↛ a`, and `P_t` for `a = Y`. -/
lemma s187d_Z_iff {k : Fin (m + 1 + 1) → ℕ} {ω : Fin (m + 1 + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) {x : Fin n × Fin n → Bool} (hG : s187dG RF ch Y lp ω x)
    (a : Fin m) (u : Fin n) :
    (∀ v ∈ ω a.castSucc.castSucc, x (u, v) = false) ↔
      (∃ b, ¬ s186gRF RF ch (some b) (some a.castSucc) ∧ u ∈ s187cRes ω b) ∨
        (a = Y ∧ u ∈ s187dP ω) := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨w, hw, hx⟩ := s187d_R2 hG a u (fun hu => by
      obtain ⟨b, hb, hub⟩ := s186g_mem_Nin.1 hu
      exact hc.1 b hb hub) hc.2
    rw [h w hw] at hx; exact Bool.false_ne_true hx
  · rintro (⟨b, hb, hu⟩ | ⟨rfl, hu⟩) v hv
    · exact s187d_negA hG (s184_mem_A.2 ⟨b, a.castSucc, hb, hu, hv⟩)
    · exact s187d_negPY hG hu hv

/-- The points that receive no arrow from `P_a` (`a` with a `D`-child): the old clusters
`a ↛ b`. -/
lemma s187d_D_iff {k : Fin (m + 1 + 1) → ℕ} {ω : Fin (m + 1 + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) {x : Fin n × Fin n → Bool} (hG : s187dG RF ch Y lp ω x) {a : Fin m}
    (ha : ch.sc.HasD a) (u : Fin n) :
    (∀ v ∈ ω a.castSucc.castSucc, x (v, u) = false) ↔
      ∃ b, ¬ s186gRF RF ch (some a.castSucc) (some b) ∧ u ∈ s187cRes ω b := by
  constructor
  · intro h
    by_contra hc
    obtain ⟨w, hw, hx⟩ := s187d_R3 hG ha u (fun hu => hc (s186g_mem_Nout.1 hu))
    rw [h w hw] at hx; exact Bool.false_ne_true hx
  · rintro ⟨b, hb, hu⟩ v hv
    exact s187d_negA hG (s184_mem_A.2 ⟨a.castSucc, b, hb, hv, hu⟩)

end good

/-! ## Outside points -/

section out

variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {ch : S186gScheme m}
variable {Y : Fin m} {lp : Bool}

/-- At an outside point the active requirements are the old ones. -/
lemma s187d_act_out {ω : Fin (m + 1 + 1) → Finset (Fin n)} {v : Fin n} (hv : v ∉ s062U ω) :
    ((s187dSpec RF ch Y lp ω).act v : Finset (Fin (m + m + 1))) =
      (s186gAct ch).map Fin.castSuccEmb := by
  have hvP : v ∉ s187dP ω := fun h => hv (s187d_P_U ω h)
  have hvo : v ∉ s062U (s187cRes ω) := fun h => hv (s187d_U_res ω h)
  have hold := s186g_act_out (RF := RF) (ch := ch) hvo
  refine Finset.ext fun r => ?_
  rw [Finset.mem_map]
  induction r using Fin.lastCases with
  | last =>
    constructor
    · intro h
      exfalso
      apply (Finset.mem_filter.1 h).2
      show v ∈ (s187dReq RF ch Y lp ω (Fin.last (m + m))).O
      simp only [s187d_req_last, s187dTr, mem_sdiff, mem_univ, true_and]
      split_ifs
      · exact hv
      · exact hvo
    · rintro ⟨r, -, hr⟩; exact absurd hr (Fin.castSucc_ne_last r)
  | cast r =>
    constructor
    · intro h
      refine ⟨r, ?_, rfl⟩
      rw [← hold]
      refine Finset.mem_filter.2 ⟨mem_univ _, fun h' => (Finset.mem_filter.1 h).2 ?_⟩
      show v ∈ (s187dReq RF ch Y lp ω r.castSucc).O
      rw [s187d_req_cs]
      exact mem_union_left _ h'
    · rintro ⟨r', h', e⟩
      simp only [Fin.castSuccEmb_apply, Fin.castSucc_inj] at e
      subst e
      rw [← hold] at h'
      refine Finset.mem_filter.2 ⟨mem_univ _, ?_⟩
      show v ∉ (s187dReq RF ch Y lp ω r'.castSucc).O
      rw [s187d_req_cs]
      intro h2
      rcases mem_union.1 h2 with h3 | h3
      · exact (Finset.mem_filter.1 h').2 h3
      · unfold s187dXO at h3
        split_ifs at h3
        · exact hvP h3
        · exact notMem_empty _ h3

/-- At an outside point the requirements are the old ones. -/
lemma s187d_E_out {ω : Fin (m + 1 + 1) → Finset (Fin n)} {v : Fin n} (hv : v ∉ s062U ω) :
    (s187dSpec RF ch Y lp ω).E v = (s186gSpec RF ch (s187cRes ω)).E v := by
  have hvo : v ∉ s062U (s187cRes ω) := fun h => hv (s187d_U_res ω h)
  funext x
  apply propext
  unfold Spec.E
  rw [s187d_act_out hv, s186g_act_out hvo]
  constructor
  · intro h (r : Fin (m + m)) hr
    have := h r.castSucc (Finset.mem_map.2 ⟨r, hr, rfl⟩)
    simp only [s187dSpec, s187d_req_cs] at this
    exact this
  · intro h r' hr'
    obtain ⟨(r : Fin (m + m)), hr, rfl⟩ := Finset.mem_map.1 hr'
    simp only [s187dSpec, Fin.castSuccEmb_apply, s187d_req_cs]
    exact h r hr

/-- At an outside point: `Pr(E_v) = e₀`. -/
theorem s187d_pr_E {p : ℝ} {k : Fin (m + 1 + 1) → ℕ} {ω : Fin (m + 1 + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) {v : Fin n} (hv : v ∉ s062U ω) :
    pr p ((s187dSpec RF ch Y lp ω).E v) =
      s186gE ch (1 - p) (fun a => k a.castSucc) := by
  rw [s187d_E_out hv]
  exact s186g_pr_E (s187c_res_mem hω) (fun h => hv (s187d_U_res ω h))

/-- The excess of an outside point of a pair, as the old one. -/
lemma s187d_delta_out {ω ω' : Fin (m + 1 + 1) → Finset (Fin n)} {v : Fin n}
    (hv : v ∉ s062U ω) (hv' : v ∉ s062U ω') (f : Finset (Fin n × Fin n) → ℝ) :
    ∑ r ∈ (s187dSpec RF ch Y lp ω).act v, ∑ r' ∈ (s187dSpec RF ch Y lp ω').act v,
        f (((s187dSpec RF ch Y lp ω).req r).H v ∪ ((s187dSpec RF ch Y lp ω').req r').H v) =
      ∑ r ∈ s186gAct ch, ∑ r' ∈ s186gAct ch,
        f (((s186gSpec RF ch (s187cRes ω)).req r).H v ∪
          ((s186gSpec RF ch (s187cRes ω')).req r').H v) := by
  rw [s187d_act_out hv, Finset.sum_map]
  refine Finset.sum_congr rfl fun (r : Fin (m + m)) _ => ?_
  rw [s187d_act_out hv', Finset.sum_map]
  refine Finset.sum_congr rfl fun (r' : Fin (m + m)) _ => ?_
  simp only [Fin.castSuccEmb_apply, s187d_req_cs]
  rfl

end out

end Modal.GenSM
