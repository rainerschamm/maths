import Maths.Random.S071Prob

/-!
# S70, part 1: the structure of a partition and the union bound

Monograph, chapter 4, Theorem `thm:cut-off-chain` (statement file `070-cut-off-chain.md`), at
`p = 1/2`.

`ℱ` has distinct points `s, c, y` with `N_s = {s, c}` (the points without an arrow to `s`; so
`s` has no loop), `N_c = {y}`, and `s ↛ y` or `c ↛ y` (`S070Hyp`). In an `ℱ`-partition with
fibres `S, C, Y` of `s, c, y` (`s070_structure`): `S` is independent with class
`Z(S) \ S = C`, `Y = Z(C)` (the points without an arrow into `C`), and the arrows into `Y` follow
the cut: if `s ↛ y`, no arrow from `S` into `Y` and the pattern of `c → y` from `C`; otherwise
(`c ↛ y`) no arrow from `C` into `Y` and the pattern of `s → y` from `S`.

For a triple of disjoint sets with sizes `k, c, y ≥ 1` the probability is at most (`s070_pr_ev`)
`2^{-k²} 2^{-kc} (1-2^{-k})^{n-k-c} · 2^{-cy} (1-2^{-c})^{n-y} · W(k,c,y)`,
`W = 2^{-ky} (1-2^{-y})^c + 2^{-cy} (1-2^{-y})^k` (both cases of the cut added), by independence
of the arrows ending in `S`, in `C` and in `Y`. The union bound gives the triple sum
`s070Sum n = ∑_k C(n,k) ∑_c C(n-k,c) ∑_y C(n-k-c,y) g(k,c,y)` (`s070_prob_le`).

Verified 15 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-- The hypotheses of Theorem 70: distinct points `s, c, y` with `N_s = {s, c}`, `N_c = {y}`
(`N_v` = the points without an arrow to `v`), and `s ↛ y` or `c ↛ y`. -/
structure S070Hyp {X : Type*} (RF : X → X → Prop) (s c y : X) : Prop where
  hsc : s ≠ c
  hsy : s ≠ y
  hcy : c ≠ y
  hNs : ∀ t, ¬ RF t s ↔ (t = s ∨ t = c)
  hNc : ∀ t, ¬ RF t c ↔ t = y
  hcut : ¬ RF s y ∨ ¬ RF c y

/-- The cut: no arrow from `S` into `Y` and the pattern of `c → y` (`P₁`) from `C`, or no arrow
from `C` into `Y` and the pattern of `s → y` (`P₂`) from `S`. -/
def s070Cut (P1 P2 : Prop) (S C Y : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (s071No S Y x ∧ s071Pat P1 C Y x) ∨ (s071No C Y x ∧ s071Pat P2 S Y x)

/-- The event for a triple `(S, C, Y)`. -/
def s070Ev (P1 P2 : Prop) (S C Y : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (Disjoint C S ∧ Disjoint Y S ∧ Disjoint Y C) ∧
    S.Nonempty ∧ C.Nonempty ∧ Y.Nonempty ∧ (s055Ind S x ∧ s055cls x S = C) ∧
    (∀ u, u ∈ Y ↔ s200N u C x) ∧ s070Cut P1 P2 S C Y x

/-- **The structure of a partition.** -/
theorem s070_structure {X : Type*} {RF : X → X → Prop} {s c y : X} (H : S070Hyp RF s c y)
    {x : Fin n × Fin n → Bool} (hE : MapsOnto (fun u v => x (u, v) = true) RF) :
    ∃ S C Y, s070Ev (RF c y) (RF s y) S C Y x := by
  classical
  obtain ⟨f, hsurj, hf⟩ := hE
  have hno : ∀ u v, ¬ RF (f u) (f v) → x (u, v) = false := fun u v h => by
    by_contra h'
    exact h (hf.forth u v (by simpa using h'))
  have hyes : ∀ u t, RF (f u) t → ∃ v, f v = t ∧ x (u, v) = true := fun u t h => by
    obtain ⟨v, huv, hv⟩ := hf.back u t h
    exact ⟨v, hv, huv⟩
  set S := univ.filter fun u => f u = s with hSdef
  set C := univ.filter fun u => f u = c with hCdef
  set Y := univ.filter fun u => f u = y with hYdef
  have mS : ∀ u, u ∈ S ↔ f u = s := fun u => by simp [S]
  have mC : ∀ u, u ∈ C ↔ f u = c := fun u => by simp [C]
  have mY : ∀ u, u ∈ Y ↔ f u = y := fun u => by simp [Y]
  have hcls : s055cls x S = C := by
    ext u
    rw [s055_mem_cls, s055_mem_Z, mS, mC]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra h3
      have hR : RF (f u) s := by
        by_contra hR
        rcases (H.hNs (f u)).1 hR with h | h
        · exact h2 h
        · exact h3 h
      obtain ⟨v, hv, hx⟩ := hyes u s hR
      rw [h1 v ((mS v).2 hv)] at hx
      exact Bool.false_ne_true hx
    · intro h
      have hR : ¬ RF (f u) s := (H.hNs (f u)).2 (Or.inr h)
      refine ⟨fun v hv => hno u v (by rw [(mS v).1 hv]; exact hR), ?_⟩
      rw [h]; exact H.hsc.symm
  have hZ : ∀ u, u ∈ Y ↔ s200N u C x := by
    intro u
    rw [mY]
    constructor
    · intro h v hv
      exact hno u v (by rw [h, (mC v).1 hv]; exact (H.hNc y).2 rfl)
    · intro h
      by_contra h3
      have hR : RF (f u) c := by
        by_contra hR
        exact h3 ((H.hNc (f u)).1 hR)
      obtain ⟨v, hv, hx⟩ := hyes u c hR
      rw [h v ((mC v).2 hv)] at hx
      exact Bool.false_ne_true hx
  have hCS : Disjoint C S := disjoint_left.2 fun u hu hs =>
    H.hsc (((mS u).1 hs).symm.trans ((mC u).1 hu))
  have hYS : Disjoint Y S := disjoint_left.2 fun u hu hs =>
    H.hsy (((mS u).1 hs).symm.trans ((mY u).1 hu))
  have hYC : Disjoint Y C := disjoint_left.2 fun u hu hs =>
    H.hcy (((mC u).1 hs).symm.trans ((mY u).1 hu))
  have hPat : ∀ (A : Finset (Fin n)) (a : X), (∀ u, u ∈ A ↔ f u = a) →
      s071Pat (RF a y) A Y x := by
    intro A a hA
    refine ⟨fun hP u hu => ?_, fun hP u hu v hv => ?_⟩
    · obtain ⟨v, hv, hx⟩ := hyes u y (by rw [(hA u).1 hu]; exact hP)
      exact ⟨v, (mY v).2 hv, hx⟩
    · exact hno u v (by rw [(hA u).1 hu, (mY v).1 hv]; exact hP)
  have hNo : ∀ (A : Finset (Fin n)) (a : X), (∀ u, u ∈ A ↔ f u = a) → ¬ RF a y →
      s071No A Y x := by
    intro A a hA hP u hu v hv
    exact hno u v (by rw [(hA u).1 hu, (mY v).1 hv]; exact hP)
  refine ⟨S, C, Y, ⟨hCS, hYS, hYC⟩, ?_, ?_, ?_, ⟨?_, hcls⟩, hZ, ?_⟩
  · obtain ⟨u, hu⟩ := hsurj s; exact ⟨u, (mS u).2 hu⟩
  · obtain ⟨u, hu⟩ := hsurj c; exact ⟨u, (mC u).2 hu⟩
  · obtain ⟨u, hu⟩ := hsurj y; exact ⟨u, (mY u).2 hu⟩
  · intro u hu v hv
    exact hno u v (by rw [(mS u).1 hu, (mS v).1 hv]; exact (H.hNs s).2 (Or.inl rfl))
  · by_cases h : RF s y
    · have hc : ¬ RF c y := H.hcut.resolve_left (not_not.2 h)
      exact Or.inr ⟨hNo C c mC hc, hPat S s mS⟩
    · exact Or.inl ⟨hNo S s mS h, hPat C c mC⟩

/-! ## The probability of one triple -/

/-- The weight of the cut: both cases added. -/
noncomputable def s070W (k c y : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (k * y) * (1 - (1 / 2 : ℝ) ^ y) ^ c +
    (1 / 2 : ℝ) ^ (c * y) * (1 - (1 / 2 : ℝ) ^ y) ^ k

/-- The bound for one triple, by the sizes. -/
noncomputable def s070g (n k c y : ℕ) : ℝ :=
  if 1 ≤ k ∧ 1 ≤ c ∧ 1 ≤ y then
    (1 / 2 : ℝ) ^ (k ^ 2) * ((1 / 2 : ℝ) ^ k) ^ c * (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - c) *
      (((1 / 2 : ℝ) ^ c) ^ y * (1 - (1 / 2 : ℝ) ^ c) ^ (n - y)) * s070W k c y
  else 0

lemma s070_half_pow_le (k : ℕ) : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

lemma s070W_nonneg (k c y : ℕ) : 0 ≤ s070W k c y := by
  unfold s070W
  have := s070_half_pow_le y
  have : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ y := by linarith
  positivity

lemma s070g_nonneg (n k c y : ℕ) : 0 ≤ s070g n k c y := by
  unfold s070g
  split_ifs
  · have := s070_half_pow_le k
    have := s070_half_pow_le c
    have : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ k := by linarith
    have : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ c := by linarith
    have := s070W_nonneg k c y
    positivity
  · exact le_rfl

/-- `Pr(Z(C) = Y) = (2^{-c})^y (1-2^{-c})^{n-y}`. -/
lemma s070_pr_Z (C Y : Finset (Fin n)) :
    pr (1 / 2 : ℝ) (fun x => ∀ u, u ∈ Y ↔ s200N u C x) =
      ((1 / 2 : ℝ) ^ C.card) ^ Y.card * (1 - (1 / 2 : ℝ) ^ C.card) ^ (n - Y.card) := by
  classical
  have e : ∀ x : Fin n × Fin n → Bool, (∀ u, u ∈ Y ↔ s200N u C x) ↔
      ∀ u ∈ (univ : Finset (Fin n)), (u ∈ Y ↔ s200N u C x) := fun x => by simp
  rw [pr_congr e, pr_forall_finset univ (fun u x => u ∈ Y ↔ s200N u C x)
    (fun u => {i | i.1 = u})]
  · have hrow : ∀ u : Fin n, pr (1 / 2 : ℝ) (fun x => u ∈ Y ↔ s200N u C x) =
        if u ∈ Y then (1 / 2 : ℝ) ^ C.card else 1 - (1 / 2 : ℝ) ^ C.card := by
      intro u
      have hN := s200_pr_N (p := (1 / 2 : ℝ)) u C
      by_cases hu : u ∈ Y
      · simp only [hu, true_iff, ↓reduceIte]
        rw [hN]; norm_num
      · simp only [hu, false_iff, ↓reduceIte]
        have h := pr_add_not (p := (1 / 2 : ℝ)) (s200N u C)
        rw [hN] at h
        norm_num at h ⊢
        linarith
    rw [Finset.prod_congr rfl fun u _ => hrow u, Finset.prod_ite, prod_const, prod_const]
    have h1 : ((univ : Finset (Fin n)).filter fun u => u ∈ Y) = Y := by ext u; simp
    have h2 : ((univ : Finset (Fin n)).filter fun u => u ∉ Y).card = n - Y.card := by
      rw [Finset.filter_not, h1, card_sdiff_of_subset (subset_univ _), card_univ,
        Fintype.card_fin]
    rw [h1, h2]
  · intro u _ x x' h
    beta_reduce
    rw [s200_dep_N u C x x' h]
  · intro u _ u' _ h
    exact s200_rows_disj u u' h

lemma s070_dep_Z (C Y : Finset (Fin n)) :
    DependsOn (fun x => ∀ u, u ∈ Y ↔ s200N u C x) {i : Fin n × Fin n | i.2 ∈ C} := by
  intro x x' h
  refine forall_congr' fun u => ?_
  unfold s200N
  exact iff_congr Iff.rfl (forall₂_congr fun v hv => by rw [h (u, v) hv])

lemma s070_dep_No (A Y : Finset (Fin n)) :
    DependsOn (s071No A Y) {i : Fin n × Fin n | i.1 ∈ A ∧ i.2 ∈ Y} := by
  intro x x' h
  unfold s071No
  exact forall₂_congr fun u hu => forall₂_congr fun v hv => by rw [h (u, v) ⟨hu, hv⟩]

lemma s070_dep_Pat (P : Prop) (A Y : Finset (Fin n)) :
    DependsOn (s071Pat P A Y) {i : Fin n × Fin n | i.1 ∈ A ∧ i.2 ∈ Y} := by
  intro x x' h
  unfold s071Pat
  exact and_congr (imp_congr_right fun _ => forall₂_congr fun u hu =>
    exists_congr fun v => and_congr_right fun hv => by rw [h (u, v) ⟨hu, hv⟩])
    (imp_congr_right fun _ => forall₂_congr fun u hu =>
    forall₂_congr fun v hv => by rw [h (u, v) ⟨hu, hv⟩])

/-- No arrow from `A` into `Y` and the pattern from `B` into `Y`, for disjoint `A`, `B`. -/
lemma s070_pr_cut (P : Prop) {A B Y : Finset (Fin n)} (hAB : Disjoint A B) (hY : 1 ≤ Y.card) :
    pr (1 / 2 : ℝ) (fun x => s071No A Y x ∧ s071Pat P B Y x) ≤
      (1 / 2 : ℝ) ^ (A.card * Y.card) * (1 - (1 / 2 : ℝ) ^ Y.card) ^ B.card := by
  have hd : Disjoint {i : Fin n × Fin n | i.1 ∈ A ∧ i.2 ∈ Y}
      {i : Fin n × Fin n | i.1 ∈ B ∧ i.2 ∈ Y} := by
    rw [Set.disjoint_left]
    intro i h1 h2
    exact Finset.disjoint_left.1 hAB h1.1 h2.1
  rw [pr_and (s070_dep_No A Y) (s070_dep_Pat P B Y) hd, s071_pr_No]
  exact mul_le_mul_of_nonneg_left (s071_pr_Pat_le P B Y hY) (by positivity)

lemma s070_dep_cut (P1 P2 : Prop) (S C Y : Finset (Fin n)) :
    DependsOn (s070Cut P1 P2 S C Y) {i : Fin n × Fin n | i.2 ∈ Y} := by
  have h1 := ((s070_dep_No S Y).and (s070_dep_Pat P1 C Y)).mono
    (K' := {i : Fin n × Fin n | i.2 ∈ Y}) fun i hi => by rcases hi with hi | hi <;> exact hi.2
  have h2 := ((s070_dep_No C Y).and (s070_dep_Pat P2 S Y)).mono
    (K' := {i : Fin n × Fin n | i.2 ∈ Y}) fun i hi => by rcases hi with hi | hi <;> exact hi.2
  intro x x' h
  unfold s070Cut
  exact or_congr (h1 x x' h) (h2 x x' h)

/-- **The probability of one triple.** -/
lemma s070_pr_ev (P1 P2 : Prop) (S C Y : Finset (Fin n)) :
    pr (1 / 2 : ℝ) (s070Ev P1 P2 S C Y) ≤
      if Disjoint C S ∧ Disjoint Y S ∧ Disjoint Y C then s070g n S.card C.card Y.card
      else 0 := by
  classical
  by_cases hd : Disjoint C S ∧ Disjoint Y S ∧ Disjoint Y C
  · simp only [hd, and_self, ↓reduceIte]
    obtain ⟨hCS, hYS, hYC⟩ := hd
    unfold s070g
    by_cases hc : 1 ≤ S.card ∧ 1 ≤ C.card ∧ 1 ≤ Y.card
    · simp only [hc, and_self, ↓reduceIte]
      have d1 : Disjoint {i : Fin n × Fin n | i.2 ∈ S}
          ({i : Fin n × Fin n | i.2 ∈ C} ∪ {i : Fin n × Fin n | i.2 ∈ Y}) := by
        rw [Set.disjoint_left]
        rintro i h1 (h2 | h2)
        · exact Finset.disjoint_left.1 hCS h2 h1
        · exact Finset.disjoint_left.1 hYS h2 h1
      have d2 : Disjoint {i : Fin n × Fin n | i.2 ∈ C} {i : Fin n × Fin n | i.2 ∈ Y} := by
        rw [Set.disjoint_left]
        intro i h1 h2
        exact Finset.disjoint_left.1 hYC h2 h1
      have hcut : pr (1 / 2 : ℝ) (s070Cut P1 P2 S C Y) ≤ s070W S.card C.card Y.card := by
        unfold s070W
        have h1 := s070_pr_cut P1 hCS.symm hc.2.2
        have h2 := s070_pr_cut P2 hCS hc.2.2
        have n1 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (S.card * Y.card) *
            (1 - (1 / 2 : ℝ) ^ Y.card) ^ C.card := by
          have := s070_half_pow_le Y.card
          have : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ Y.card := by linarith
          positivity
        have n2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (C.card * Y.card) *
            (1 - (1 / 2 : ℝ) ^ Y.card) ^ S.card := by
          have := s070_half_pow_le Y.card
          have : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ Y.card := by linarith
          positivity
        refine (pr_or_le (by norm_num) (by norm_num) _ _).trans ?_
        exact add_le_add h1 h2
      calc pr (1 / 2 : ℝ) (s070Ev P1 P2 S C Y)
          ≤ pr (1 / 2 : ℝ) (fun x => (s055Ind S x ∧ s055cls x S = C) ∧
              ((∀ u, u ∈ Y ↔ s200N u C x) ∧ s070Cut P1 P2 S C Y x)) :=
            pr_mono (by norm_num) (by norm_num) fun x h => h.2.2.2.2
        _ = pr (1 / 2 : ℝ) (fun x => s055Ind S x ∧ s055cls x S = C) *
            (pr (1 / 2 : ℝ) (fun x => ∀ u, u ∈ Y ↔ s200N u C x) *
              pr (1 / 2 : ℝ) (s070Cut P1 P2 S C Y)) := by
            rw [pr_and (s071_dep_IC S C) ((s070_dep_Z C Y).and (s070_dep_cut P1 P2 S C Y)) d1,
              pr_and (s070_dep_Z C Y) (s070_dep_cut P1 P2 S C Y) d2]
        _ ≤ _ := by
            rw [s200_pr_one (p := (1 / 2 : ℝ)) (rfl : S.card = S.card) hCS, s070_pr_Z]
            have h0 : (0 : ℝ) ≤ (1 - 1 / 2 : ℝ) ^ (S.card ^ 2) * ((1 - 1 / 2 : ℝ) ^ S.card) ^
                C.card * (1 - (1 - 1 / 2 : ℝ) ^ S.card) ^ (n - S.card - C.card) := by
              have : (1 - 1 / 2 : ℝ) ^ S.card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
              have : (0 : ℝ) ≤ 1 - (1 - 1 / 2 : ℝ) ^ S.card := by linarith
              positivity
            have h0' : (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ C.card) ^ Y.card *
                (1 - (1 / 2 : ℝ) ^ C.card) ^ (n - Y.card) := by
              have := s070_half_pow_le C.card
              have : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ C.card := by linarith
              positivity
            rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h0 ⊢
            set A := (1 / 2 : ℝ) ^ (S.card ^ 2) * ((1 / 2 : ℝ) ^ S.card) ^ C.card *
              (1 - (1 / 2 : ℝ) ^ S.card) ^ (n - S.card - C.card)
            set B := ((1 / 2 : ℝ) ^ C.card) ^ Y.card * (1 - (1 / 2 : ℝ) ^ C.card) ^ (n - Y.card)
            calc A * (B * pr (1 / 2 : ℝ) (s070Cut P1 P2 S C Y))
                ≤ A * (B * s070W S.card C.card Y.card) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcut h0') h0
              _ = A * B * s070W S.card C.card Y.card := by ring
    · simp only [hc, ↓reduceIte]
      refine le_of_eq (s071_pr_false fun x h => hc ⟨card_pos.2 h.2.1, card_pos.2 h.2.2.1,
        card_pos.2 h.2.2.2.1⟩)
  · simp only [hd, ↓reduceIte]
    exact le_of_eq (s071_pr_false fun x h => hd h.1)

/-! ## The triple sum -/

/-- The triple sum `∑_k C(n,k) ∑_c C(n-k,c) ∑_y C(n-k-c,y) g(k,c,y)`. -/
noncomputable def s070Sum (n : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), (n.choose k : ℝ) * ∑ c ∈ range (n - k + 1), ((n - k).choose c : ℝ) *
    ∑ y ∈ range (n - k - c + 1), ((n - k - c).choose y : ℝ) * s070g n k c y

lemma s070_sum_triples :
    ∑ T ∈ (univ : Finset (Fin n)).powerset ×ˢ (univ : Finset (Fin n)).powerset ×ˢ
      (univ : Finset (Fin n)).powerset,
      (if Disjoint T.2.1 T.1 ∧ Disjoint T.2.2 T.1 ∧ Disjoint T.2.2 T.2.1 then
        s070g n T.1.card T.2.1.card T.2.2.card else 0) = s070Sum n := by
  classical
  rw [Finset.sum_product]
  have hinner : ∀ S : Finset (Fin n),
      ∑ T ∈ (univ : Finset (Fin n)).powerset ×ˢ (univ : Finset (Fin n)).powerset,
        (if Disjoint T.1 S ∧ Disjoint T.2 S ∧ Disjoint T.2 T.1 then
          s070g n S.card T.1.card T.2.card else 0) =
      ∑ c ∈ range (n - S.card + 1), ((n - S.card).choose c : ℝ) *
        ∑ y ∈ range (n - S.card - c + 1), ((n - S.card - c).choose y : ℝ) *
          s070g n S.card c y := by
    intro S
    rw [Finset.sum_product]
    have hC : ∀ C : Finset (Fin n), ∑ Y ∈ (univ : Finset (Fin n)).powerset,
        (if Disjoint C S ∧ Disjoint Y S ∧ Disjoint Y C then
          s070g n S.card C.card Y.card else 0) =
        if C ⊆ Sᶜ then ∑ y ∈ range (n - S.card - C.card + 1),
          ((n - S.card - C.card).choose y : ℝ) * s070g n S.card C.card y else 0 := by
      intro C
      split_ifs with hCS
      · have hCS' : Disjoint C S := disjoint_left.2 fun u hu hs => mem_compl.1 (hCS hu) hs
        have e1 : ∑ Y ∈ (univ : Finset (Fin n)).powerset,
            (if Disjoint C S ∧ Disjoint Y S ∧ Disjoint Y C then
              s070g n S.card C.card Y.card else 0) =
            ∑ Y ∈ (S ∪ C)ᶜ.powerset, s070g n S.card C.card Y.card := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext Y
          simp only [mem_filter, mem_powerset, subset_univ, true_and, hCS',
            subset_compl_iff_disjoint_right, disjoint_union_right]
        rw [e1, Finset.sum_powerset_apply_card (fun y => s070g n S.card C.card y)]
        rw [card_compl, Fintype.card_fin, card_union_of_disjoint hCS'.symm, Nat.sub_sub]
        simp [nsmul_eq_mul]
      · refine Finset.sum_eq_zero fun Y _ => ?_
        have : ¬ Disjoint C S := fun h => hCS fun u hu =>
          mem_compl.2 fun hs => disjoint_left.1 h hu hs
        simp [this]
    rw [Finset.sum_congr rfl fun C _ => hC C, ← Finset.sum_filter]
    have e2 : (univ : Finset (Fin n)).powerset.filter (fun C => C ⊆ Sᶜ) = Sᶜ.powerset := by
      ext C; simp
    rw [e2, Finset.sum_powerset_apply_card (fun c => ∑ y ∈ range (n - S.card - c + 1),
      ((n - S.card - c).choose y : ℝ) * s070g n S.card c y)]
    rw [card_compl, Fintype.card_fin]
    simp [nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun S _ => hinner S]
  rw [Finset.sum_powerset_apply_card (fun k => ∑ c ∈ range (n - k + 1),
      ((n - k).choose c : ℝ) * ∑ y ∈ range (n - k - c + 1), ((n - k - c).choose y : ℝ) *
        s070g n k c y) (x := (univ : Finset (Fin n)))]
  rw [card_univ, Fintype.card_fin]
  unfold s070Sum
  simp [nsmul_eq_mul]

/-- **The union bound of Theorem 70**: `Pr(𝒢_n ↠ ℱ) ≤ s070Sum n`. -/
theorem s070_prob_le {X : Type*} {RF : X → X → Prop} {s c y : X} (H : S070Hyp RF s c y)
    (n : ℕ) :
    prob (1 / 2 : ℝ) (fun E : Config n => MapsOnto (rel E) RF) ≤ s070Sum n := by
  classical
  rw [prob_eq_pr]
  set Trip := (univ : Finset (Fin n)).powerset ×ˢ (univ : Finset (Fin n)).powerset ×ˢ
    (univ : Finset (Fin n)).powerset with hTrip
  calc pr (1 / 2 : ℝ) (fun x : Fin n × Fin n → Bool => MapsOnto (rel fun u v => x (u, v)) RF)
      ≤ pr (1 / 2 : ℝ) (fun x => ∃ T ∈ Trip, s070Ev (RF c y) (RF s y) T.1 T.2.1 T.2.2 x) :=
        pr_mono (by norm_num) (by norm_num) fun x hx => by
          obtain ⟨S, C, Y, h⟩ := s070_structure H hx
          exact ⟨(S, C, Y), by simp [hTrip], h⟩
    _ ≤ ∑ T ∈ Trip, pr (1 / 2 : ℝ) (s070Ev (RF c y) (RF s y) T.1 T.2.1 T.2.2) :=
        s071_pr_exists_le _ _
    _ ≤ _ := by
        refine (Finset.sum_le_sum fun T _ =>
          s070_pr_ev (RF c y) (RF s y) T.1 T.2.1 T.2.2).trans
          (le_of_eq ?_)
        exact s070_sum_triples

end Modal.Random
