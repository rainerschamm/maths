import Maths.Random.S066Base
import Maths.Random.S071Prob

/-!
# S66, part 1: the structure of a partition and the union bound

Monograph, chapter 4, Theorem `thm:cut-off-piece` (statement file `066-cut-off-piece.md`), at
`p = 1/2`.

`ℱ` has a central point `x` and distinct non-central points `s, c, t` with `N_s = {s, c, t}`
(so `s` has no loop), `c` without a host and `t ↛ c` (`S066Hyp`). In an `ℱ`-partition with
fibres `S, C, T` of `s, c, t`: `S` is independent, its class `Z(S) \ S` is `C ∪ T`, `T` is not
empty, no point of `T` sends an arrow into `C`, the arrows from `C` into `T` follow the pattern of
`c → t` and those from `S` into `T` the pattern of `s → t` (`s066_structure`); outside `E_A`
also `|C| ≥ k₀` (Lemma 18).

The union bound (`s066_prob_le`): `E_A`, or there are `S, Z, T` with `S` independent,
`Z(S) \ S = Z`, `∅ ≠ T ⊆ Z`, `|Z \ T| ≥ k₀`, no arrow from `T` into `Z \ T`, and the two patterns
into `T`. For given `S, Z, T` the probability is at most
`2^{-k²} 2^{-kz} (1-2^{-k})^{n-k-z} · 2^{-t(z-t)} (1-2^{-t})^{z-t+k}` (`s066g`), the book's
bound. The sizes give an explicit triple sum (`s066Triple`).

Verified 15 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Finset

/-! ## Counting triples by their sizes (any weight) -/

section Count

variable {n : ℕ}

/-- The triples `(S, Z, Y)` with `Z ⊆ Sᶜ`, `Y ⊆ Z`, counted by their sizes. -/
lemma s066_sum_triples (g : ℕ → ℕ → ℕ → ℝ) :
    ∑ T ∈ (univ : Finset (Fin n)).powerset ×ˢ (univ : Finset (Fin n)).powerset ×ˢ
      (univ : Finset (Fin n)).powerset,
      (if T.2.1 ⊆ T.1ᶜ ∧ T.2.2 ⊆ T.2.1 then g T.1.card T.2.1.card T.2.2.card else 0) =
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * ∑ z ∈ range (n - k + 1), ((n - k).choose z : ℝ) *
      ∑ y ∈ range (z + 1), (z.choose y : ℝ) * g k z y := by
  classical
  rw [Finset.sum_product]
  have hinner : ∀ S : Finset (Fin n),
      ∑ T ∈ (univ : Finset (Fin n)).powerset ×ˢ (univ : Finset (Fin n)).powerset,
        (if T.1 ⊆ Sᶜ ∧ T.2 ⊆ T.1 then g S.card T.1.card T.2.card else 0) =
      ∑ z ∈ range (n - S.card + 1), ((n - S.card).choose z : ℝ) *
        ∑ y ∈ range (z + 1), (z.choose y : ℝ) * g S.card z y := by
    intro S
    rw [Finset.sum_product]
    have hZ : ∀ Z : Finset (Fin n), ∑ Y ∈ (univ : Finset (Fin n)).powerset,
        (if Z ⊆ Sᶜ ∧ Y ⊆ Z then g S.card Z.card Y.card else 0) =
        if Z ⊆ Sᶜ then ∑ y ∈ range (Z.card + 1), (Z.card.choose y : ℝ) *
          g S.card Z.card y else 0 := by
      intro Z
      split_ifs with hZS
      · have e1 : ∑ Y ∈ (univ : Finset (Fin n)).powerset,
            (if Z ⊆ Sᶜ ∧ Y ⊆ Z then g S.card Z.card Y.card else 0) =
            ∑ Y ∈ Z.powerset, g S.card Z.card Y.card := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext Y; simp [hZS]
        rw [e1, Finset.sum_powerset_apply_card (fun y => g S.card Z.card y)]
        simp [nsmul_eq_mul]
      · exact Finset.sum_eq_zero fun Y _ => by simp [hZS]
    rw [Finset.sum_congr rfl fun Z _ => hZ Z, ← Finset.sum_filter]
    have e2 : (univ : Finset (Fin n)).powerset.filter (fun Z => Z ⊆ Sᶜ) =
        Sᶜ.powerset := by
      ext Z; simp
    rw [e2, Finset.sum_powerset_apply_card
      (fun z => ∑ y ∈ range (z + 1), (z.choose y : ℝ) * g S.card z y)]
    rw [card_compl, Fintype.card_fin]
    simp [nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun S _ => hinner S]
  rw [Finset.sum_powerset_apply_card (fun k => ∑ z ∈ range (n - k + 1),
      ((n - k).choose z : ℝ) * ∑ y ∈ range (z + 1), (z.choose y : ℝ) * g k z y)
      (x := (univ : Finset (Fin n)))]
  rw [card_univ, Fintype.card_fin]
  simp [nsmul_eq_mul]

end Count

/-! ## The hypotheses and the structure of a partition -/

/-- The hypotheses of Theorem 66: distinct non-central points `s, c, t` (`x` central) with
`N_s = {s, c, t}` (so `s` has no loop), `c` without a host, `t ↛ c`. -/
structure S066Hyp {X : Type*} (RF : X → X → Prop) (x s c t : X) : Prop where
  hsx : s ≠ x
  hcx : c ≠ x
  htx : t ≠ x
  hsc : s ≠ c
  hst : s ≠ t
  hct : c ≠ t
  hN : ∀ u, ¬ RF u s ↔ (u = s ∨ u = c ∨ u = t)
  hc : ∀ d, ¬ s017IsHost RF x d c
  htc : ¬ RF t c

section Structure

variable {n : ℕ}

/-- The event for a triple `(S, Z, T)`. -/
def s066Ev3 (P1 P2 : Prop) (k0 : ℕ) (S Z T : Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    Prop :=
  S.Nonempty ∧ T.Nonempty ∧ T ⊆ Z ∧ k0 ≤ (Z \ T).card ∧
    (s055Ind S x ∧ s055cls x S = Z) ∧
    (s071No T (Z \ T) x ∧ s071Pat P1 (Z \ T) T x ∧ s071Pat P2 S T x)

variable {X : Type*} [Fintype X] [DecidableEq X] {RF : X → X → Prop} {x s c t : X}

open Classical in
/-- **The structure of a partition** outside `E_A`. -/
theorem s066_structure (hx : IsCentral RF x) (H : S066Hyp RF x s c t) {E : Config n}
    {f : Fin n → X} (hsurj : Function.Surjective f) (hf : IsPMorphism (rel E) RF f) (k0 : ℕ)
    (hEA : ¬ s017EA (Fin ((univ.filter fun y => y ≠ x).card - 1)) k0 E) :
    s066Ev3 (RF c t) (RF s t) k0 (univ.filter fun u => f u = s)
      (univ.filter fun u => f u = c ∨ f u = t) (univ.filter fun u => f u = t)
      (fun i => E i.1 i.2) := by
  set y : Fin n × Fin n → Bool := fun i => E i.1 i.2 with hy
  have hno : ∀ u v, ¬ RF (f u) (f v) → y (u, v) = false := fun u v h => by
    by_contra h'
    exact h (hf.forth u v (by simpa [rel, hy] using h'))
  have hyes : ∀ u w, RF (f u) w → ∃ v, f v = w ∧ y (u, v) = true := fun u w h => by
    obtain ⟨v, huv, hv⟩ := hf.back u w h
    exact ⟨v, hv, huv⟩
  set S := univ.filter fun u => f u = s with hSdef
  set Z := univ.filter fun u => f u = c ∨ f u = t with hZdef
  set T := univ.filter fun u => f u = t with hTdef
  have mS : ∀ u, u ∈ S ↔ f u = s := fun u => by simp [S]
  have mZ : ∀ u, u ∈ Z ↔ f u = c ∨ f u = t := fun u => by simp [Z]
  have mT : ∀ u, u ∈ T ↔ f u = t := fun u => by simp [T]
  have mC : ∀ u, u ∈ Z \ T ↔ f u = c := by
    intro u
    rw [mem_sdiff, mZ, mT]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact h
      · exact absurd h h'
    · intro h
      exact ⟨Or.inl h, fun h' => H.hct (h.symm.trans h')⟩
  have hcls : s055cls y S = Z := by
    ext u
    rw [s055_mem_cls, s055_mem_Z, mS, mZ]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra h3
      push Not at h3
      have hR : RF (f u) s := by
        by_contra hR
        rcases (H.hN (f u)).1 hR with h | h | h
        · exact h2 h
        · exact h3.1 h
        · exact h3.2 h
      obtain ⟨v, hv, hx⟩ := hyes u s hR
      rw [h1 v ((mS v).2 hv)] at hx
      exact Bool.false_ne_true hx
    · intro h
      have hR : ¬ RF (f u) s := (H.hN (f u)).2 (Or.inr h)
      refine ⟨fun v hv => hno u v (by rw [(mS v).1 hv]; exact hR), ?_⟩
      rcases h with h | h
      · rw [h]; exact H.hsc.symm
      · rw [h]; exact H.hst.symm
  have hC : k0 ≤ (Z \ T).card := by
    have := s018_cluster hx hsurj hf k0 hEA H.hcx H.hc
    have e : Z \ T = univ.filter fun u => f u = c := by ext u; rw [mC]; simp
    rw [e]; exact this
  refine ⟨?_, ?_, ?_, hC, ⟨?_, hcls⟩, ?_, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := hsurj s; exact ⟨u, (mS u).2 hu⟩
  · obtain ⟨u, hu⟩ := hsurj t; exact ⟨u, (mT u).2 hu⟩
  · intro u hu; exact (mZ u).2 (Or.inr ((mT u).1 hu))
  · intro u hu v hv
    exact hno u v (by rw [(mS u).1 hu, (mS v).1 hv]; exact (H.hN s).2 (Or.inl rfl))
  · intro u hu v hv
    exact hno u v (by rw [(mT u).1 hu, (mC v).1 hv]; exact H.htc)
  · refine ⟨fun hP u hu => ?_, fun hP u hu v hv => ?_⟩
    · obtain ⟨v, hv, hx⟩ := hyes u t (by rw [(mC u).1 hu]; exact hP)
      exact ⟨v, (mT v).2 hv, hx⟩
    · exact hno u v (by rw [(mC u).1 hu, (mT v).1 hv]; exact hP)
  · refine ⟨fun hP u hu => ?_, fun hP u hu v hv => ?_⟩
    · obtain ⟨v, hv, hx⟩ := hyes u t (by rw [(mS u).1 hu]; exact hP)
      exact ⟨v, (mT v).2 hv, hx⟩
    · exact hno u v (by rw [(mS u).1 hu, (mT v).1 hv]; exact hP)

end Structure

/-! ## The probability of the event for one triple -/

section Prob

variable {n : ℕ}

/-- The bound for one triple, by the sizes `k = |S|`, `z = |Z|`, `t = |T|`. -/
noncomputable def s066g (n k0 k z t : ℕ) : ℝ :=
  if 1 ≤ k ∧ 1 ≤ t ∧ t ≤ z ∧ k0 ≤ z - t then
    (1 / 2 : ℝ) ^ (k ^ 2) * ((1 / 2 : ℝ) ^ k) ^ z * (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - z) *
      ((1 / 2 : ℝ) ^ (t * (z - t)) * (1 - (1 / 2 : ℝ) ^ t) ^ (z - t + k))
  else 0

lemma s066g_nonneg (n k0 k z t : ℕ) : 0 ≤ s066g n k0 k z t := by
  unfold s066g
  split_ifs
  · have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ k := by linarith
    have : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ t := by linarith
    positivity
  · exact le_rfl

lemma s066_dep_No (A Y : Finset (Fin n)) :
    DependsOn (s071No A Y) {i : Fin n × Fin n | i.1 ∈ A ∧ i.2 ∈ Y} := by
  intro x x' h
  unfold s071No
  exact forall₂_congr fun u hu => forall₂_congr fun v hv => by rw [h (u, v) ⟨hu, hv⟩]

lemma s066_dep_Pat (P : Prop) (S Y : Finset (Fin n)) :
    DependsOn (s071Pat P S Y) {i : Fin n × Fin n | i.1 ∈ S ∧ i.2 ∈ Y} := by
  intro x x' h
  unfold s071Pat
  exact and_congr (imp_congr_right fun _ => forall₂_congr fun u hu =>
    exists_congr fun v => and_congr_right fun hv => by rw [h (u, v) ⟨hu, hv⟩])
    (imp_congr_right fun _ => forall₂_congr fun u hu =>
    forall₂_congr fun v hv => by rw [h (u, v) ⟨hu, hv⟩])

lemma s066_pr_ev3 (P1 P2 : Prop) (k0 : ℕ) (S Z T : Finset (Fin n)) :
    pr (1 / 2 : ℝ) (s066Ev3 P1 P2 k0 S Z T) ≤
      if Z ⊆ Sᶜ ∧ T ⊆ Z then s066g n k0 S.card Z.card T.card else 0 := by
  classical
  by_cases hZ : Z ⊆ Sᶜ ∧ T ⊆ Z
  · simp only [hZ, and_self, ↓reduceIte]
    unfold s066g
    by_cases hc : 1 ≤ S.card ∧ 1 ≤ T.card ∧ T.card ≤ Z.card ∧ k0 ≤ Z.card - T.card
    · simp only [hc, and_self, ↓reduceIte]
      have hZS : Disjoint Z S := Finset.disjoint_left.2 fun u hu hS => mem_compl.1 (hZ.1 hu) hS
      have hTS : Disjoint T S := Finset.disjoint_of_subset_left hZ.2 hZS
      have hB : DependsOn (fun x => s071No T (Z \ T) x ∧ s071Pat P1 (Z \ T) T x ∧
          s071Pat P2 S T x) {i : Fin n × Fin n | i.2 ∈ Z} :=
        ((s066_dep_No T (Z \ T)).and ((s066_dep_Pat P1 (Z \ T) T).and
          (s066_dep_Pat P2 S T))).mono fun i hi => by
          rcases hi with hi | hi | hi
          · exact (mem_sdiff.1 hi.2).1
          · exact hZ.2 hi.2
          · exact hZ.2 hi.2
      have hd1 : Disjoint {i : Fin n × Fin n | i.2 ∈ S} {i : Fin n × Fin n | i.2 ∈ Z} := by
        rw [Set.disjoint_left]
        intro i h1 h2
        exact Finset.disjoint_left.1 hZS h2 h1
      have hd2 : Disjoint {i : Fin n × Fin n | i.1 ∈ T ∧ i.2 ∈ Z \ T}
          ({i : Fin n × Fin n | i.1 ∈ Z \ T ∧ i.2 ∈ T} ∪ {i | i.1 ∈ S ∧ i.2 ∈ T}) := by
        rw [Set.disjoint_left]
        rintro i h1 (h2 | h2)
        · exact (mem_sdiff.1 h1.2).2 h2.2
        · exact (mem_sdiff.1 h1.2).2 h2.2
      have hd3 : Disjoint {i : Fin n × Fin n | i.1 ∈ Z \ T ∧ i.2 ∈ T}
          {i | i.1 ∈ S ∧ i.2 ∈ T} := by
        rw [Set.disjoint_left]
        intro i h1 h2
        exact Finset.disjoint_left.1 hZS (mem_sdiff.1 h1.1).1 h2.1
      calc pr (1 / 2 : ℝ) (s066Ev3 P1 P2 k0 S Z T)
          ≤ pr (1 / 2 : ℝ) (fun x => (s055Ind S x ∧ s055cls x S = Z) ∧
              (s071No T (Z \ T) x ∧ s071Pat P1 (Z \ T) T x ∧ s071Pat P2 S T x)) :=
            pr_mono (by norm_num) (by norm_num) fun x h => h.2.2.2.2
        _ = pr (1 / 2 : ℝ) (fun x => s055Ind S x ∧ s055cls x S = Z) *
            (pr (1 / 2 : ℝ) (s071No T (Z \ T)) * (pr (1 / 2 : ℝ) (s071Pat P1 (Z \ T) T) *
              pr (1 / 2 : ℝ) (s071Pat P2 S T))) := by
            rw [pr_and (s071_dep_IC S Z) hB hd1,
              pr_and (s066_dep_No T (Z \ T)) ((s066_dep_Pat P1 (Z \ T) T).and
                (s066_dep_Pat P2 S T)) hd2,
              pr_and (s066_dep_Pat P1 (Z \ T) T) (s066_dep_Pat P2 S T) hd3]
        _ ≤ _ := by
            have e1 := s200_pr_one (p := (1 / 2 : ℝ)) (rfl : S.card = S.card) hZS
            rw [e1, s071_pr_No, card_sdiff_of_subset hZ.2]
            have hp1 := s071_pr_Pat_le P1 (Z \ T) T hc.2.1
            have hp2 := s071_pr_Pat_le P2 S T hc.2.1
            rw [card_sdiff_of_subset hZ.2] at hp1
            have hh : (1 / 2 : ℝ) ^ T.card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            have hh0 : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ T.card := by linarith
            have h2 : (0 : ℝ) ≤ (1 - 1 / 2 : ℝ) ^ (S.card ^ 2) * ((1 - 1 / 2 : ℝ) ^ S.card) ^
                Z.card * (1 - (1 - 1 / 2 : ℝ) ^ S.card) ^ (n - S.card - Z.card) := by
              have : (1 - 1 / 2 : ℝ) ^ S.card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
              have : (0 : ℝ) ≤ 1 - (1 - 1 / 2 : ℝ) ^ S.card := by linarith
              positivity
            norm_num at h2 ⊢
            refine mul_le_mul_of_nonneg_left ?_ h2
            rw [mul_comm T.card, pow_add]
            have hP1 : 0 ≤ pr (1 / 2 : ℝ) (s071Pat P1 (Z \ T) T) := by
              unfold pr
              exact Finset.sum_nonneg fun x _ => by
                split_ifs
                · exact Finset.prod_nonneg fun i _ => af_nonneg (by norm_num) (by norm_num) _
                · exact le_rfl
            have hP2 : 0 ≤ pr (1 / 2 : ℝ) (s071Pat P2 S T) := by
              unfold pr
              exact Finset.sum_nonneg fun x _ => by
                split_ifs
                · exact Finset.prod_nonneg fun i _ => af_nonneg (by norm_num) (by norm_num) _
                · exact le_rfl
            norm_num at hp1 hp2
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul hp1 hp2 hP2 (pow_nonneg hh0 _)
    · simp only [hc, ↓reduceIte]
      refine le_of_eq (s071_pr_false fun x h => hc ?_)
      obtain ⟨hS, hT, hTZ, hm, _, _⟩ := h
      refine ⟨card_pos.2 hS, card_pos.2 hT, card_le_card hTZ, ?_⟩
      rw [← card_sdiff_of_subset hTZ]; exact hm
  · simp only [hZ, ↓reduceIte]
    refine le_of_eq (s071_pr_false fun x h => hZ ⟨?_, h.2.2.1⟩)
    rw [← h.2.2.2.2.1.2]
    exact s200_cls_sub x S

/-- The triple sum. -/
noncomputable def s066Triple (n k0 : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), (n.choose k : ℝ) * ∑ z ∈ range (n - k + 1), ((n - k).choose z : ℝ) *
    ∑ t ∈ range (z + 1), (z.choose t : ℝ) * s066g n k0 k z t

/-- **The union bound of Theorem 66**: `Pr(𝒢_n ↠ ℱ) ≤ Pr(E_A) + ∑ (triples)`. -/
theorem s066_prob_le {X : Type*} [Fintype X] [DecidableEq X] {RF : X → X → Prop} {x s c t : X}
    (hx : IsCentral RF x) (H : S066Hyp RF x s c t) (k0 n : ℕ) :
    prob (1 / 2 : ℝ) (fun E : Config n => MapsOnto (rel E) RF) ≤
      prob (1 / 2 : ℝ)
        (fun E : Config n => s017EA (Fin ((univ.filter fun y => y ≠ x).card - 1)) k0 E) +
        s066Triple n k0 := by
  classical
  set Trip := (univ : Finset (Fin n)).powerset ×ˢ (univ : Finset (Fin n)).powerset ×ˢ
    (univ : Finset (Fin n)).powerset with hTrip
  have hsub : ∀ E : Config n, MapsOnto (rel E) RF →
      s017EA (Fin ((univ.filter fun y => y ≠ x).card - 1)) k0 E ∨
        (fun x' : Fin n × Fin n → Bool => ∃ T ∈ Trip,
          s066Ev3 (RF c t) (RF s t) k0 T.1 T.2.1 T.2.2 x') (fun i => E i.1 i.2) := by
    intro E ⟨f, hsurj, hf⟩
    by_cases hEA : s017EA (Fin ((univ.filter fun y => y ≠ x).card - 1)) k0 E
    · exact Or.inl hEA
    · exact Or.inr ⟨((univ.filter fun u => f u = s), (univ.filter fun u => f u = c ∨ f u = t),
        (univ.filter fun u => f u = t)), by simp [hTrip],
        s066_structure hx H hsurj hf k0 hEA⟩
  refine (prob_mono (by norm_num) (by norm_num) hsub).trans
    ((prob_or_le (by norm_num) (by norm_num) _ _).trans (add_le_add le_rfl ?_))
  rw [prob_eq_pr]
  refine (s071_pr_exists_le Trip _).trans ?_
  refine (sum_le_sum fun T _ => s066_pr_ev3 (RF c t) (RF s t) k0 T.1 T.2.1 T.2.2).trans
    (le_of_eq ?_)
  rw [hTrip, s066_sum_triples (fun k z y => s066g n k0 k z y)]
  rfl

end Prob

end Modal.Random
