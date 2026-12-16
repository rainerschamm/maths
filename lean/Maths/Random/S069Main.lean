import Maths.Random.S066Base
import Maths.Statements.S021

/-!
# S69 (monograph chapter 4, `thm:isolated-pair`): two isolated clusters with a common exception

Source: `thesis/statements/069-isolated-pair.md` and the monograph, chapter 4, Theorem
`thm:isolated-pair`. Every `0 < p < 1`.

## Statement (book)

`ℱ` has distinct non-central points `r, q', t` such that `r` and `q'` have loops, no arrows
between them in either direction, and no hosts; `N_r ⊆ {q', t}` and `N_{q'} ⊆ {r, t}`; at
least two of the arrows `t → r`, `t → q'`, `r → t`, `q' → t` are absent. Then the probability of
an `ℱ`-partition tends to `0`.

## What is verified

`S069` (this file; the frames in `Maths/Statements/S066.lean`): exactly this, for every finite
frame with a central point `x` and every `0 < p < 1` (`S069Hyp`; "two of the four arrows absent"
is `∃ i ≠ j` among the four arrows `s069arr`). The book's rate `O(n^{1-2λ}/log n)` is not
verified (limit only).

## Proof (the book's)

Outside `E_A` (Lemma 18) the clusters `R, Q` of `r, q'` have at least `k₀` points. In a partition
the clusters `R, Q, T` satisfy, row by row: a point of `R` sends no arrow into `Q` (nor into `T`
if `r ↛ t`), a point of `Q` none into `R` (nor into `T` if `q' ↛ t`), a point of `T` none into
`R` if `t ↛ r` and none into `Q` if `t ↛ q'`, and every other point sends an arrow into `R` and
one into `Q` (`s069Row`). The rows are independent, so the probability for given `R, Q, T` is a
product (`s069_pr_rows`), at most `F₂(|R|,|Q|) · (q^{2k₀}/p²)^{|T|}` (`s069_prod_le`), where
`F₂` is the probability of a pair of type 2 of S22. Summing over `T` gives the factor
`(1 + q^{2k₀}/p²)^n ≤ e^{1/p²}`, and the sum over `(R, Q)` is the expected number of pairs of
type 2, which tends to `0` (S22).

Verified 15 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Finset Filter Topology Real

section Defs

variable {S : Type*}

/-- The four arrows between `t` and the pair: `t → r`, `t → q'`, `r → t`, `q' → t`. -/
def s069arr (RF : S → S → Prop) (r q t : S) : Fin 4 → Prop
  | 0 => RF t r
  | 1 => RF t q
  | 2 => RF r t
  | 3 => RF q t

instance s069arr_dec (RF : S → S → Prop) [DecidableRel RF] (r q t : S) :
    DecidablePred (s069arr RF r q t) := fun i =>
  match i with
  | 0 => inferInstanceAs (Decidable (RF t r))
  | 1 => inferInstanceAs (Decidable (RF t q))
  | 2 => inferInstanceAs (Decidable (RF r t))
  | 3 => inferInstanceAs (Decidable (RF q t))

/-- The hypotheses of Theorem 69 (`q` is the book's `q'`, `x` the central point). -/
structure S069Hyp (RF : S → S → Prop) (x r q t : S) : Prop where
  hrx : r ≠ x
  hqx : q ≠ x
  htx : t ≠ x
  hrq : r ≠ q
  hrt : r ≠ t
  hqt : q ≠ t
  hrr : RF r r
  hqq : RF q q
  hnrq : ¬ RF r q
  hnqr : ¬ RF q r
  hostr : ∀ c, ¬ s017IsHost RF x c r
  hostq : ∀ c, ¬ s017IsHost RF x c q
  hNr : ∀ u, ¬ RF u r → u = q ∨ u = t
  hNq : ∀ u, ¬ RF u q → u = r ∨ u = t
  hcut : ∃ i j : Fin 4, i ≠ j ∧ ¬ s069arr RF r q t i ∧ ¬ s069arr RF r q t j

end Defs

section Rows

variable {n : ℕ} {p : ℝ}

/-- The row event of `u` (`b i` = the arrow `i` is absent). -/
def s069Row (b : Fin 4 → Bool) (R Q T : Finset (Fin n)) (u : Fin n)
    (x : Fin n × Fin n → Bool) : Prop :=
  if u ∈ R then s200N u (Q ∪ (if b 2 then T else ∅)) x
  else if u ∈ Q then s200N u (R ∪ (if b 3 then T else ∅)) x
  else if u ∈ T then s200N u ((if b 0 then R else ∅) ∪ (if b 1 then Q else ∅)) x
  else ¬ s200N u R x ∧ ¬ s200N u Q x

lemma s069_dep_row (b : Fin 4 → Bool) (R Q T : Finset (Fin n)) (u : Fin n) :
    DependsOn (s069Row b R Q T u) {i | i.1 = u} := fun x y h => by
  unfold s069Row
  by_cases h1 : u ∈ R
  · simp only [h1, ↓reduceIte]; exact s200_dep_N u _ x y h
  · by_cases h2 : u ∈ Q
    · simp only [h1, h2, ↓reduceIte]; exact s200_dep_N u _ x y h
    · by_cases h3 : u ∈ T
      · simp only [h1, h2, h3, ↓reduceIte]; exact s200_dep_N u _ x y h
      · simp only [h1, h2, h3, ↓reduceIte]
        rw [s200_dep_N u R x y h, s200_dep_N u Q x y h]

/-- `β i = 1` if the arrow `i` is absent. -/
def s069beta (b : Fin 4 → Bool) (i : Fin 4) : ℕ := if b i then 1 else 0

lemma s069_card_ite (b : Bool) (A : Finset (Fin n)) :
    (if b then A else ∅).card = (if b then 1 else 0) * A.card := by
  cases b <;> simp

lemma s069_pr_row (b : Fin 4 → Bool) {R Q T : Finset (Fin n)} (hRQ : Disjoint R Q)
    (hRT : Disjoint R T) (hQT : Disjoint Q T) (u : Fin n) :
    pr p (s069Row b R Q T u) =
      if u ∈ R then (1 - p) ^ (Q.card + s069beta b 2 * T.card)
      else if u ∈ Q then (1 - p) ^ (R.card + s069beta b 3 * T.card)
      else if u ∈ T then (1 - p) ^ (s069beta b 0 * R.card + s069beta b 1 * Q.card)
      else (1 - (1 - p) ^ R.card) * (1 - (1 - p) ^ Q.card) := by
  unfold s069Row s069beta
  by_cases hR : u ∈ R
  · simp only [hR, ↓reduceIte]
    rw [s200_pr_N]
    cases b 2 <;> simp [card_union_of_disjoint hQT]
  · by_cases hQ : u ∈ Q
    · simp only [hR, hQ, ↓reduceIte]
      rw [s200_pr_N]
      cases b 3 <;> simp [card_union_of_disjoint hRT]
    · by_cases hT : u ∈ T
      · simp only [hR, hQ, hT, ↓reduceIte]
        rw [s200_pr_N, card_union_of_disjoint, s069_card_ite, s069_card_ite]
        cases b 0 <;> cases b 1 <;> simp [hRQ]
      · simp only [hR, hQ, hT, ↓reduceIte]
        rw [s200_pr_notNnotN, card_union_of_disjoint hRQ, pow_add]
        ring

/-- The probability that every row event holds. -/
lemma s069_pr_rows (b : Fin 4 → Bool) {R Q T : Finset (Fin n)} (hRQ : Disjoint R Q)
    (hRT : Disjoint R T) (hQT : Disjoint Q T) :
    pr p (fun x => ∀ u, s069Row b R Q T u x) =
      ((1 - p) ^ (Q.card + s069beta b 2 * T.card)) ^ R.card *
        ((1 - p) ^ (R.card + s069beta b 3 * T.card)) ^ Q.card *
        ((1 - p) ^ (s069beta b 0 * R.card + s069beta b 1 * Q.card)) ^ T.card *
        ((1 - (1 - p) ^ R.card) * (1 - (1 - p) ^ Q.card)) ^
          (n - R.card - Q.card - T.card) := by
  rw [s066_rows _ (s069_dep_row b R Q T)]
  simp only [s069_pr_row b hRQ hRT hQT]
  exact s066_prod4 hRQ hRT hQT _ _ _ _

lemma s069_beta_sum {b : Fin 4 → Bool} (h : ∃ i j : Fin 4, i ≠ j ∧ b i = true ∧ b j = true) :
    2 ≤ s069beta b 0 + s069beta b 1 + s069beta b 2 + s069beta b 3 := by
  obtain ⟨i, j, hij, hi, hj⟩ := h
  unfold s069beta
  fin_cases i <;> fin_cases j <;> simp_all <;>
    split_ifs <;> omega

/-- The bound for one triple: `F₂(|R|,|Q|) (q^{2k₀}/p²)^{|T|}`. -/
lemma s069_prod_le (hp0 : 0 < p) (hp1 : p < 1) (b : Fin 4 → Bool)
    (hb : ∃ i j : Fin 4, i ≠ j ∧ b i = true ∧ b j = true) {k0 : ℕ}
    {R Q T : Finset (Fin n)} (hRQ : Disjoint R Q) (hRT : Disjoint R T) (hQT : Disjoint Q T)
    (hR : 1 ≤ R.card) (hQ : 1 ≤ Q.card) (hR0 : k0 ≤ R.card) (hQ0 : k0 ≤ Q.card) :
    pr p (fun x => ∀ u, s069Row b R Q T u x) ≤
      s021F2 p n R.card Q.card * ((1 - p) ^ (2 * k0) / p ^ 2) ^ T.card := by
  rw [s069_pr_rows b hRQ hRT hQT]
  set q := 1 - p with hq
  have hq0 : 0 < q := by linarith
  have hq1 : q ≤ 1 := by linarith
  set k1 := R.card
  set k2 := Q.card
  set t := T.card
  have hsize : k1 + k2 + t ≤ n := by
    have h1 := card_le_univ (R ∪ Q ∪ T)
    rw [card_union_of_disjoint (disjoint_union_left.2 ⟨hRT, hQT⟩),
      card_union_of_disjoint hRQ, Fintype.card_fin] at h1
    exact h1
  have hc1 : p ≤ 1 - q ^ k1 := by
    have : q ^ k1 ≤ q := pow_le_of_le_one hq0.le hq1 (by omega)
    linarith
  have hc2 : p ≤ 1 - q ^ k2 := by
    have : q ^ k2 ≤ q := pow_le_of_le_one hq0.le hq1 (by omega)
    linarith
  set c := (1 - q ^ k1) * (1 - q ^ k2) with hcdef
  have hc0 : p ^ 2 ≤ c := by rw [sq]; exact mul_le_mul hc1 hc2 hp0.le (by linarith)
  have hcpos : 0 < c := lt_of_lt_of_le (by positivity) hc0
  -- the powers of `q`
  have hexp : 2 * (k1 * k2) + t * (2 * k0) ≤
      (k2 + s069beta b 2 * t) * k1 + (k1 + s069beta b 3 * t) * k2 +
        (s069beta b 0 * k1 + s069beta b 1 * k2) * t := by
    have hs := s069_beta_sum hb
    have h0 : s069beta b 0 * k0 ≤ s069beta b 0 * k1 := Nat.mul_le_mul_left _ hR0
    have h1 : s069beta b 1 * k0 ≤ s069beta b 1 * k2 := Nat.mul_le_mul_left _ hQ0
    have h2 : s069beta b 2 * k0 ≤ s069beta b 2 * k1 := Nat.mul_le_mul_left _ hR0
    have h3 : s069beta b 3 * k0 ≤ s069beta b 3 * k2 := Nat.mul_le_mul_left _ hQ0
    have : 2 * k0 ≤ (s069beta b 0 + s069beta b 1 + s069beta b 2 + s069beta b 3) * k0 :=
      Nat.mul_le_mul_right _ hs
    nlinarith
  have hqpow : (q ^ (k2 + s069beta b 2 * t)) ^ k1 * (q ^ (k1 + s069beta b 3 * t)) ^ k2 *
      (q ^ (s069beta b 0 * k1 + s069beta b 1 * k2)) ^ t ≤
        (q ^ k2) ^ k1 * (q ^ k1) ^ k2 * (q ^ (2 * k0)) ^ t := by
    simp only [← pow_mul, ← pow_add]
    refine pow_le_pow_of_le_one hq0.le hq1 ?_
    nlinarith
  have hcpow : c ^ (n - k1 - k2 - t) ≤ c ^ (n - k1 - k2) / (p ^ 2) ^ t := by
    rw [le_div_iff₀ (by positivity)]
    have e : c ^ (n - k1 - k2) = c ^ (n - k1 - k2 - t) * c ^ t := by
      rw [← pow_add]; congr 1; omega
    rw [e]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc0 t) (by positivity)
  unfold s021F2
  rw [← hq, div_pow]
  have hA : 0 ≤ c ^ (n - k1 - k2 - t) := by positivity
  calc (q ^ (k2 + s069beta b 2 * t)) ^ k1 * (q ^ (k1 + s069beta b 3 * t)) ^ k2 *
        (q ^ (s069beta b 0 * k1 + s069beta b 1 * k2)) ^ t * c ^ (n - k1 - k2 - t)
      ≤ (q ^ k2) ^ k1 * (q ^ k1) ^ k2 * (q ^ (2 * k0)) ^ t * (c ^ (n - k1 - k2) / (p ^ 2) ^ t) :=
        mul_le_mul hqpow hcpow hA (by positivity)
    _ = (q ^ k2) ^ k1 * (q ^ k1) ^ k2 * c ^ (n - k1 - k2) *
          ((q ^ (2 * k0)) ^ t / (p ^ 2) ^ t) := by ring

end Rows

/-! ## The structure of a partition and the union bound -/

section Union

variable {S : Type*} [Fintype S] [DecidableEq S] {RF : S → S → Prop} [DecidableRel RF]
  {x r q t : S}

/-- The absence flags of the frame. -/
def s069b (RF : S → S → Prop) [DecidableRel RF] (r q t : S) : Fin 4 → Bool :=
  fun i => !decide (s069arr RF r q t i)

/-- The event for a triple `(R, Q, T)`. -/
def s069Ev {n : ℕ} (b : Fin 4 → Bool) (k0 : ℕ) (R Q T : Finset (Fin n)) (E : Config n) :
    Prop :=
  Disjoint R Q ∧ Disjoint R T ∧ Disjoint Q T ∧ 1 ≤ R.card ∧ 1 ≤ Q.card ∧ 1 ≤ T.card ∧
    k0 ≤ R.card ∧ k0 ≤ Q.card ∧ ∀ u, s069Row b R Q T u (fun i => E i.1 i.2)

/-- **The structure of a partition** outside `E_A`. -/
theorem s069_structure (hx : IsCentral RF x) (H : S069Hyp RF x r q t) {n : ℕ} {E : Config n}
    {f : Fin n → S} (hs : Function.Surjective f) (hf : IsPMorphism (rel E) RF f) (k0 : ℕ)
    (hEA : ¬ s017EA (Fin ((univ.filter fun y => y ≠ x).card - 1)) k0 E) :
    s069Ev (s069b RF r q t) k0 (univ.filter fun u => f u = r) (univ.filter fun u => f u = q)
      (univ.filter fun u => f u = t) E := by
  have hno : ∀ u v, ¬ RF (f u) (f v) → E u v = false := fun u v h => by
    by_contra h'
    exact h (hf.forth u v (by simpa [rel] using h'))
  have hyes : ∀ u w, RF (f u) w → ∃ v, f v = w ∧ E u v = true := fun u w h => by
    obtain ⟨v, huv, hv⟩ := hf.back u w h
    exact ⟨v, hv, huv⟩
  set R := univ.filter fun u => f u = r
  set Q := univ.filter fun u => f u = q
  set T := univ.filter fun u => f u = t
  have mR : ∀ u, u ∈ R ↔ f u = r := fun u => by simp [R]
  have mQ : ∀ u, u ∈ Q ↔ f u = q := fun u => by simp [Q]
  have mT : ∀ u, u ∈ T ↔ f u = t := fun u => by simp [T]
  have hpos : ∀ w, 1 ≤ (univ.filter fun u => f u = w).card := fun w => by
    obtain ⟨u, hu⟩ := hs w
    exact card_pos.2 ⟨u, by simp [hu]⟩
  have hdisj : ∀ a b : S, a ≠ b →
      Disjoint (univ.filter fun u => f u = a) (univ.filter fun u => f u = b) := fun a b hab =>
    disjoint_filter.2 fun u _ h1 h2 => hab (h1.symm.trans h2)
  refine ⟨hdisj _ _ H.hrq, hdisj _ _ H.hrt, hdisj _ _ H.hqt, hpos r, hpos q, hpos t,
    s018_cluster hx hs hf k0 hEA H.hrx H.hostr, s018_cluster hx hs hf k0 hEA H.hqx H.hostq,
    fun u => ?_⟩
  -- the row of `u`
  have hb : ∀ i, s069b RF r q t i = true ↔ ¬ s069arr RF r q t i := fun i => by
    simp [s069b]
  unfold s069Row
  by_cases huR : u ∈ R
  · simp only [huR, ↓reduceIte]
    have hfu := (mR u).1 huR
    intro v hv
    rw [mem_union] at hv
    rcases hv with hv | hv
    · exact hno u v (by rw [hfu, (mQ v).1 hv]; exact H.hnrq)
    · by_cases h2 : s069b RF r q t 2 = true
      · simp only [h2, ↓reduceIte] at hv
        exact hno u v (by rw [hfu, (mT v).1 hv]; exact (hb 2).1 h2)
      · simp only [h2] at hv; simp at hv
  · simp only [huR, ↓reduceIte]
    by_cases huQ : u ∈ Q
    · simp only [huQ, ↓reduceIte]
      have hfu := (mQ u).1 huQ
      intro v hv
      rw [mem_union] at hv
      rcases hv with hv | hv
      · exact hno u v (by rw [hfu, (mR v).1 hv]; exact H.hnqr)
      · by_cases h3 : s069b RF r q t 3 = true
        · simp only [h3, ↓reduceIte] at hv
          exact hno u v (by rw [hfu, (mT v).1 hv]; exact (hb 3).1 h3)
        · simp only [h3] at hv; simp at hv
    · simp only [huQ, ↓reduceIte]
      by_cases huT : u ∈ T
      · simp only [huT, ↓reduceIte]
        have hfu := (mT u).1 huT
        intro v hv
        rw [mem_union] at hv
        rcases hv with hv | hv
        · by_cases h0 : s069b RF r q t 0 = true
          · simp only [h0, ↓reduceIte] at hv
            exact hno u v (by rw [hfu, (mR v).1 hv]; exact (hb 0).1 h0)
          · simp only [h0] at hv; simp at hv
        · by_cases h1 : s069b RF r q t 1 = true
          · simp only [h1, ↓reduceIte] at hv
            exact hno u v (by rw [hfu, (mQ v).1 hv]; exact (hb 1).1 h1)
          · simp only [h1] at hv; simp at hv
      · simp only [huT, ↓reduceIte]
        have hr : RF (f u) r := by
          by_contra h
          rcases H.hNr (f u) h with h' | h'
          · exact huQ ((mQ u).2 h')
          · exact huT ((mT u).2 h')
        have hq : RF (f u) q := by
          by_contra h
          rcases H.hNq (f u) h with h' | h'
          · exact huR ((mR u).2 h')
          · exact huT ((mT u).2 h')
        obtain ⟨v, hv, hE⟩ := hyes u r hr
        obtain ⟨w, hw, hE'⟩ := hyes u q hq
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have := h v ((mR v).2 hv); simp_all
        · have := h w ((mQ w).2 hw); simp_all

/-- The probability of the event for one triple. -/
lemma s069_prob_ev {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {b : Fin 4 → Bool}
    (hb : ∃ i j : Fin 4, i ≠ j ∧ b i = true ∧ b j = true) (k0 : ℕ) {n : ℕ}
    (R Q T : Finset (Fin n)) :
    prob p (s069Ev b k0 R Q T) ≤
      if Disjoint R Q ∧ R.Nonempty ∧ Q.Nonempty then
        s021F2 p n R.card Q.card * ((1 - p) ^ (2 * k0) / p ^ 2) ^ T.card else 0 := by
  rw [prob_eq_pr]
  by_cases hc : Disjoint R Q ∧ Disjoint R T ∧ Disjoint Q T ∧ 1 ≤ R.card ∧ 1 ≤ Q.card ∧
      k0 ≤ R.card ∧ k0 ≤ Q.card
  · obtain ⟨hRQ, hRT, hQT, hR, hQ, hR0, hQ0⟩ := hc
    simp only [hRQ, card_pos.1 hR, card_pos.1 hQ, and_self, ↓reduceIte]
    refine (pr_mono hp0.le hp1.le fun x h => ?_).trans
      (s069_prod_le hp0 hp1 b hb hRQ hRT hQT hR hQ hR0 hQ0)
    exact h.2.2.2.2.2.2.2.2
  · have h0 : pr p (fun x : Fin n × Fin n → Bool => s069Ev b k0 R Q T fun u v => x (u, v)) = 0 := by
      have : (fun x : Fin n × Fin n → Bool => s069Ev b k0 R Q T fun u v => x (u, v)) =
          fun _ => False := by
        funext x
        refine propext ⟨fun h => hc ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
          h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩, False.elim⟩
      rw [this]
      unfold pr; simp
    rw [h0]
    split_ifs
    · refine mul_nonneg ?_ (by have : (0 : ℝ) < p := hp0; positivity)
      unfold s021F2
      have h1 : (1 - p) ^ R.card ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have h2 : (1 - p) ^ Q.card ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have : (0 : ℝ) ≤ 1 - (1 - p) ^ R.card := by linarith
      have : (0 : ℝ) ≤ 1 - (1 - p) ^ Q.card := by linarith
      have : (0 : ℝ) ≤ 1 - p := by linarith
      positivity
    · exact le_rfl

/-- **The union bound of Theorem 69**:
`Pr(𝒢_n ↠ ℱ) ≤ Pr(E_A) + (1 + q^{2k₀}/p²)^n · E[#pairs of type 2]`. -/
theorem s069_prob_le (hx : IsCentral RF x) (H : S069Hyp RF x r q t) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (k0 n : ℕ) :
    prob p (fun E : Config n => MapsOnto (rel E) RF) ≤
      prob p (fun E : Config n => s017EA (Fin ((univ.filter fun y => y ≠ x).card - 1)) k0 E) +
        (1 + (1 - p) ^ (2 * k0) / p ^ 2) ^ n * expectedPairs (n := n) p PairType2 := by
  classical
  set b := s069b RF r q t
  have hb : ∃ i j : Fin 4, i ≠ j ∧ b i = true ∧ b j = true := by
    obtain ⟨i, j, hij, hi, hj⟩ := H.hcut
    exact ⟨i, j, hij, by simp [b, s069b, hi], by simp [b, s069b, hj]⟩
  set y := (1 - p) ^ (2 * k0) / p ^ 2 with hy
  have hy0 : 0 ≤ y := by have : (0 : ℝ) ≤ 1 - p := by linarith
                         positivity
  set Trip := (univ : Finset (Finset (Fin n))) ×ˢ (univ : Finset (Finset (Fin n))) ×ˢ
    (univ : Finset (Finset (Fin n)))
  have hsub : ∀ E : Config n, MapsOnto (rel E) RF →
      s017EA (Fin ((univ.filter fun y => y ≠ x).card - 1)) k0 E ∨
        ∃ T ∈ Trip, s069Ev b k0 T.1 T.2.1 T.2.2 E := by
    intro E ⟨f, hs, hf⟩
    by_cases hEA : s017EA (Fin ((univ.filter fun y => y ≠ x).card - 1)) k0 E
    · exact Or.inl hEA
    · exact Or.inr ⟨((univ.filter fun u => f u = r), (univ.filter fun u => f u = q),
        (univ.filter fun u => f u = t)), by simp [Trip], s069_structure hx H hs hf k0 hEA⟩
  refine (prob_mono hp0.le hp1.le hsub).trans ((prob_or_le hp0.le hp1.le _ _).trans ?_)
  refine add_le_add le_rfl ((prob_exists_le hp0.le hp1.le Trip _).trans ?_)
  -- the sum over the triples
  have hF : ∀ R Q : Finset (Fin n), 0 ≤ (if Disjoint R Q ∧ R.Nonempty ∧ Q.Nonempty then
      s021F2 p n R.card Q.card else 0) := by
    intro R Q
    split_ifs
    · unfold s021F2
      have h1 : (1 - p) ^ R.card ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have h2 : (1 - p) ^ Q.card ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have : (0 : ℝ) ≤ 1 - (1 - p) ^ R.card := by linarith
      have : (0 : ℝ) ≤ 1 - (1 - p) ^ Q.card := by linarith
      have : (0 : ℝ) ≤ 1 - p := by linarith
      positivity
    · exact le_rfl
  have hT : ∑ T : Finset (Fin n), y ^ T.card = (1 + y) ^ n := by
    have := Finset.sum_pow_mul_eq_add_pow y (1 : ℝ) (univ : Finset (Fin n))
    simp only [one_pow, mul_one, card_univ, Fintype.card_fin, powerset_univ] at this
    rw [this, add_comm]
  calc ∑ T ∈ Trip, prob p (s069Ev b k0 T.1 T.2.1 T.2.2)
      ≤ ∑ T ∈ Trip, (if Disjoint T.1 T.2.1 ∧ T.1.Nonempty ∧ T.2.1.Nonempty then
          s021F2 p n T.1.card T.2.1.card else 0) * y ^ T.2.2.card := by
        refine sum_le_sum fun T _ => (s069_prob_ev hp0 hp1 hb k0 T.1 T.2.1 T.2.2).trans ?_
        split_ifs
        · rw [hy]
        · simp
    _ = ∑ R : Finset (Fin n), ∑ Q : Finset (Fin n), (if Disjoint R Q ∧ R.Nonempty ∧
          Q.Nonempty then s021F2 p n R.card Q.card else 0) * (1 + y) ^ n := by
        simp only [Trip, sum_product, ← mul_sum, hT]
    _ = (1 + y) ^ n * expectedPairs (n := n) p PairType2 := by
        rw [expectedPairs_eq, mul_sum]
        refine sum_congr rfl fun R _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun Q _ => ?_
        rw [s021_prob_type2, mul_comm]

end Union

/-! ## Theorem 69 -/

/-- `(1 + q^{2k₀}/p²)^n ≤ e^{1/p²}`. -/
lemma s069_factor_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m n : ℕ) (hn : 1 ≤ n) :
    (1 + (1 - p) ^ (2 * s017k0 p m n) / p ^ 2) ^ n ≤ Real.exp (1 / p ^ 2) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq := s066_qk0_le hp0 hp1 m n
  have hlam : (1 / 2 : ℝ) ≤ s017lam m := by
    unfold s017lam
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn1
  set k0 := s017k0 p m n
  clear_value k0
  have hq2 : (1 - p) ^ (2 * k0) ≤ 1 / n := by
    rw [pow_mul']
    have h0 : 0 ≤ (1 - p) ^ k0 := pow_nonneg (by linarith) _
    calc ((1 - p) ^ k0) ^ 2 ≤ (Real.exp (-(s017lam m * Real.log n))) ^ 2 :=
          pow_le_pow_left₀ h0 hq 2
      _ = Real.exp (-(2 * s017lam m) * Real.log n) := by rw [← Real.exp_natCast_mul]; ring_nf
      _ ≤ Real.exp (-Real.log n) := Real.exp_le_exp.2 (by nlinarith)
      _ = 1 / n := by rw [Real.exp_neg, Real.exp_log (by linarith), one_div]
  set y := (1 - p) ^ (2 * k0) / p ^ 2 with hy
  have hy0 : 0 ≤ y := div_nonneg (pow_nonneg (by linarith) _) (by positivity)
  have hny : (n : ℝ) * y ≤ 1 / p ^ 2 := by
    rw [hy, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc (n : ℝ) * (1 - p) ^ (2 * k0) ≤ n * (1 / n) :=
          mul_le_mul_of_nonneg_left hq2 (by positivity)
      _ = 1 := by field_simp
  calc (1 + y) ^ n ≤ Real.exp y ^ n := by
        refine pow_le_pow_left₀ (by positivity) ?_ n
        linarith [Real.add_one_le_exp y]
    _ = Real.exp (n * y) := by rw [← Real.exp_natCast_mul]
    _ ≤ Real.exp (1 / p ^ 2) := Real.exp_le_exp.2 hny

/-- **Theorem 69** (`thm:isolated-pair`): for every `0 < p < 1`, `ℱ` is absent. -/
theorem S069 {S : Type*} [Fintype S] [DecidableEq S] {RF : S → S → Prop} [DecidableRel RF]
    {x r q t : S} (hx : IsCentral RF x) (H : S069Hyp RF x r q t) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) : Absent p RF := by
  have hm1 : 1 ≤ (univ.filter fun y => y ≠ x).card := card_pos.2 ⟨r, by simp [H.hrx]⟩
  have hA := s066_EA_tendsto hp0 hp1 _ hm1
  have hP := (S022 hp0 hp1).2.1
  have hc := hA.add (hP.const_mul (Real.exp (1 / p ^ 2)))
  rw [mul_zero, add_zero] at hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    (Eventually.of_forall fun n => prob_nonneg hp0.le hp1.le _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine (s069_prob_le hx H hp0 hp1 (s017k0 p (univ.filter fun y => y ≠ x).card n) n).trans
    (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_right (s069_factor_le hp0 hp1 _ n hn)
    (expectedPairs_nonneg hp0.le hp1.le _)

end Modal.Random
