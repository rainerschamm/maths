import Mathlib

/-!
# S180: coinciding absent arrows for the chain with a hosted middle point

Monograph chapter 6, Lemma `lem:coinciding-hosted-middle` (S180); statement file
`thesis/statements/180-coinciding-arrows-hosted-middle.md`. The analogue of Lemma 78
(`Modal.S078.s078_coinciding`).

A configuration is a tuple `ω = (S, C, B, P_w, D)` of pairwise disjoint finite sets of points
(`S180Conf`, `S180Conf.Disj`). Its forbidden arrows (`s180Forb`) are the arrows `u → v` with
`u ∈ X`, `v ∈ Y` for a forbidden pair `X → Y` among `S → S`, `C → S`, `B → C`, `P_w → C`,
`B → D`. For a second configuration `ω'` write `x_{XY'} = |X ∩ Y'|`, `i = x_{SS'}`, `a` the sum
of the `x_{XY'}` over the 24 cells other than `S ∩ S'` (`s180A`), and `Λ` the number of arrows
forbidden for both.

**Lemma 180** (`s180_coinciding`). If `|S|, |C|, |B|, |P_w| ≤ M` and `|D| ≤ 2M`, and the same
for `ω'`, then `Λ ≤ i² + i a + 0.92 M a`.

Verified as stated (real `M`). The proof is the book's: `Λ` is at most the sum of the 25
products `x_{XX'} x_{YY'}` over pairs of forbidden pairs (`s180_lam_le`, an inequality, which
is all that is needed); the products with the factor `i` give `i² + i (x_{SC'} + x_{CS'} +
x_{CC'})`; the other products are split with the book's weights (0.30 for the source
`B ∩ B'`, 0.92 for `B ∩ P_w'`, `P_w ∩ B'`, `P_w ∩ P_w'`, 0.6 for the rows 5–8) and the rest
charged to the target cells with the class-size bounds; `linarith` checks the resulting
linear combination.
-/

namespace Modal.S180

open Finset

variable {V : Type*} [DecidableEq V]

/-- A configuration `(S, C, B, P_w, D)`. -/
structure S180Conf (V : Type*) where
  S : Finset V
  C : Finset V
  B : Finset V
  P : Finset V
  D : Finset V

/-- The five classes are pairwise disjoint. -/
def S180Conf.Disj (ω : S180Conf V) : Prop :=
  Disjoint ω.S ω.C ∧ Disjoint ω.S ω.B ∧ Disjoint ω.S ω.P ∧ Disjoint ω.S ω.D ∧
  Disjoint ω.C ω.B ∧ Disjoint ω.C ω.P ∧ Disjoint ω.C ω.D ∧ Disjoint ω.B ω.P ∧
  Disjoint ω.B ω.D ∧ Disjoint ω.P ω.D

/-- The forbidden arrows: `S × S ∪ C × S ∪ B × C ∪ P_w × C ∪ B × D`. -/
def s180Forb (ω : S180Conf V) : Finset (V × V) :=
  ω.S ×ˢ ω.S ∪ ω.C ×ˢ ω.S ∪ ω.B ×ˢ ω.C ∪ ω.P ×ˢ ω.C ∪ ω.B ×ˢ ω.D

/-- The classes of a configuration, in the order `S, C, B, P_w, D`. -/
def S180Conf.classes (ω : S180Conf V) : List (Finset V) := [ω.S, ω.C, ω.B, ω.P, ω.D]

/-- `a`: the sum of `|X ∩ Y'|` over the 24 cells other than `S ∩ S'`. -/
def s180A (ω ω' : S180Conf V) : ℕ :=
  (ω.classes.map fun X => (ω'.classes.map fun Y => (X ∩ Y).card).sum).sum - (ω.S ∩ ω'.S).card

/-! ## Counting -/

lemma s180_inter_union_le (A B C : Finset (V × V)) :
    ((A ∪ B) ∩ C).card ≤ (A ∩ C).card + (B ∩ C).card := by
  rw [union_inter_distrib_right]; exact card_union_le _ _

lemma s180_inter_union_le' (A B C : Finset (V × V)) :
    (A ∩ (B ∪ C)).card ≤ (A ∩ B).card + (A ∩ C).card := by
  rw [inter_union_distrib_left]; exact card_union_le _ _

lemma s180_prod (X Y X' Y' : Finset V) :
    ((X ×ˢ Y) ∩ (X' ×ˢ Y')).card = (X ∩ X').card * (Y ∩ Y').card := by
  rw [product_inter_product, card_product]

/-- Against one forbidden block `X × Y`, the forbidden arrows of `ω'` give five products. -/
lemma s180_row (X Y : Finset V) (ω' : S180Conf V) :
    ((X ×ˢ Y) ∩ s180Forb ω').card ≤
      (X ∩ ω'.S).card * (Y ∩ ω'.S).card + (X ∩ ω'.C).card * (Y ∩ ω'.S).card +
      (X ∩ ω'.B).card * (Y ∩ ω'.C).card + (X ∩ ω'.P).card * (Y ∩ ω'.C).card +
      (X ∩ ω'.B).card * (Y ∩ ω'.D).card := by
  unfold s180Forb
  have h1 := s180_inter_union_le' (X ×ˢ Y) (ω'.S ×ˢ ω'.S ∪ ω'.C ×ˢ ω'.S ∪ ω'.B ×ˢ ω'.C ∪
    ω'.P ×ˢ ω'.C) (ω'.B ×ˢ ω'.D)
  have h2 := s180_inter_union_le' (X ×ˢ Y) (ω'.S ×ˢ ω'.S ∪ ω'.C ×ˢ ω'.S ∪ ω'.B ×ˢ ω'.C)
    (ω'.P ×ˢ ω'.C)
  have h3 := s180_inter_union_le' (X ×ˢ Y) (ω'.S ×ˢ ω'.S ∪ ω'.C ×ˢ ω'.S) (ω'.B ×ˢ ω'.C)
  have h4 := s180_inter_union_le' (X ×ˢ Y) (ω'.S ×ˢ ω'.S) (ω'.C ×ˢ ω'.S)
  simp only [s180_prod] at h1 h2 h3 h4
  omega

/-- `Λ` is at most the sum of the 25 products (cells named `xy` for `X ∩ Y'`). -/
lemma s180_lam_le (ω ω' : S180Conf V) :
    (s180Forb ω ∩ s180Forb ω').card ≤
      ((ω.S ∩ ω'.S).card * (ω.S ∩ ω'.S).card + (ω.S ∩ ω'.C).card * (ω.S ∩ ω'.S).card +
      (ω.S ∩ ω'.B).card * (ω.S ∩ ω'.C).card + (ω.S ∩ ω'.P).card * (ω.S ∩ ω'.C).card +
      (ω.S ∩ ω'.B).card * (ω.S ∩ ω'.D).card) +
      ((ω.C ∩ ω'.S).card * (ω.S ∩ ω'.S).card + (ω.C ∩ ω'.C).card * (ω.S ∩ ω'.S).card +
      (ω.C ∩ ω'.B).card * (ω.S ∩ ω'.C).card + (ω.C ∩ ω'.P).card * (ω.S ∩ ω'.C).card +
      (ω.C ∩ ω'.B).card * (ω.S ∩ ω'.D).card) +
      ((ω.B ∩ ω'.S).card * (ω.C ∩ ω'.S).card + (ω.B ∩ ω'.C).card * (ω.C ∩ ω'.S).card +
      (ω.B ∩ ω'.B).card * (ω.C ∩ ω'.C).card + (ω.B ∩ ω'.P).card * (ω.C ∩ ω'.C).card +
      (ω.B ∩ ω'.B).card * (ω.C ∩ ω'.D).card) +
      ((ω.P ∩ ω'.S).card * (ω.C ∩ ω'.S).card + (ω.P ∩ ω'.C).card * (ω.C ∩ ω'.S).card +
      (ω.P ∩ ω'.B).card * (ω.C ∩ ω'.C).card + (ω.P ∩ ω'.P).card * (ω.C ∩ ω'.C).card +
      (ω.P ∩ ω'.B).card * (ω.C ∩ ω'.D).card) +
      ((ω.B ∩ ω'.S).card * (ω.D ∩ ω'.S).card + (ω.B ∩ ω'.C).card * (ω.D ∩ ω'.S).card +
      (ω.B ∩ ω'.B).card * (ω.D ∩ ω'.C).card + (ω.B ∩ ω'.P).card * (ω.D ∩ ω'.C).card +
      (ω.B ∩ ω'.B).card * (ω.D ∩ ω'.D).card) := by
  have h0 : s180Forb ω =
      ω.S ×ˢ ω.S ∪ ω.C ×ˢ ω.S ∪ ω.B ×ˢ ω.C ∪ ω.P ×ˢ ω.C ∪ ω.B ×ˢ ω.D := rfl
  rw [h0]
  have h1 := s180_inter_union_le (ω.S ×ˢ ω.S ∪ ω.C ×ˢ ω.S ∪ ω.B ×ˢ ω.C ∪ ω.P ×ˢ ω.C)
    (ω.B ×ˢ ω.D) (s180Forb ω')
  have h2 := s180_inter_union_le (ω.S ×ˢ ω.S ∪ ω.C ×ˢ ω.S ∪ ω.B ×ˢ ω.C) (ω.P ×ˢ ω.C)
    (s180Forb ω')
  have h3 := s180_inter_union_le (ω.S ×ˢ ω.S ∪ ω.C ×ˢ ω.S) (ω.B ×ˢ ω.C) (s180Forb ω')
  have h4 := s180_inter_union_le (ω.S ×ˢ ω.S) (ω.C ×ˢ ω.S) (s180Forb ω')
  have r1 := s180_row ω.S ω.S ω'
  have r2 := s180_row ω.C ω.S ω'
  have r3 := s180_row ω.B ω.C ω'
  have r4 := s180_row ω.P ω.C ω'
  have r5 := s180_row ω.B ω.D ω'
  omega

/-! ## Class sizes bound sums of cells -/

lemma s180_two (X A B : Finset V) (h : Disjoint A B) :
    (X ∩ A).card + (X ∩ B).card ≤ X.card := by
  rw [← card_union_of_disjoint (h.mono inter_subset_right inter_subset_right),
    ← inter_union_distrib_left]
  exact card_le_card inter_subset_left

lemma s180_two' (X A B : Finset V) (h : Disjoint A B) :
    (A ∩ X).card + (B ∩ X).card ≤ X.card := by
  rw [inter_comm A, inter_comm B]; exact s180_two X A B h

lemma s180_one (X A : Finset V) : (X ∩ A).card ≤ X.card := card_le_card inter_subset_left

lemma s180_one' (X A : Finset V) : (A ∩ X).card ≤ X.card := card_le_card inter_subset_right

/-! ## The arithmetic -/

/-- The arithmetic of Lemma 180, for the 25 cells as natural numbers (names `xy` for `X ∩ Y'`,
with `p` for `P_w`; `i` for `S ∩ S'`). `zS … zD'` are the class sizes. -/
lemma s180_real (i sc sb sp sd cs cc cb cp cd bs bc bb bp bd ps pc pb pp pd ds dc db dp dd
    zS zC zB zP zD zS' zC' zB' zP' Lam : ℕ) (M : ℝ)
    (hlam : Lam ≤ (i * i + sc * i + sb * sc + sp * sc + sb * sd) +
      (cs * i + cc * i + cb * sc + cp * sc + cb * sd) +
      (bs * cs + bc * cs + bb * cc + bp * cc + bb * cd) +
      (ps * cs + pc * cs + pb * cc + pp * cc + pb * cd) +
      (bs * ds + bc * ds + bb * dc + bp * dc + bb * dd))
    (k1 : cc + cd ≤ zC) (k2 : dc + dd ≤ zD) (k3 : bb + bp ≤ zB) (k4 : pb + pp ≤ zP)
    (k5 : bb + pb ≤ zB') (k6 : bc + pc ≤ zC') (k7 : bs + ps ≤ zS') (k8 : cs + ds ≤ zS')
    (k9 : cc + dc ≤ zC') (k10 : sc + sd ≤ zS) (k11 : cs ≤ zC) (k12 : bs + bc ≤ zB)
    (k13 : sb + cb ≤ zB') (k14 : sp + cp ≤ zP') (k15 : sc ≤ zC')
    (hS : (zS : ℝ) ≤ M) (hC : (zC : ℝ) ≤ M) (hB : (zB : ℝ) ≤ M) (hP : (zP : ℝ) ≤ M)
    (hD : (zD : ℝ) ≤ 2 * M) (hS' : (zS' : ℝ) ≤ M) (hC' : (zC' : ℝ) ≤ M)
    (hB' : (zB' : ℝ) ≤ M) (hP' : (zP' : ℝ) ≤ M) :
    (Lam : ℝ) ≤ (i : ℝ) ^ 2 + i * ((sc + sb + sp + sd + cs + cc + cb + cp + cd + bs + bc + bb +
      bp + bd + ps + pc + pb + pp + pd + ds + dc + db + dp + dd : ℕ) : ℝ) +
      0.92 * M * ((sc + sb + sp + sd + cs + cc + cb + cp + cd + bs + bc + bb + bp + bd + ps +
        pc + pb + pp + pd + ds + dc + db + dp + dd : ℕ) : ℝ) := by
  have hlamR : (Lam : ℝ) ≤ ((i * i + sc * i + sb * sc + sp * sc + sb * sd) +
      (cs * i + cc * i + cb * sc + cp * sc + cb * sd) +
      (bs * cs + bc * cs + bb * cc + bp * cc + bb * cd) +
      (ps * cs + pc * cs + pb * cc + pp * cc + pb * cd) +
      (bs * ds + bc * ds + bb * dc + bp * dc + bb * dd) : ℕ) := by exact_mod_cast hlam
  push_cast at hlamR ⊢
  have cR : ∀ {a b : ℕ}, a ≤ b → (a : ℝ) ≤ b := fun h => by exact_mod_cast h
  have k1' := cR k1; have k2' := cR k2; have k3' := cR k3; have k4' := cR k4
  have k5' := cR k5; have k6' := cR k6; have k7' := cR k7; have k8' := cR k8
  have k9' := cR k9; have k10' := cR k10; have k11' := cR k11; have k12' := cR k12
  have k13' := cR k13; have k14' := cR k14; have k15' := cR k15
  push_cast at k1' k2' k3' k4' k5' k6' k7' k8' k9' k10' k11' k12' k13' k14' k15'
  have n : ∀ a : ℕ, (0 : ℝ) ≤ a := fun a => Nat.cast_nonneg a
  -- the bounds of the rows (targets together)
  have T1 : (cc + cd + dc + dd : ℝ) ≤ 3 * M := by linarith
  have T2 : (cc + dc : ℝ) ≤ M := by linarith
  have T3 : (cc + cd : ℝ) ≤ M := by linarith
  have T4 : (cc : ℝ) ≤ M := by linarith [n cd]
  have T5 : (cs + ds : ℝ) ≤ M := by linarith
  have T6 : (sc + sd : ℝ) ≤ M := by linarith
  have T7 : (cs : ℝ) ≤ M := by linarith
  have T8 : (sc : ℝ) ≤ M := by linarith
  -- the bounds for the charges to the targets
  have Q1 : (bb + bp : ℝ) ≤ M := by linarith
  have Q2 : (pb + pp : ℝ) ≤ M := by linarith
  have Q3 : (bb : ℝ) ≤ M := by linarith [n bp]
  have Q4 : (bb + pb : ℝ) ≤ M := by linarith
  have Q5 : (bc + pc : ℝ) ≤ M := by linarith
  have Q6 : (bs + ps : ℝ) ≤ M := by linarith
  have Q7 : (bs + bc : ℝ) ≤ M := by linarith
  have Q8 : (sb + cb : ℝ) ≤ M := by linarith
  have Q9 : (sp + cp : ℝ) ≤ M := by linarith
  -- rows: the source times its targets is at most the source times the bound
  have r1 := mul_le_mul_of_nonneg_left T1 (n bb)
  have r2 := mul_le_mul_of_nonneg_left T2 (n bp)
  have r3 := mul_le_mul_of_nonneg_left T3 (n pb)
  have r4 := mul_le_mul_of_nonneg_left T4 (n pp)
  have r5a := mul_le_mul_of_nonneg_left T5 (n bs)
  have r5b := mul_le_mul_of_nonneg_left T5 (n bc)
  have r6a := mul_le_mul_of_nonneg_left T6 (n sb)
  have r6b := mul_le_mul_of_nonneg_left T6 (n cb)
  have r7a := mul_le_mul_of_nonneg_left T7 (n ps)
  have r7b := mul_le_mul_of_nonneg_left T7 (n pc)
  have r8a := mul_le_mul_of_nonneg_left T8 (n sp)
  have r8b := mul_le_mul_of_nonneg_left T8 (n cp)
  -- targets: the sources that charge them
  have c1 := mul_le_mul_of_nonneg_left Q1 (n cc)
  have c2 := mul_le_mul_of_nonneg_left Q2 (n cc)
  have c3 := mul_le_mul_of_nonneg_left Q3 (n cc)
  have c4 := mul_le_mul_of_nonneg_left Q4 (n cd)
  have c5 := mul_le_mul_of_nonneg_left Q1 (n dc)
  have c6 := mul_le_mul_of_nonneg_left Q3 (n dd)
  have c7 := mul_le_mul_of_nonneg_left Q5 (n cs)
  have c8 := mul_le_mul_of_nonneg_left Q6 (n cs)
  have c9 := mul_le_mul_of_nonneg_left Q7 (n ds)
  have c10 := mul_le_mul_of_nonneg_left Q8 (n sc)
  have c11 := mul_le_mul_of_nonneg_left Q9 (n sc)
  have c12 := mul_le_mul_of_nonneg_left Q8 (n sd)
  have z1 := mul_nonneg (n cd) (n pb)
  have z2 := mul_nonneg (n dc) (n bp)
  have hM : 0 ≤ M := le_trans (n zS) hS
  have pa := fun a : ℕ => mul_nonneg (n i) (n a)
  have pm := fun a : ℕ => mul_nonneg hM (n a)
  linarith [
    pa sc, pa sb, pa sp, pa sd, pa cs, pa cc, pa cb, pa cp, pa cd, pa bs, pa bc, pa bb, pa bp,
    pa bd, pa ps, pa pc, pa pb, pa pp, pa pd, pa ds, pa dc, pa db, pa dp, pa dd,
    pm sc, pm sb, pm sp, pm sd, pm cs, pm cc, pm cb, pm cp, pm cd, pm bs, pm bc, pm bb, pm bp,
    pm bd, pm ps, pm pc, pm pb, pm pp, pm pd, pm ds, pm dc, pm db, pm dp, pm dd]

/-! ## The lemma -/

/-- **Lemma 180.** For two configurations with `|S|, |C|, |B|, |P_w| ≤ M` and `|D| ≤ 2M`, the
number `Λ` of arrows forbidden for both satisfies `Λ ≤ i² + i a + 0.92 M a`. -/
theorem s180_coinciding (ω ω' : S180Conf V) (hω : ω.Disj) (hω' : ω'.Disj) (M : ℝ)
    (hS : (ω.S.card : ℝ) ≤ M) (hC : (ω.C.card : ℝ) ≤ M) (hB : (ω.B.card : ℝ) ≤ M)
    (hP : (ω.P.card : ℝ) ≤ M) (hD : (ω.D.card : ℝ) ≤ 2 * M)
    (hS' : (ω'.S.card : ℝ) ≤ M) (hC' : (ω'.C.card : ℝ) ≤ M) (hB' : (ω'.B.card : ℝ) ≤ M)
    (hP' : (ω'.P.card : ℝ) ≤ M) (_hD' : (ω'.D.card : ℝ) ≤ 2 * M) :
    ((s180Forb ω ∩ s180Forb ω').card : ℝ) ≤
      ((ω.S ∩ ω'.S).card : ℝ) ^ 2 + (ω.S ∩ ω'.S).card * s180A ω ω' +
        0.92 * M * s180A ω ω' := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := hω
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := hω'
  have ha : s180A ω ω' =
      (ω.S ∩ ω'.C).card + (ω.S ∩ ω'.B).card + (ω.S ∩ ω'.P).card + (ω.S ∩ ω'.D).card +
      (ω.C ∩ ω'.S).card + (ω.C ∩ ω'.C).card + (ω.C ∩ ω'.B).card + (ω.C ∩ ω'.P).card +
      (ω.C ∩ ω'.D).card +
      (ω.B ∩ ω'.S).card + (ω.B ∩ ω'.C).card + (ω.B ∩ ω'.B).card + (ω.B ∩ ω'.P).card +
      (ω.B ∩ ω'.D).card +
      (ω.P ∩ ω'.S).card + (ω.P ∩ ω'.C).card + (ω.P ∩ ω'.B).card + (ω.P ∩ ω'.P).card +
      (ω.P ∩ ω'.D).card +
      (ω.D ∩ ω'.S).card + (ω.D ∩ ω'.C).card + (ω.D ∩ ω'.B).card + (ω.D ∩ ω'.P).card +
      (ω.D ∩ ω'.D).card := by
    unfold s180A S180Conf.classes
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    omega
  rw [ha]
  exact s180_real _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ω.S.card ω.C.card ω.B.card ω.P.card ω.D.card ω'.S.card ω'.C.card ω'.B.card ω'.P.card _ M
    (s180_lam_le ω ω')
    (s180_two ω.C ω'.C ω'.D e7)
    (s180_two ω.D ω'.C ω'.D e7)
    (s180_two ω.B ω'.B ω'.P e8)
    (s180_two ω.P ω'.B ω'.P e8)
    (s180_two' ω'.B ω.B ω.P d8)
    (s180_two' ω'.C ω.B ω.P d8)
    (s180_two' ω'.S ω.B ω.P d8)
    (s180_two' ω'.S ω.C ω.D d7)
    (s180_two' ω'.C ω.C ω.D d7)
    (s180_two ω.S ω'.C ω'.D e7)
    (s180_one ω.C ω'.S)
    (s180_two ω.B ω'.S ω'.C e1)
    (s180_two' ω'.B ω.S ω.C d1)
    (s180_two' ω'.P ω.S ω.C d1)
    (s180_one' ω'.C ω.S)
    hS hC hB hP hD hS' hC' hB' hP'

end Modal.S180
