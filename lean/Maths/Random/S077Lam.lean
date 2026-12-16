import Mathlib

/-!
# S78: coinciding absent arrows of two chain configurations

Monograph chapter 6, section "Frame 30191 and mutual pairs", Lemma `lem:chain-coinciding` (S78).

A configuration is a tuple `ω = (S, C, P, Q, D)` of pairwise disjoint finite sets of points
(`S078Conf`, `S078Conf.Disj`). Its forbidden arrows (`s078Forb`) are the arrows `u → w` with
`u ∈ X`, `w ∈ Y` for a forbidden pair `X → Y` among `C → S`, `C → P`, `C → Q`, `P → D`, `S → S`.
For a second configuration `ω'` write `x_{XY'} = |X ∩ Y'|`, `i = x_{SS'}`, `a` the sum of the
`x_{XY'}` over the 24 cells other than `S ∩ S'` (`s078A`), and `Λ` the number of arrows forbidden
for both.

**Lemma 78** (`s078_coinciding`). If `|S|, |C|, |P|, |D| ≤ M` and `|S| + |P| + |Q| ≤ 2.41 M`,
and the same for `ω'`, then `Λ ≤ i² + i a + 0.92 M a`.

Verified as stated (real `M`, no lower bound on `M` needed). The proof is the book's: `Λ` is at
most the sum of the 25 products `x_{XX'} x_{YY'}` over pairs of forbidden pairs (`s078_lam_le`,
here an inequality, which is all that is needed); three products contain the factor `i`
besides `i²`; the remaining products are split with the book's weights `w` (0.38, 0.30, 0.38,
0.30, 0.28, 0.28, 0.38, 0.28 for rows 1–8) and charged to cells with the class-size bounds;
`linarith` checks the resulting linear combination of the product facts.
-/

namespace Modal.S078

open Finset

variable {V : Type*} [DecidableEq V]

/-- A configuration `(S, C, P, Q, D)`. -/
structure S078Conf (V : Type*) where
  S : Finset V
  C : Finset V
  P : Finset V
  Q : Finset V
  D : Finset V

/-- The five classes are pairwise disjoint. -/
def S078Conf.Disj (ω : S078Conf V) : Prop :=
  Disjoint ω.S ω.C ∧ Disjoint ω.S ω.P ∧ Disjoint ω.S ω.Q ∧ Disjoint ω.S ω.D ∧
  Disjoint ω.C ω.P ∧ Disjoint ω.C ω.Q ∧ Disjoint ω.C ω.D ∧ Disjoint ω.P ω.Q ∧
  Disjoint ω.P ω.D ∧ Disjoint ω.Q ω.D

/-- The forbidden arrows: `C × S ∪ C × P ∪ C × Q ∪ P × D ∪ S × S`. -/
def s078Forb (ω : S078Conf V) : Finset (V × V) :=
  ω.C ×ˢ ω.S ∪ ω.C ×ˢ ω.P ∪ ω.C ×ˢ ω.Q ∪ ω.P ×ˢ ω.D ∪ ω.S ×ˢ ω.S

/-- The classes of a configuration, in the order `S, C, P, Q, D`. -/
def S078Conf.classes (ω : S078Conf V) : List (Finset V) := [ω.S, ω.C, ω.P, ω.Q, ω.D]

/-- `a`: the sum of `|X ∩ Y'|` over the 24 cells other than `S ∩ S'`. -/
def s078A (ω ω' : S078Conf V) : ℕ :=
  (ω.classes.map fun X => (ω'.classes.map fun Y => (X ∩ Y).card).sum).sum - (ω.S ∩ ω'.S).card

/-! ## Counting -/

lemma s078_inter_union_le (A B C : Finset (V × V)) :
    ((A ∪ B) ∩ C).card ≤ (A ∩ C).card + (B ∩ C).card := by
  rw [union_inter_distrib_right]; exact card_union_le _ _

lemma s078_inter_union_le' (A B C : Finset (V × V)) :
    (A ∩ (B ∪ C)).card ≤ (A ∩ B).card + (A ∩ C).card := by
  rw [inter_union_distrib_left]; exact card_union_le _ _

lemma s078_prod (X Y X' Y' : Finset V) :
    ((X ×ˢ Y) ∩ (X' ×ˢ Y')).card = (X ∩ X').card * (Y ∩ Y').card := by
  rw [product_inter_product, card_product]

/-- Against one forbidden block `X × Y`, the forbidden arrows of `ω'` give five products. -/
lemma s078_row (X Y : Finset V) (ω' : S078Conf V) :
    ((X ×ˢ Y) ∩ s078Forb ω').card ≤
      (X ∩ ω'.C).card * (Y ∩ ω'.S).card + (X ∩ ω'.C).card * (Y ∩ ω'.P).card +
      (X ∩ ω'.C).card * (Y ∩ ω'.Q).card + (X ∩ ω'.P).card * (Y ∩ ω'.D).card +
      (X ∩ ω'.S).card * (Y ∩ ω'.S).card := by
  unfold s078Forb
  have h1 := s078_inter_union_le' (X ×ˢ Y) (ω'.C ×ˢ ω'.S ∪ ω'.C ×ˢ ω'.P ∪ ω'.C ×ˢ ω'.Q ∪
    ω'.P ×ˢ ω'.D) (ω'.S ×ˢ ω'.S)
  have h2 := s078_inter_union_le' (X ×ˢ Y) (ω'.C ×ˢ ω'.S ∪ ω'.C ×ˢ ω'.P ∪ ω'.C ×ˢ ω'.Q)
    (ω'.P ×ˢ ω'.D)
  have h3 := s078_inter_union_le' (X ×ˢ Y) (ω'.C ×ˢ ω'.S ∪ ω'.C ×ˢ ω'.P) (ω'.C ×ˢ ω'.Q)
  have h4 := s078_inter_union_le' (X ×ˢ Y) (ω'.C ×ˢ ω'.S) (ω'.C ×ˢ ω'.P)
  simp only [s078_prod] at h1 h2 h3 h4
  omega

/-- `Λ` is at most the sum of the 25 products. -/
lemma s078_lam_le (ω ω' : S078Conf V) :
    (s078Forb ω ∩ s078Forb ω').card ≤
      ((ω.C ∩ ω'.C).card * (ω.S ∩ ω'.S).card + (ω.C ∩ ω'.C).card * (ω.S ∩ ω'.P).card +
      (ω.C ∩ ω'.C).card * (ω.S ∩ ω'.Q).card + (ω.C ∩ ω'.P).card * (ω.S ∩ ω'.D).card +
      (ω.C ∩ ω'.S).card * (ω.S ∩ ω'.S).card) +
      ((ω.C ∩ ω'.C).card * (ω.P ∩ ω'.S).card + (ω.C ∩ ω'.C).card * (ω.P ∩ ω'.P).card +
      (ω.C ∩ ω'.C).card * (ω.P ∩ ω'.Q).card + (ω.C ∩ ω'.P).card * (ω.P ∩ ω'.D).card +
      (ω.C ∩ ω'.S).card * (ω.P ∩ ω'.S).card) +
      ((ω.C ∩ ω'.C).card * (ω.Q ∩ ω'.S).card + (ω.C ∩ ω'.C).card * (ω.Q ∩ ω'.P).card +
      (ω.C ∩ ω'.C).card * (ω.Q ∩ ω'.Q).card + (ω.C ∩ ω'.P).card * (ω.Q ∩ ω'.D).card +
      (ω.C ∩ ω'.S).card * (ω.Q ∩ ω'.S).card) +
      ((ω.P ∩ ω'.C).card * (ω.D ∩ ω'.S).card + (ω.P ∩ ω'.C).card * (ω.D ∩ ω'.P).card +
      (ω.P ∩ ω'.C).card * (ω.D ∩ ω'.Q).card + (ω.P ∩ ω'.P).card * (ω.D ∩ ω'.D).card +
      (ω.P ∩ ω'.S).card * (ω.D ∩ ω'.S).card) +
      ((ω.S ∩ ω'.C).card * (ω.S ∩ ω'.S).card + (ω.S ∩ ω'.C).card * (ω.S ∩ ω'.P).card +
      (ω.S ∩ ω'.C).card * (ω.S ∩ ω'.Q).card + (ω.S ∩ ω'.P).card * (ω.S ∩ ω'.D).card +
      (ω.S ∩ ω'.S).card * (ω.S ∩ ω'.S).card) := by
  have h0 : s078Forb ω =
      ω.C ×ˢ ω.S ∪ ω.C ×ˢ ω.P ∪ ω.C ×ˢ ω.Q ∪ ω.P ×ˢ ω.D ∪ ω.S ×ˢ ω.S := rfl
  rw [h0]
  have h1 := s078_inter_union_le (ω.C ×ˢ ω.S ∪ ω.C ×ˢ ω.P ∪ ω.C ×ˢ ω.Q ∪ ω.P ×ˢ ω.D)
    (ω.S ×ˢ ω.S) (s078Forb ω')
  have h2 := s078_inter_union_le (ω.C ×ˢ ω.S ∪ ω.C ×ˢ ω.P ∪ ω.C ×ˢ ω.Q) (ω.P ×ˢ ω.D) (s078Forb ω')
  have h3 := s078_inter_union_le (ω.C ×ˢ ω.S ∪ ω.C ×ˢ ω.P) (ω.C ×ˢ ω.Q) (s078Forb ω')
  have h4 := s078_inter_union_le (ω.C ×ˢ ω.S) (ω.C ×ˢ ω.P) (s078Forb ω')
  have r1 := s078_row ω.C ω.S ω'
  have r2 := s078_row ω.C ω.P ω'
  have r3 := s078_row ω.C ω.Q ω'
  have r4 := s078_row ω.P ω.D ω'
  have r5 := s078_row ω.S ω.S ω'
  omega

/-! ## Class sizes bound sums of cells -/

lemma s078_two (X A B : Finset V) (h : Disjoint A B) :
    (X ∩ A).card + (X ∩ B).card ≤ X.card := by
  rw [← card_union_of_disjoint (h.mono inter_subset_right inter_subset_right),
    ← inter_union_distrib_left]
  exact card_le_card inter_subset_left

lemma s078_three (X A B C : Finset V) (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) : (X ∩ A).card + (X ∩ B).card + (X ∩ C).card ≤ X.card := by
  have h := s078_two X (A ∪ B) C (disjoint_union_left.2 ⟨hAC, hBC⟩)
  rw [inter_union_distrib_left, card_union_of_disjoint
    (hAB.mono inter_subset_right inter_subset_right)] at h
  exact h

lemma s078_two' (X A B : Finset V) (h : Disjoint A B) :
    (A ∩ X).card + (B ∩ X).card ≤ X.card := by
  rw [inter_comm A, inter_comm B]; exact s078_two X A B h

lemma s078_three' (X A B C : Finset V) (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) : (A ∩ X).card + (B ∩ X).card + (C ∩ X).card ≤ X.card := by
  rw [inter_comm A, inter_comm B, inter_comm C]; exact s078_three X A B C hAB hAC hBC

lemma s078_one (X A : Finset V) : (X ∩ A).card ≤ X.card := card_le_card inter_subset_left

/-! ## The arithmetic -/

/-- The arithmetic of Lemma 78, for the 25 cells as natural numbers (names `xy` for `X ∩ Y'`).
`zS … zD'` are the class sizes. -/
lemma s078_real (i sc sp sq sd cs cc cp cq cd ps pc pp pq pd qs qc qp qq qd ds dc dp dq dd
    zS zC zP zQ zD zS' zC' zP' zD' Lam : ℕ) (M : ℝ)
    (hlam : Lam ≤ (cc * i + cc * sp + cc * sq + cp * sd + cs * i) +
      (cc * ps + cc * pp + cc * pq + cp * pd + cs * ps) +
      (cc * qs + cc * qp + cc * qq + cp * qd + cs * qs) +
      (pc * ds + pc * dp + pc * dq + pp * dd + ps * ds) +
      (sc * i + sc * sp + sc * sq + sp * sd + i * i))
    (b1 : cc + cs ≤ zC) (b2 : cc + sc ≤ zC') (b3 : cp + sp ≤ zP') (b4 : pc + ps ≤ zP)
    (u1 : sp + sq ≤ zS) (u2 : ps + pp + pq ≤ zP) (u3 : qs + qp + qq ≤ zQ)
    (t2 : sd + pd + qd ≤ zD') (t3 : ps + qs ≤ zS') (t4 : ds + dp + dq ≤ zD)
    (t5 : dd ≤ zD) (t8 : sd ≤ zS)
    (hS : (zS : ℝ) ≤ M) (hC : (zC : ℝ) ≤ M) (hP : (zP : ℝ) ≤ M) (hD : (zD : ℝ) ≤ M)
    (hSPQ : (zS + zP + zQ : ℝ) ≤ 2.41 * M) (hS' : (zS' : ℝ) ≤ M) (hC' : (zC' : ℝ) ≤ M)
    (hP' : (zP' : ℝ) ≤ M) (hD' : (zD' : ℝ) ≤ M) :
    (Lam : ℝ) ≤ (i : ℝ) ^ 2 + i * ((sc + sp + sq + sd + cs + cc + cp + cq + cd + ps + pc + pp +
      pq + pd + qs + qc + qp + qq + qd + ds + dc + dp + dq + dd : ℕ) : ℝ) +
      0.92 * M * ((sc + sp + sq + sd + cs + cc + cp + cq + cd + ps + pc + pp + pq + pd + qs + qc +
        qp + qq + qd + ds + dc + dp + dq + dd : ℕ) : ℝ) := by
  have hlamR : (Lam : ℝ) ≤ ((cc * i + cc * sp + cc * sq + cp * sd + cs * i) +
      (cc * ps + cc * pp + cc * pq + cp * pd + cs * ps) +
      (cc * qs + cc * qp + cc * qq + cp * qd + cs * qs) +
      (pc * ds + pc * dp + pc * dq + pp * dd + ps * ds) +
      (sc * i + sc * sp + sc * sq + sp * sd + i * i) : ℕ) := by exact_mod_cast hlam
  push_cast at hlamR ⊢
  have cR : ∀ {a b : ℕ}, a ≤ b → (a : ℝ) ≤ b := fun h => by exact_mod_cast h
  have b1' := cR b1; have b2' := cR b2; have b3' := cR b3; have b4' := cR b4
  have u1' := cR u1; have u2' := cR u2; have u3' := cR u3; have t2' := cR t2
  have t3' := cR t3; have t4' := cR t4; have t5' := cR t5; have t8' := cR t8
  push_cast at b1' b2' b3' b4' u1' u2' u3' t2' t3' t4' t5' t8'
  have n : ∀ a : ℕ, (0 : ℝ) ≤ a := fun a => Nat.cast_nonneg a
  -- the bounds `B` of the rows, in units of `M`
  have T1 : (sp + sq + (ps + pp + pq) + (qs + qp + qq) : ℝ) ≤ 2.41 * M := by linarith
  have T2 : (sd + pd + qd : ℝ) ≤ M := by linarith
  have T3 : (ps + qs : ℝ) ≤ M := by linarith
  have T4 : (ds + dp + dq : ℝ) ≤ M := by linarith
  have T5 : (dd : ℝ) ≤ M := by linarith
  have T6 : (ds : ℝ) ≤ M := by linarith [n dp, n dq]
  have T7 : (sp + sq : ℝ) ≤ M := by linarith
  have T8 : (sd : ℝ) ≤ M := by linarith
  have B1 : (cc + cs : ℝ) ≤ M := by linarith
  have B2 : (cc + sc : ℝ) ≤ M := by linarith
  have B3 : (cp + sp : ℝ) ≤ M := by linarith
  have B4 : (pc + ps : ℝ) ≤ M := by linarith
  have Bcc : (cc : ℝ) ≤ M := by linarith [n cs]
  have Bcp : (cp : ℝ) ≤ M := by linarith [n sp]
  have Bpc : (pc : ℝ) ≤ M := by linarith [n ps]
  have Bpp : (pp : ℝ) ≤ M := by linarith [n ps, n pq]
  -- rows: the source times its targets is at most the source times the bound
  have r1 := mul_le_mul_of_nonneg_left T1 (n cc)
  have r2 := mul_le_mul_of_nonneg_left T2 (n cp)
  have r3 := mul_le_mul_of_nonneg_left T3 (n cs)
  have r4 := mul_le_mul_of_nonneg_left T4 (n pc)
  have r5 := mul_le_mul_of_nonneg_left T5 (n pp)
  have r6 := mul_le_mul_of_nonneg_left T6 (n ps)
  have r7 := mul_le_mul_of_nonneg_left T7 (n sc)
  have r8 := mul_le_mul_of_nonneg_left T8 (n sp)
  -- targets: the sources that charge them
  have c_pp := mul_le_mul_of_nonneg_left Bcc (n pp)
  have c_ps := mul_le_mul_of_nonneg_left B1 (n ps)
  have c_sp := mul_le_mul_of_nonneg_left B2 (n sp)
  have c_sq := mul_le_mul_of_nonneg_left B2 (n sq)
  have c_qs := mul_le_mul_of_nonneg_left B1 (n qs)
  have c_pq := mul_le_mul_of_nonneg_left Bcc (n pq)
  have c_qp := mul_le_mul_of_nonneg_left Bcc (n qp)
  have c_qq := mul_le_mul_of_nonneg_left Bcc (n qq)
  have c_sd := mul_le_mul_of_nonneg_left B3 (n sd)
  have c_pd := mul_le_mul_of_nonneg_left Bcp (n pd)
  have c_qd := mul_le_mul_of_nonneg_left Bcp (n qd)
  have c_ds := mul_le_mul_of_nonneg_left B4 (n ds)
  have c_dp := mul_le_mul_of_nonneg_left Bpc (n dp)
  have c_dq := mul_le_mul_of_nonneg_left Bpc (n dq)
  have c_dd := mul_le_mul_of_nonneg_left Bpp (n dd)
  have z1 := mul_nonneg (n cp) (n sd)
  have z2 := mul_nonneg (n pc) (n ds)
  have z3 := mul_nonneg (n sp) (n sd)
  have z4 := mul_nonneg (n ps) (n ds)
  have hM : 0 ≤ M := le_trans (n zS) hS
  have pa := fun a : ℕ => mul_nonneg (n i) (n a)
  have pm := fun a : ℕ => mul_nonneg hM (n a)
  linarith [
    pa sc, pa sp, pa sq, pa sd, pa cs, pa cc, pa cp, pa cq, pa cd, pa ps, pa pc, pa pp, pa pq,
    pa pd, pa qs, pa qc, pa qp, pa qq, pa qd, pa ds, pa dc, pa dp, pa dq, pa dd,
    pm sc, pm sp, pm sq, pm sd, pm cs, pm cc, pm cp, pm cq, pm cd, pm ps, pm pc, pm pp, pm pq,
    pm pd, pm qs, pm qc, pm qp, pm qq, pm qd, pm ds, pm dc, pm dp, pm dq, pm dd]

/-! ## The lemma -/

/-- **Lemma 78.** For two configurations with `|S|, |C|, |P|, |D| ≤ M` and
`|S| + |P| + |Q| ≤ 2.41 M`, the number `Λ` of arrows forbidden for both satisfies
`Λ ≤ i² + i a + 0.92 M a`. -/
theorem s078_coinciding (ω ω' : S078Conf V) (hω : ω.Disj) (hω' : ω'.Disj) (M : ℝ)
    (hS : (ω.S.card : ℝ) ≤ M) (hC : (ω.C.card : ℝ) ≤ M) (hP : (ω.P.card : ℝ) ≤ M)
    (hD : (ω.D.card : ℝ) ≤ M) (hSPQ : (ω.S.card + ω.P.card + ω.Q.card : ℝ) ≤ 2.41 * M)
    (hS' : (ω'.S.card : ℝ) ≤ M) (hC' : (ω'.C.card : ℝ) ≤ M) (hP' : (ω'.P.card : ℝ) ≤ M)
    (hD' : (ω'.D.card : ℝ) ≤ M) (_hSPQ' : (ω'.S.card + ω'.P.card + ω'.Q.card : ℝ) ≤ 2.41 * M) :
    ((s078Forb ω ∩ s078Forb ω').card : ℝ) ≤
      ((ω.S ∩ ω'.S).card : ℝ) ^ 2 + (ω.S ∩ ω'.S).card * s078A ω ω' +
        0.92 * M * s078A ω ω' := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := hω
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := hω'
  have ha : s078A ω ω' =
      (ω.S ∩ ω'.C).card + (ω.S ∩ ω'.P).card + (ω.S ∩ ω'.Q).card + (ω.S ∩ ω'.D).card +
      (ω.C ∩ ω'.S).card + (ω.C ∩ ω'.C).card + (ω.C ∩ ω'.P).card + (ω.C ∩ ω'.Q).card +
      (ω.C ∩ ω'.D).card +
      (ω.P ∩ ω'.S).card + (ω.P ∩ ω'.C).card + (ω.P ∩ ω'.P).card + (ω.P ∩ ω'.Q).card +
      (ω.P ∩ ω'.D).card +
      (ω.Q ∩ ω'.S).card + (ω.Q ∩ ω'.C).card + (ω.Q ∩ ω'.P).card + (ω.Q ∩ ω'.Q).card +
      (ω.Q ∩ ω'.D).card +
      (ω.D ∩ ω'.S).card + (ω.D ∩ ω'.C).card + (ω.D ∩ ω'.P).card + (ω.D ∩ ω'.Q).card +
      (ω.D ∩ ω'.D).card := by
    unfold s078A S078Conf.classes
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    omega
  rw [ha]
  exact s078_real _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ω.S.card ω.C.card ω.P.card ω.Q.card ω.D.card ω'.S.card ω'.C.card ω'.P.card ω'.D.card _ M
    (s078_lam_le ω ω')
    (s078_two ω.C ω'.C ω'.S (disjoint_comm.1 e1))
    (s078_two' ω'.C ω.C ω.S (disjoint_comm.1 d1))
    (s078_two' ω'.P ω.C ω.S (disjoint_comm.1 d1))
    (s078_two ω.P ω'.C ω'.S (disjoint_comm.1 e1))
    (s078_two ω.S ω'.P ω'.Q e8)
    (s078_three ω.P ω'.S ω'.P ω'.Q e2 e3 e8)
    (s078_three ω.Q ω'.S ω'.P ω'.Q e2 e3 e8)
    (s078_three' ω'.D ω.S ω.P ω.Q d2 d3 d8)
    (s078_two' ω'.S ω.P ω.Q d8)
    (s078_three ω.D ω'.S ω'.P ω'.Q e2 e3 e8)
    (s078_one ω.D ω'.D) (s078_one ω.S ω'.D)
    hS hC hP hD hSPQ hS' hC' hP' hD'

end Modal.S078
