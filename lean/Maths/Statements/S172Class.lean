import Maths.Statements.S172Label
import Maths.Statements.S175Count

/-!
# S172, (b) for classes (monograph Theorem 10.21, `thm:almost-no-axiom-frames`)

Classes are taken up to relabelling the non-central points: `s172Cls P` is the setoid on the
frames with property `P` (a subtype of `Fin k × Fin k → Bool`) with `e ~ e'` iff
`s175Relabel σ e = e'` for some permutation `σ` of `Fin k`; `Nat.card (Quotient (s172Cls P))`
is the number of classes of `P`-frames. `z_k = 2^{-⌊log₂ ⌊log₂ k⌋⌋}` as in `S172Label.lean`.

* `S172b_classes`: for every `0 < p < 1` and `⌊log₂ ⌊log₂ k⌋⌋ ≥ 32`, the number `N` of classes
  of axiom frames satisfies `N · k! ≤ 22 z_k 2^{k²}` (the book's `o(2^{k²}/k!)`), and `N` divided
  by the number of all classes is at most `22 z_k`; this share tends to `0`.
* `S172b_classes_loops`: the same for the frames with all loops present, with `2^{k(k-1)}`
  (the book's `o(2^{k(k-1)}/k!)`).

**Proof.** The book's Burnside argument, organised slightly differently.
`s172_burnside`: `#classes(P) · k! = ∑_σ #{P-frames fixed by σ}` (Mathlib's Burnside lemma for
the action `s172Act` on the subtype, `s172_cls_eq`). So `#classes(A) k! ≤ |A| + ∑_{σ≠1}|Fix_X σ|`
and `#classes(X) k! ≥ |X|` (`s172_classes_gen`, for `A ⊆ X` invariant and `X` depending only
on the loops: all frames, or all loops present). The fixed-point bound differs from the book's
orbit count: for `σ ≠ 1` a set `M` of moved points with `σ⁻¹M ∩ M = ∅` and
`|supp σ| ≤ 3|M|` exists (`s172_exists_M`, a maximal such set), and a frame fixed by `σ` is
determined by its arrows outside the rows of `M`, so `|Fix_X σ| ≤ |X| 2^{-(k-1)|M|}`
(`s172_fix_le`); the book: `c(σ) ≤ N - m(k-1)/2` with `m = |supp σ|`. With
`y = 2^{-⌊(k-1)/3⌋}`, at most `k^{|S|}` permutations have support `S` (`s172_card_support`), so
`∑_{σ≠1}|Fix_X σ| ≤ |X| ((ky+1)^k - 1)` (`s172_sum_fix_le`, `s172_sum_support`), and
`(ky+1)^k - 1 ≤ 2 z_k` for `⌊log₂ ⌊log₂ k⌋⌋ ≥ 32` (`s172_eps_le`); the book:
`ε_k ≤ ∑_{m≥2} k^m 2^{-m(k-1)/2}`. Invariance of axiom frames under relabelling:
`s172_inv_axiom` (`s168Axiom.of_iso`).

**Not formalised.** The book's intermediate count of rigid classes (not needed for the bound).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Real Modal.Random

variable {k : ℕ}

/-! ## Relabelling -/

lemma s172_relabel_one (e : Fin k × Fin k → Bool) : s175Relabel 1 e = e := rfl

lemma s172_relabel_mul (σ τ : Equiv.Perm (Fin k)) (e : Fin k × Fin k → Bool) :
    s175Relabel (σ * τ) e = s175Relabel σ (s175Relabel τ e) := rfl

/-- Classes of frames with property `P` up to relabelling the non-central points. -/
def s172Cls (P : (Fin k × Fin k → Bool) → Prop) : Setoid {e // P e} where
  r x y := ∃ σ : Equiv.Perm (Fin k), s175Relabel σ x.1 = y.1
  iseqv := ⟨fun x => ⟨1, rfl⟩, fun ⟨σ, h⟩ => ⟨σ⁻¹, by
      rw [← h, ← s172_relabel_mul, inv_mul_cancel, s172_relabel_one]⟩,
    fun ⟨σ, h⟩ ⟨τ, h'⟩ => ⟨τ * σ, by rw [s172_relabel_mul, h, h']⟩⟩

/-- Relabelling invariance. -/
def s172Inv (P : (Fin k × Fin k → Bool) → Prop) : Prop :=
  ∀ σ e, P e → P (s175Relabel σ e)

/-- The action on the frames with an invariant property. -/
@[instance_reducible]
def s172Act (P : (Fin k × Fin k → Bool) → Prop) (hP : s172Inv P) :
    MulAction (Equiv.Perm (Fin k)) {e // P e} where
  smul σ x := ⟨s175Relabel σ x.1, hP σ x.1 x.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

lemma s172_cls_eq (P : (Fin k × Fin k → Bool) → Prop) (hP : s172Inv P) :
    s172Cls P = @MulAction.orbitRel _ _ _ (s172Act P hP) := by
  let := s172Act P hP
  ext x y
  change (∃ σ : Equiv.Perm (Fin k), s175Relabel σ x.1 = y.1) ↔ x ∈ MulAction.orbit _ y
  rw [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨σ, h⟩
    exact ⟨σ⁻¹, Subtype.ext (by
      change s175Relabel σ⁻¹ y.1 = x.1
      rw [← h, ← s172_relabel_mul, inv_mul_cancel, s172_relabel_one])⟩
  · rintro ⟨σ, h⟩
    refine ⟨σ⁻¹, ?_⟩
    have h' : s175Relabel σ y.1 = x.1 := congrArg Subtype.val h
    rw [← h', ← s172_relabel_mul, inv_mul_cancel, s172_relabel_one]

/-- Burnside's lemma for the frames with an invariant property. -/
lemma s172_burnside (P : (Fin k × Fin k → Bool) → Prop) [DecidablePred P] (hP : s172Inv P) :
    (Nat.card (Quotient (s172Cls P)) : ℝ) * (k.factorial : ℝ) =
      ∑ σ : Equiv.Perm (Fin k),
        ((univ.filter fun e : Fin k × Fin k → Bool => P e ∧ s175Relabel σ e = e).card : ℝ) := by
  classical
  let := s172Act P hP
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Equiv.Perm (Fin k))
    {e // P e}
  rw [s172_cls_eq P hP, Nat.card_eq_fintype_card]
  rw [Fintype.card_perm, Fintype.card_fin] at hB
  rw [← Nat.cast_mul, ← hB, Nat.cast_sum]
  refine sum_congr rfl fun σ _ => ?_
  congr 1
  rw [← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun x => ⟨x.1.1, x.1.2, congrArg Subtype.val x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, Subtype.ext x.2.2⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl }

/-! ## Invariance -/

lemma s172_inv_axiom {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    s172Inv fun e : Fin k × Fin k → Bool => s168Axiom p (s198Frame e) := by
  intro σ e h
  refine s168Axiom.of_iso hp0 hp1 (Equiv.optionCongr σ) ?_ h
  intro u v
  cases u <;> cases v <;> simp [s198Frame, s175Relabel]

lemma s172_inv_loops : s172Inv fun e : Fin k × Fin k → Bool => s172AllLoops e := by
  intro σ e h i
  exact h (σ.symm i)

lemma s172_inv_true : s172Inv fun _ : Fin k × Fin k → Bool => True := fun _ _ _ => trivial

lemma s172_inv_and {P Q : (Fin k × Fin k → Bool) → Prop} (hP : s172Inv P) (hQ : s172Inv Q) :
    s172Inv fun e => P e ∧ Q e := fun σ e h => ⟨hP σ e h.1, hQ σ e h.2⟩

/-! ## Fixed points -/

/-- A set `M` of moved points with `σ⁻¹ M ∩ M = ∅` and `|supp σ| ≤ 3|M|`. -/
lemma s172_exists_M (σ : Equiv.Perm (Fin k)) :
    ∃ M ⊆ σ.support, (∀ u ∈ M, σ.symm u ∉ M) ∧ σ.support.card ≤ 3 * M.card := by
  classical
  set F := σ.support.powerset.filter fun N => ∀ u ∈ N, σ.symm u ∉ N
  obtain ⟨M, hMF, hmax⟩ := F.exists_max_image card ⟨∅, by simp [F]⟩
  simp only [F, mem_filter, mem_powerset] at hMF
  refine ⟨M, hMF.1, hMF.2, ?_⟩
  have hsub : σ.support ⊆ M ∪ M.image σ ∪ M.image σ.symm := by
    intro u hu
    by_contra hn
    simp only [mem_union, mem_image, not_or, not_exists, not_and] at hn
    obtain ⟨⟨huM, hσ⟩, hσ'⟩ := hn
    have hu' : σ u ≠ u := Equiv.Perm.mem_support.1 hu
    have hins : insert u M ∈ F := by
      simp only [F, mem_filter, mem_powerset]
      refine ⟨insert_subset hu hMF.1, fun w hw => ?_⟩
      rw [mem_insert] at hw ⊢
      rintro (h | h)
      · rcases hw with rfl | hw
        · exact hu' (by have := congrArg σ h; simp at this; exact this.symm)
        · exact hσ' w hw h
      · rcases hw with rfl | hw
        · exact hσ _ h (by simp)
        · exact hMF.2 w hw h
    have := hmax _ hins
    rw [card_insert_of_notMem huM] at this
    omega
  calc σ.support.card ≤ (M ∪ M.image σ ∪ M.image σ.symm).card := card_le_card hsub
    _ ≤ M.card + M.card + M.card := by
        refine (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans
          (add_le_add le_rfl card_image_le)) card_image_le)
    _ = 3 * M.card := by ring

/-- The off-diagonal positions of the rows in `M`. -/
def s172Rows (M : Finset (Fin k)) : Finset (Fin k × Fin k) :=
  (M ×ˢ univ) \ M.image fun u => (u, u)

lemma s172_mem_rows {M : Finset (Fin k)} {u v : Fin k} :
    (u, v) ∈ s172Rows M ↔ u ∈ M ∧ u ≠ v := by
  unfold s172Rows
  simp only [mem_sdiff, mem_product, mem_univ, and_true, mem_image, Prod.mk.injEq, not_exists,
    not_and]
  constructor
  · rintro ⟨h, h'⟩; exact ⟨h, fun huv => h' u h rfl huv⟩
  · rintro ⟨h, h'⟩; exact ⟨h, fun w _ hw hw' => h' (hw.symm.trans hw')⟩

lemma s172_rows_card (M : Finset (Fin k)) : (s172Rows M).card = (k - 1) * M.card := by
  unfold s172Rows
  rw [card_sdiff_of_subset, card_product, card_univ, Fintype.card_fin,
    card_image_of_injective _ fun a b h => (Prod.ext_iff.1 h).1]
  · rcases k with _ | k
    · simp
    · rw [Nat.add_sub_cancel]; ring_nf; omega
  · intro x hx
    simp only [mem_image] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    simp [hu]

/-- Depends only on the loops. -/
def s172DiagOnly (X : (Fin k × Fin k → Bool) → Prop) : Prop :=
  ∀ e e', (∀ i, e (i, i) = e' (i, i)) → (X e ↔ X e')

/-- The fixed frames of `σ`: at most `|X| 2^{-(k-1)|M|}`. -/
lemma s172_fix_le {X : (Fin k × Fin k → Bool) → Prop} [DecidablePred X] (hX : s172DiagOnly X)
    (σ : Equiv.Perm (Fin k)) {M : Finset (Fin k)} (hM : ∀ u ∈ M, σ.symm u ∉ M) :
    ((univ.filter fun e : Fin k × Fin k → Bool => X e ∧ s175Relabel σ e = e).card : ℝ) ≤
      (univ.filter X).card * (1 / 2 : ℝ) ^ ((k - 1) * M.card) := by
  set φ : (Fin k × Fin k → Bool) → (Fin k × Fin k → Bool) := fun e ij =>
    if ij ∈ s172Rows M then false else e ij
  have hmaps : Set.MapsTo φ (univ.filter fun e : Fin k × Fin k → Bool =>
      X e ∧ s175Relabel σ e = e : Finset _)
      (univ.filter fun e : Fin k × Fin k → Bool => X e ∧ ∀ ij ∈ s172Rows M, e ij = false) := by
    intro e he
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at he ⊢
    refine ⟨(hX _ _ fun i => ?_).1 he.1, fun ij hij => by simp [φ, hij]⟩
    simp only [φ, s172_mem_rows, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
  have hinj : Set.InjOn φ (univ.filter fun e : Fin k × Fin k → Bool =>
      X e ∧ s175Relabel σ e = e : Finset _) := by
    intro e he e' he' h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at he he'
    have hoff : ∀ ij, ij ∉ s172Rows M → e ij = e' ij := fun ij hij => by
      have := congrFun h ij
      simpa [φ, hij] using this
    funext ⟨u, v⟩
    by_cases huv : (u, v) ∈ s172Rows M
    · have hu := (s172_mem_rows.1 huv).1
      have h1 : e (u, v) = e (σ.symm u, σ.symm v) := by
        conv_lhs => rw [← he.2]
        rfl
      have h2 : e' (u, v) = e' (σ.symm u, σ.symm v) := by
        conv_lhs => rw [← he'.2]
        rfl
      rw [h1, h2]
      exact hoff _ fun h' => hM u hu (s172_mem_rows.1 h').1
    · exact hoff _ huv
  have hcard := card_le_card_of_injOn φ hmaps hinj
  have hZ : ((univ.filter fun e : Fin k × Fin k → Bool =>
      X e ∧ ∀ ij ∈ s172Rows M, e ij = false).card : ℝ) =
      (univ.filter X).card * (1 / 2 : ℝ) ^ ((k - 1) * M.card) := by
    rw [s172_card_eq_pr, s172_card_eq_pr]
    have h1 : Random.DependsOn X (↑(s172Diag k) : Set (Fin k × Fin k)) := fun e e' h =>
      hX e e' fun i => h (i, i) (by simp [s172Diag])
    have h2 : Random.DependsOn (fun e : Fin k × Fin k → Bool => ∀ ij ∈ s172Rows M, e ij = false)
        (↑(s172Rows M) : Set (Fin k × Fin k)) := fun e e' h =>
      forall₂_congr fun ij hij => by rw [h ij hij]
    have hd : Disjoint (↑(s172Diag k) : Set (Fin k × Fin k)) ↑(s172Rows M) := by
      rw [Set.disjoint_left]
      rintro ⟨u, v⟩ h h'
      simp only [s172Diag, coe_image, coe_univ, Set.image_univ, Set.mem_range,
        Prod.mk.injEq] at h
      obtain ⟨i, rfl, rfl⟩ := h
      exact (s172_mem_rows.1 h').2 rfl
    rw [pr_and h1 h2 hd]
    have h3 := pr_allEq (p := (1 / 2 : ℝ)) (s172Rows M) (fun _ => false)
    rw [prod_congr rfl fun i _ => s172_af_half _, prod_const, s172_rows_card] at h3
    rw [h3]; ring
  rw [← hZ]
  exact_mod_cast hcard

/-! ## Summing over the permutations -/

/-- At most `k^{|S|}` permutations have support `S`. -/
lemma s172_card_support (S : Finset (Fin k)) :
    ((univ.filter fun σ : Equiv.Perm (Fin k) => σ.support = S).card : ℝ) ≤ (k : ℝ) ^ S.card := by
  have h := card_le_card_of_injOn (s := univ.filter fun σ : Equiv.Perm (Fin k) => σ.support = S)
    (t := (univ : Finset (S → Fin k))) (fun σ i => σ i) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
  · rw [card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at h
    exact_mod_cast h
  · intro σ hσ τ hτ h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ hτ
    ext x
    by_cases hx : x ∈ S
    · exact congrArg Fin.val (congrFun h ⟨x, hx⟩)
    · have h1 : σ x = x := by
        by_contra h'; exact hx (hσ ▸ Equiv.Perm.mem_support.2 h')
      have h2 : τ x = x := by
        by_contra h'; exact hx (hτ ▸ Equiv.Perm.mem_support.2 h')
      rw [h1, h2]

/-- `∑_{σ ≠ 1} y^{|supp σ|} ≤ (1 + k y)^k - 1`. -/
lemma s172_sum_support {y : ℝ} (hy : 0 ≤ y) :
    ∑ σ ∈ (univ : Finset (Equiv.Perm (Fin k))).erase 1, y ^ σ.support.card ≤
      (k * y + 1) ^ k - 1 := by
  classical
  have hall : ∑ σ : Equiv.Perm (Fin k), y ^ σ.support.card ≤ (k * y + 1) ^ k := by
    rw [← sum_fiberwise (s := univ) (g := fun σ : Equiv.Perm (Fin k) => σ.support)]
    calc ∑ S : Finset (Fin k), ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin k) => σ.support = S),
          y ^ σ.support.card
        = ∑ S : Finset (Fin k),
            ((univ.filter fun σ : Equiv.Perm (Fin k) => σ.support = S).card : ℝ) * y ^ S.card := by
          refine sum_congr rfl fun S _ => ?_
          rw [sum_congr rfl fun σ hσ => by rw [(mem_filter.1 hσ).2], sum_const, nsmul_eq_mul]
      _ ≤ ∑ S : Finset (Fin k), (k : ℝ) ^ S.card * y ^ S.card := by
          gcongr with S
          exact s172_card_support S
      _ = (k * y + 1) ^ k := by
          have := sum_pow_mul_eq_add_pow ((k : ℝ) * y) 1 (univ : Finset (Fin k))
          rw [card_univ, Fintype.card_fin] at this
          rw [← this, ← powerset_univ]
          refine sum_congr rfl fun S _ => ?_
          rw [one_pow, mul_one, mul_pow]
  have h1 : ∑ σ : Equiv.Perm (Fin k), y ^ σ.support.card =
      ∑ σ ∈ (univ : Finset (Equiv.Perm (Fin k))).erase 1, y ^ σ.support.card + 1 := by
    rw [← sum_erase_add _ _ (mem_univ 1)]
    simp
  linarith

/-- `ε_k := (k y + 1)^k - 1` with `y = 2^{-⌊(k-1)/3⌋}` bounds the fixed points. -/
noncomputable def s172Eps (k : ℕ) : ℝ := (k * (1 / 2 : ℝ) ^ ((k - 1) / 3) + 1) ^ k - 1

lemma s172_sum_fix_le {X : (Fin k × Fin k → Bool) → Prop} [DecidablePred X] (hX : s172DiagOnly X) :
    ∑ σ ∈ (univ : Finset (Equiv.Perm (Fin k))).erase 1,
      ((univ.filter fun e : Fin k × Fin k → Bool => X e ∧ s175Relabel σ e = e).card : ℝ) ≤
      (univ.filter X).card * s172Eps k := by
  set y := (1 / 2 : ℝ) ^ ((k - 1) / 3)
  have hy : 0 ≤ y := by positivity
  have hterm : ∀ σ : Equiv.Perm (Fin k),
      ((univ.filter fun e : Fin k × Fin k → Bool => X e ∧ s175Relabel σ e = e).card : ℝ) ≤
        (univ.filter X).card * y ^ σ.support.card := by
    intro σ
    obtain ⟨M, -, hM, hcard⟩ := s172_exists_M σ
    refine (s172_fix_le hX σ hM).trans ?_
    gcongr
    rw [← pow_mul]
    refine s172_half_le ?_
    calc (k - 1) / 3 * σ.support.card ≤ (k - 1) / 3 * (3 * M.card) := Nat.mul_le_mul_left _ hcard
      _ = (k - 1) / 3 * 3 * M.card := by ring
      _ ≤ (k - 1) * M.card := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  calc _ ≤ ∑ σ ∈ (univ : Finset (Equiv.Perm (Fin k))).erase 1,
        (univ.filter X).card * y ^ σ.support.card := sum_le_sum fun σ _ => hterm σ
    _ = (univ.filter X).card * ∑ σ ∈ (univ : Finset (Equiv.Perm (Fin k))).erase 1,
        y ^ σ.support.card := by rw [mul_sum]
    _ ≤ _ := by
        gcongr
        exact s172_sum_support hy

lemma s172_eps_le {k : ℕ} (hk : 32 ≤ Nat.log 2 (Nat.log 2 k)) : s172Eps k ≤ 2 * s172z k := by
  have h := s172_hyp_of hk
  obtain ⟨hk1, hk2, hl1, hl2, hc⟩ := id h
  set ℓ := Nat.log 2 k
  set c := Nat.log 2 ℓ
  have hl32 : 32 ≤ ℓ := by
    have := Nat.lt_pow_self (n := c) (a := 2) (by norm_num)
    omega
  have hbig := s172_big ℓ hl32
  set y := (1 / 2 : ℝ) ^ ((k - 1) / 3)
  set x := (k : ℝ) * (k * y)
  have hy : 0 ≤ y := by positivity
  -- `x ≤ 2^{-ℓ}`
  have hx : x ≤ (1 / 2 : ℝ) ^ c := by
    have hk' : (k : ℝ) ≤ 2 ^ (ℓ + 1) := by exact_mod_cast hk2.le
    have hdiv : 2 * ℓ + 2 + c ≤ (k - 1) / 3 := by
      have : c ≤ ℓ := by
        have := Nat.lt_pow_self (n := c) (a := 2) (by norm_num)
        omega
      omega
    calc x ≤ 2 ^ (ℓ + 1) * (2 ^ (ℓ + 1) * y) := by simp only [x]; gcongr
      _ = 2 ^ (2 * ℓ + 2) * y := by rw [← mul_assoc, ← pow_add]; ring_nf
      _ ≤ _ := s172_two_le_half hdiv
  have hz : (1 / 2 : ℝ) ^ c ≤ 1 / 2 := (s172_half_le (a := 1) (by omega)).trans_eq (pow_one _)
  have h1 : (k * y + 1) ^ k ≤ exp x := by
    calc (k * y + 1) ^ k ≤ exp (k * y) ^ k :=
          pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp ((k : ℝ) * y)]) _
      _ = exp x := by rw [← exp_natCast_mul]
  have h2 : exp x ≤ 1 / (1 - x) := s172_exp_le_inv (by linarith)
  have hx0 : 0 ≤ x := by positivity
  have h3 : 1 / (1 - x) ≤ 1 + 2 * x := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  unfold s172Eps s172z
  linarith

/-- The class counts for an invariant `A` inside an invariant `X` that depends only on loops. -/
theorem s172_classes_gen {X A : (Fin k × Fin k → Bool) → Prop} [DecidablePred X]
    [DecidablePred A]
    (hX : s172DiagOnly X) (hXi : s172Inv X) (hAi : s172Inv A) (hAX : ∀ e, A e → X e) :
    (Nat.card (Quotient (s172Cls A)) : ℝ) * k.factorial ≤
        (univ.filter A).card + (univ.filter X).card * s172Eps k ∧
      ((univ.filter X).card : ℝ) ≤ (Nat.card (Quotient (s172Cls X)) : ℝ) * k.factorial := by
  have hfix1 : ∀ P : (Fin k × Fin k → Bool) → Prop, ∀ [DecidablePred P],
      ((univ.filter fun e : Fin k × Fin k → Bool => P e ∧ s175Relabel 1 e = e).card : ℝ) =
        (univ.filter P).card := by
    intro P _
    congr 2
    exact filter_congr fun e _ => and_iff_left rfl
  constructor
  · rw [s172_burnside A hAi, ← sum_erase_add _ _ (mem_univ 1), hfix1 A]
    have hs := s172_sum_fix_le hX
    have hmono : ∑ σ ∈ (univ : Finset (Equiv.Perm (Fin k))).erase 1,
        ((univ.filter fun e : Fin k × Fin k → Bool => A e ∧ s175Relabel σ e = e).card : ℝ) ≤
        ∑ σ ∈ (univ : Finset (Equiv.Perm (Fin k))).erase 1,
        ((univ.filter fun e : Fin k × Fin k → Bool => X e ∧ s175Relabel σ e = e).card : ℝ) :=
      sum_le_sum fun σ _ => s172_card_mono fun e he => ⟨hAX e he.1, he.2⟩
    linarith
  · rw [s172_burnside X hXi, ← hfix1 X]
    exact single_le_sum (f := fun σ : Equiv.Perm (Fin k) =>
      ((univ.filter fun e : Fin k × Fin k → Bool => X e ∧ s175Relabel σ e = e).card : ℝ))
      (fun σ _ => by positivity) (mem_univ 1)

/-- The ratio of class counts from the two bounds. -/
lemma s172_ratio_of {a nA nX N f : ℝ} (hN : 0 < N) (hf : 0 < f) (hz : 0 ≤ 22 * a)
    (hA : nA * f ≤ 22 * a * N) (hX : N ≤ nX * f) : nA / nX ≤ 22 * a := by
  have hnX : 0 < nX := by
    by_contra h; push Not at h; nlinarith
  rw [div_le_iff₀ hnX]
  have : nA * f ≤ 22 * a * (nX * f) := hA.trans (mul_le_mul_of_nonneg_left hX hz)
  nlinarith

lemma s172_diag_true : s172DiagOnly fun _ : Fin k × Fin k → Bool => True :=
  fun _ _ _ => Iff.rfl

lemma s172_diag_loops : s172DiagOnly fun e : Fin k × Fin k → Bool => s172AllLoops e :=
  fun e e' h => forall_congr' fun i => by rw [h i]

open Classical in
/-- **(b), classes of all frames.** -/
theorem S172b_classes {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ k, 32 ≤ Nat.log 2 (Nat.log 2 k) →
      (Nat.card (Quotient (s172Cls fun e : Fin k × Fin k → Bool => s168Axiom p (s198Frame e))) :
        ℝ) * k.factorial ≤ 22 * s172z k * 2 ^ (k * k) ∧
      (Nat.card (Quotient (s172Cls fun e : Fin k × Fin k → Bool => s168Axiom p (s198Frame e))) :
        ℝ) / Nat.card (Quotient (s172Cls fun _ : Fin k × Fin k → Bool => True)) ≤
        22 * s172z k) ∧
    Filter.Tendsto (fun k => (Nat.card (Quotient (s172Cls fun e : Fin k × Fin k → Bool =>
        s168Axiom p (s198Frame e))) : ℝ) /
        Nat.card (Quotient (s172Cls fun _ : Fin k × Fin k → Bool => True)))
      Filter.atTop (nhds 0) := by
  have hb : ∀ k, 32 ≤ Nat.log 2 (Nat.log 2 k) →
      (Nat.card (Quotient (s172Cls fun e : Fin k × Fin k → Bool => s168Axiom p (s198Frame e))) :
        ℝ) * k.factorial ≤ 22 * s172z k * 2 ^ (k * k) ∧
      (Nat.card (Quotient (s172Cls fun e : Fin k × Fin k → Bool => s168Axiom p (s198Frame e))) :
        ℝ) / Nat.card (Quotient (s172Cls fun _ : Fin k × Fin k → Bool => True)) ≤
        22 * s172z k := by
    intro k hk
    obtain ⟨h1, h2⟩ := s172_classes_gen (k := k) s172_diag_true s172_inv_true
      (s172_inv_axiom hp0.le hp1.le) (fun _ _ => trivial)
    have hT : ((univ.filter fun _ : Fin k × Fin k → Bool => True).card : ℝ) = 2 ^ (k * k) := by
      rw [filter_true_of_mem (fun _ _ => trivial), card_univ, Fintype.card_fun,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      push_cast; ring
    rw [hT] at h1 h2
    have hA := (S172b_labelled hp0 hp1).1 k hk
    rw [div_le_iff₀ (by positivity)] at hA
    have hE := s172_eps_le hk
    have hN : (0 : ℝ) < 2 ^ (k * k) := by positivity
    have hz := s172z_nonneg k
    have hEN := mul_le_mul_of_nonneg_left hE hN.le
    have h3 : (Nat.card (Quotient (s172Cls fun e : Fin k × Fin k → Bool =>
        s168Axiom p (s198Frame e))) : ℝ) * k.factorial ≤ 22 * s172z k * 2 ^ (k * k) := by
      nlinarith
    exact ⟨h3, s172_ratio_of hN (by exact_mod_cast Nat.factorial_pos k) (by positivity) h3 h2⟩
  refine ⟨hb, ?_⟩
  have hz := (s172z_tendsto.const_mul 22)
  rw [mul_zero] at hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Filter.Eventually.of_forall fun k => by positivity) ?_
  exact s172_eventually_c.mono fun k hk => (hb k hk).2

open Classical in
/-- **(b), classes of the frames with all loops present.** -/
theorem S172b_classes_loops {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ k, 32 ≤ Nat.log 2 (Nat.log 2 k) →
      (Nat.card (Quotient (s172Cls fun e : Fin k × Fin k → Bool =>
        s172AllLoops e ∧ s168Axiom p (s198Frame e))) : ℝ) * k.factorial ≤
        22 * s172z k * 2 ^ (k * (k - 1)) ∧
      (Nat.card (Quotient (s172Cls fun e : Fin k × Fin k → Bool =>
        s172AllLoops e ∧ s168Axiom p (s198Frame e))) : ℝ) /
        Nat.card (Quotient (s172Cls fun e : Fin k × Fin k → Bool => s172AllLoops e)) ≤
        22 * s172z k) ∧
    Filter.Tendsto (fun k => (Nat.card (Quotient (s172Cls fun e : Fin k × Fin k → Bool =>
        s172AllLoops e ∧ s168Axiom p (s198Frame e))) : ℝ) /
        Nat.card (Quotient (s172Cls fun e : Fin k × Fin k → Bool => s172AllLoops e)))
      Filter.atTop (nhds 0) := by
  have hb : ∀ k, 32 ≤ Nat.log 2 (Nat.log 2 k) →
      (Nat.card (Quotient (s172Cls fun e : Fin k × Fin k → Bool =>
        s172AllLoops e ∧ s168Axiom p (s198Frame e))) : ℝ) * k.factorial ≤
        22 * s172z k * 2 ^ (k * (k - 1)) ∧
      (Nat.card (Quotient (s172Cls fun e : Fin k × Fin k → Bool =>
        s172AllLoops e ∧ s168Axiom p (s198Frame e))) : ℝ) /
        Nat.card (Quotient (s172Cls fun e : Fin k × Fin k → Bool => s172AllLoops e)) ≤
        22 * s172z k := by
    intro k hk
    obtain ⟨h1, h2⟩ := s172_classes_gen (k := k) s172_diag_loops s172_inv_loops
      (s172_inv_and s172_inv_loops (s172_inv_axiom hp0.le hp1.le)) (fun _ h => h.1)
    rw [s172_card_loops] at h1 h2
    have hA := (S172b_loops hp0 hp1).1 k hk
    rw [div_le_iff₀ (by positivity)] at hA
    have hE := s172_eps_le hk
    have hN : (0 : ℝ) < 2 ^ (k * (k - 1)) := by positivity
    have hz := s172z_nonneg k
    have hEN := mul_le_mul_of_nonneg_left hE hN.le
    have h3 : (Nat.card (Quotient (s172Cls fun e : Fin k × Fin k → Bool =>
        s172AllLoops e ∧ s168Axiom p (s198Frame e))) : ℝ) * k.factorial ≤
        22 * s172z k * 2 ^ (k * (k - 1)) := by
      nlinarith
    exact ⟨h3, s172_ratio_of hN (by exact_mod_cast Nat.factorial_pos k) (by positivity) h3 h2⟩
  refine ⟨hb, ?_⟩
  have hz := (s172z_tendsto.const_mul 22)
  rw [mul_zero] at hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Filter.Eventually.of_forall fun k => by positivity) ?_
  exact s172_eventually_c.mono fun k hk => (hb k hk).2

end Modal
