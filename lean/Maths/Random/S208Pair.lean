import Maths.Random.S208Prob

/-!
# S208/S210: the second moment over marked sets, for a fixed `n`

A *marked set* is `(S, w, j₀)` with `|S| = k`, `w ∈ S`, and `j₀ ∈ S \ {w}` if `g = 1` (`marks`:
the off-diagonal of `S` if `g`, else the diagonal `(w, w)`); there are `mk P k · C(n,k)` of them,
`mk = k(k-1)` or `k` (the book's `m_k`).

* `pr_pairG_le` (the book's "inside the sets" and "outside"): for two marked sets with
  `|S ∩ S'| = i`, `P(D_σ ∧ D_σ') ≤ b(i) = 2^{-(2k²-i²)} min(γ_i^{N'}, β^{N'})`, the bound `bnd` of
  Theorem 207 (`Maths/Random/S207Pair.lean`). The arrows inside `S` and `S'` are prescribed
  (possibly inconsistently), `2k² - i²` of them; for `v ∉ S ∪ S'` both exclusions together
  prescribe the arrows from `v` into `S ∪ S'` (`2k - i` of them), so
  `P(neither excluded) ≤ 1 - 2·2^{-(k+1)} + 2^{-(2k-i)} = γ_i`. The book computes the cases
  (`w = w'` or not, `E = x₀₀` or `x₁₀`, the impossible case) exactly; the common bound here covers
  all of them.
* `ex_YG_eq`, `ex_YG2_le`: `E[Y] = mk C(n,k) 2^{-k²} β^{n-k}`,
  `E[Y²] ≤ mk C(n,k) ∑_i C(k,i) C(n-k,k-i) mk b(i)`, so `E[Y²]/E[Y]² ≤ ratioR n k` of Theorem 207.
* `s208_fixed`: `P(𝒢 has no F(P)-partition) ≤ ratioR n k / (1 - ε)² - 1` for `2 ≤ k < n`, a
  natural `m < (n-k) p_min` and `ε = epsH n k m < 1` (the book's
  `P(Y** > 0) ≥ E[Y]² P(H | D)² / E[Y²]`).
-/

namespace Modal.S208

open Modal.Random Modal.S207 Finset

variable {n : ℕ} {P : Par}

/-! ## The pair bound -/

section pair

variable {S S' : Finset (Fin n)} {w w' j0 j0' : Fin n}

lemma dep_notExcl2 (hw : w ∈ S) (hw' : w' ∈ S') (v : Fin n) :
    Modal.Random.DependsOn (fun x => ¬ excl P S w v x ∧ ¬ excl P S' w' v x)
      ↑(Modal.S207.K2 S S' w w' v) := by
  intro x y h
  have hx1 : ∀ s ∈ S, x (v, s) = y (v, s) := fun s hs =>
    h _ (by simp [Modal.S207.K2, hs])
  have hx2 : ∀ s ∈ S', x (v, s) = y (v, s) := fun s hs =>
    h _ (by simp [Modal.S207.K2, hs])
  have hw1 : x (w, v) = y (w, v) := h _ (by simp [Modal.S207.K2])
  have hw2 : x (w', v) = y (w', v) := h _ (by simp [Modal.S207.K2])
  simp only [excl, hw1, hw2, hx1 w hw, hx2 w' hw']
  refine and_congr (not_congr (and_congr_right fun _ => and_congr_right fun _ =>
    forall₂_congr fun s hs => ?_)) (not_congr (and_congr_right fun _ => and_congr_right fun _ =>
    forall₂_congr fun s hs => ?_))
  · rw [hx1 s (mem_of_mem_erase hs)]
  · rw [hx2 s (mem_of_mem_erase hs)]

lemma pr_both_excl_le (hw : w ∈ S) (hw' : w' ∈ S') {v : Fin n} (hv : v ∉ S ∪ S') :
    pr (1 / 2) (fun x => excl P S w v x ∧ excl P S' w' v x) ≤ (1 / 2) ^ (S ∪ S').card := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set f : Fin n × Fin n → Bool := fun i => if i.2 = w ∨ i.2 = w' then P.aE else false
  refine (pr_mono hp hp1 (B := fun x : St n => ∀ i ∈ {v} ×ˢ (S ∪ S'), x i = f i)
    fun x hx => ?_).trans (le_of_eq ?_)
  · obtain ⟨⟨-, h2, h3⟩, ⟨-, h2', h3'⟩⟩ := hx
    rintro ⟨a, s⟩ hi
    simp only [mem_product, mem_singleton, mem_union] at hi
    obtain ⟨rfl, hs⟩ := hi
    simp only [f]
    by_cases hsw : s = w
    · subst hsw; simp [h2]
    by_cases hsw' : s = w'
    · subst hsw'; simp [h2']
    simp only [hsw, hsw', or_self, ↓reduceIte]
    rcases hs with hs | hs
    · exact h3 s (mem_erase.2 ⟨hsw, hs⟩)
    · exact h3' s (mem_erase.2 ⟨hsw', hs⟩)
  · rw [pr_allEq_half, card_product, card_singleton, one_mul]

lemma pr_cond2G_le (hw : w ∈ S) (hw' : w' ∈ S') (hk : S'.card = S.card) {v : Fin n}
    (hv : v ∉ S ∪ S') :
    pr (1 / 2) (fun x => ¬ excl P S w v x ∧ ¬ excl P S' w' v x) ≤ gam S.card (S ∩ S').card := by
  have hvS : v ∉ S := fun h => hv (mem_union_left _ h)
  have hvS' : v ∉ S' := fun h => hv (mem_union_right _ h)
  have hf := pr_excl (P := P) hw hvS
  have hf' := pr_excl (P := P) hw' hvS'
  rw [hk] at hf'
  have hand := pr_and_add_or (p := (1 / 2 : ℝ)) (excl P S w v) (excl P S' w' v)
  have hnot := pr_add_not (p := (1 / 2 : ℝ)) (fun x => excl P S w v x ∨ excl P S' w' v x)
  have hboth := pr_both_excl_le (P := P) hw hw' hv
  have hcard : (S ∪ S').card = 2 * S.card - (S ∩ S').card := by
    have := card_union_add_card_inter S S'
    rw [hk] at this; omega
  rw [hcard] at hboth
  have hcong : pr (1 / 2) (fun x => ¬ excl P S w v x ∧ ¬ excl P S' w' v x) =
      pr (1 / 2) (fun x => ¬ (excl P S w v x ∨ excl P S' w' v x)) := pr_congr fun x => by
    simp only [not_or]
  rw [hcong, gam]
  have e : (1 / 2 : ℝ) ^ (S.card + 1) = (1 / 2) ^ S.card / 2 := by rw [pow_succ]; ring
  rw [e] at hf hf'
  linarith

lemma dep_AA (c : Fin n × Fin n → Bool) :
    Modal.Random.DependsOn (fun x : St n => ∀ i ∈ S ×ˢ S ∪ S' ×ˢ S', x i = c i)
      ↑(S ×ˢ S ∪ S' ×ˢ S') := fun x y h => forall₂_congr fun i hi => by rw [h i hi]

/-- **The pair bound.** -/
theorem pr_pairG_le (hw : w ∈ S) (hw' : w' ∈ S') (hk : S'.card = S.card) :
    pr (1 / 2) (fun x => Dg P S w j0 x ∧ Dg P S' w' j0' x) ≤ bnd n S.card (S ∩ S').card := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set c : Fin n × Fin n → Bool := fun i =>
    if i ∈ S ×ˢ S then pres P w j0 i.1 i.2 else pres P w' j0' i.1 i.2
  have hdepB := DependsOn.forall_finset (S ∪ S')ᶜ
    (fun v x => ¬ excl P S w v x ∧ ¬ excl P S' w' v x)
    (fun v => ↑(Modal.S207.K2 S S' w w' v)) (fun v _ => dep_notExcl2 hw hw' v)
  have hdisjA : Disjoint (↑(S ×ˢ S ∪ S' ×ˢ S') : Set (Fin n × Fin n))
      (⋃ v ∈ (S ∪ S')ᶜ, (↑(Modal.S207.K2 S S' w w' v) : Set _)) := by
    refine Set.disjoint_iUnion₂_right.2 fun v hv => ?_
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    have hv' : v ∉ S ∪ S' := mem_compl.1 hv
    simp only [mem_union, mem_product] at h1
    simp only [Modal.S207.K2, mem_union, mem_insert, mem_singleton, Prod.mk.injEq,
      mem_product] at h2
    rcases h2 with (⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨rfl, -⟩
    · exact hv' (by rcases h1 with h | h; exacts [mem_union_left _ h.2, mem_union_right _ h.2])
    · exact hv' (by rcases h1 with h | h; exacts [mem_union_left _ h.2, mem_union_right _ h.2])
    · exact hv' (by rcases h1 with h | h; exacts [mem_union_left _ h.1, mem_union_right _ h.1])
  have hdisjK : ∀ v ∈ (S ∪ S')ᶜ, ∀ v' ∈ (S ∪ S')ᶜ, v ≠ v' →
      Disjoint (↑(Modal.S207.K2 S S' w w' v) : Set (Fin n × Fin n))
        ↑(Modal.S207.K2 S S' w w' v') := by
    intro v hv v' hv' hne
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    have hv1 : v ∉ S ∪ S' := mem_compl.1 hv
    have hv2 : v' ∉ S ∪ S' := mem_compl.1 hv'
    simp only [Modal.S207.K2, mem_union, mem_insert, mem_singleton, Prod.mk.injEq,
      mem_product] at h1 h2
    rcases h1 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, hb⟩ <;>
      rcases h2 with (⟨h3, h4⟩ | ⟨h3, h4⟩) | ⟨h3, hb'⟩
    all_goals first
      | exact hne h4
      | exact hne h3
      | exact hv2 (h3 ▸ mem_union_left _ hw)
      | exact hv2 (h3 ▸ mem_union_right _ hw')
      | exact hv1 (h3 ▸ mem_union_left _ hw)
      | exact hv1 (h3 ▸ mem_union_right _ hw')
      | exact hv1 (h4 ▸ hb')
      | exact hv2 (h4 ▸ hb)
      | skip
    all_goals simp_all
  have hcardA : (S ×ˢ S ∪ S' ×ˢ S').card = 2 * S.card ^ 2 - (S ∩ S').card ^ 2 := by
    have := s055_card_union_sq S S'
    rw [hk] at this
    omega
  have hcardC : (S ∪ S')ᶜ.card = n - (2 * S.card - (S ∩ S').card) := by
    rw [card_compl, Fintype.card_fin]
    have := card_union_add_card_inter S S'
    rw [hk] at this
    congr 1; omega
  calc pr (1 / 2) (fun x => Dg P S w j0 x ∧ Dg P S' w' j0' x)
      ≤ pr (1 / 2) (fun x => (∀ i ∈ S ×ˢ S ∪ S' ×ˢ S', x i = c i) ∧
          ∀ v ∈ (S ∪ S')ᶜ, ¬ excl P S w v x ∧ ¬ excl P S' w' v x) := by
        refine pr_mono hp hp1 fun x ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨fun i hi => ?_, fun v hv => ?_⟩
        · obtain ⟨a, b⟩ := i
          simp only [c]
          split_ifs with h
          · exact h1 a (mem_product.1 h).1 b (mem_product.1 h).2
          · rcases mem_union.1 hi with h' | h'
            · exact absurd h' h
            · exact h3 a (mem_product.1 h').1 b (mem_product.1 h').2
        · have hv' : v ∉ S ∪ S' := mem_compl.1 hv
          exact ⟨h2 v (mem_compl.2 fun h => hv' (mem_union_left _ h)),
            h4 v (mem_compl.2 fun h => hv' (mem_union_right _ h))⟩
    _ = (1 / 2) ^ (S ×ˢ S ∪ S' ×ˢ S').card *
          ∏ v ∈ (S ∪ S')ᶜ, pr (1 / 2) (fun x => ¬ excl P S w v x ∧ ¬ excl P S' w' v x) := by
        rw [pr_and (dep_AA c) hdepB hdisjA, pr_allEq_half,
          pr_forall_finset _ _ _ (fun v _ => dep_notExcl2 hw hw' v) hdisjK]
    _ ≤ bnd n S.card (S ∩ S').card := by
        rw [hcardA, bnd]
        refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (by positivity)
        · rw [← hcardC, ← Finset.prod_const]
          exact Finset.prod_le_prod₀ (fun v _ => pr_nonneg hp hp1 _)
            fun v hv => pr_cond2G_le hw hw' hk (mem_compl.1 hv)
        · rw [← hcardC, ← Finset.prod_const]
          refine Finset.prod_le_prod₀ (fun v _ => pr_nonneg hp hp1 _) fun v hv => ?_
          have hvS : v ∉ S := fun h => mem_compl.1 hv (mem_union_left _ h)
          exact (pr_mono hp hp1 fun x hx => hx.1).trans (le_of_eq (pr_notExcl hw hvS))

end pair

/-! ## The counts -/

/-- The markings `(w, j₀)` of a set. -/
def marks (P : Par) (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  if P.g then S.offDiag else S.diag

/-- `m_k`. -/
def mk (P : Par) (k : ℕ) : ℕ := if P.g then k * k - k else k

lemma card_marks (P : Par) (S : Finset (Fin n)) : (marks P S).card = mk P S.card := by
  unfold marks mk
  split_ifs
  · exact offDiag_card S
  · exact diag_card S

lemma mem_marks {S : Finset (Fin n)} {q : Fin n × Fin n} (h : q ∈ marks P S) :
    q.1 ∈ S ∧ (P.g = true → q.2 ∈ S.erase q.1) := by
  unfold marks at h
  split_ifs at h with hg
  · obtain ⟨h1, h2, h3⟩ := mem_offDiag.1 h
    exact ⟨h1, fun _ => mem_erase.2 ⟨Ne.symm h3, h2⟩⟩
  · exact ⟨(mem_diag.1 h).1, fun h' => absurd h' hg⟩

open Classical in
/-- The number of marked sets with `D`. -/
noncomputable def YG (P : Par) (k : ℕ) (x : St n) : ℝ :=
  ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, ∑ q ∈ marks P S,
    if Dg P S q.1 q.2 x then (1 : ℝ) else 0

/-- `E[Y] = m_k C(n,k) 2^{-k²} β^{n-k}`. -/
theorem ex_YG_eq (P : Par) (k : ℕ) :
    ex (1 / 2) (YG (n := n) P k) =
      mk P k * n.choose k * ((1 / 2) ^ (k ^ 2) * beta k ^ (n - k)) := by
  classical
  unfold YG
  rw [s055_ex_sum]
  have : ∀ S ∈ (univ : Finset (Fin n)).powersetCard k,
      ex (1 / 2) (fun x => ∑ q ∈ marks P S, if Dg P S q.1 q.2 x then (1 : ℝ) else 0) =
        mk P k * ((1 / 2) ^ (k ^ 2) * beta k ^ (n - k)) := by
    intro S hS
    have hSk : S.card = k := (mem_powersetCard.1 hS).2
    rw [s055_ex_sum]
    rw [Finset.sum_congr rfl fun q hq => by
      rw [s055_ex_ind, pr_Dg (mem_marks hq).1, hSk, card_compl, Fintype.card_fin, hSk]]
    rw [Finset.sum_const, card_marks, hSk, nsmul_eq_mul]
  rw [Finset.sum_congr rfl this, Finset.sum_const, card_powersetCard, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- `E[Y²] ≤ m_k C(n,k) ∑_{i ≤ k} C(k,i) C(n-k,k-i) m_k b(i)`. -/
theorem ex_YG2_le (P : Par) (k : ℕ) :
    ex (1 / 2) (fun x => YG (n := n) P k x ^ 2) ≤
      mk P k * n.choose k * ∑ i ∈ range (k + 1),
        (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * (mk P k * bnd n k i) := by
  classical
  set 𝒮 := (univ : Finset (Fin n)).powersetCard k
  have hsq : ∀ x, YG (n := n) P k x ^ 2 = ∑ S ∈ 𝒮, ∑ q ∈ marks P S, ∑ S' ∈ 𝒮,
      ∑ q' ∈ marks P S', if (Dg P S q.1 q.2 x ∧ Dg P S' q'.1 q'.2 x) then (1 : ℝ) else 0 := by
    intro x
    unfold YG
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q' _ => ?_
    by_cases h1 : Dg P S q.1 q.2 x <;> by_cases h2 : Dg P S' q'.1 q'.2 x <;> simp [h1, h2]
  simp only [hsq]
  rw [s055_ex_sum]
  have hinner : ∀ S ∈ 𝒮, ex (1 / 2) (fun x => ∑ q ∈ marks P S, ∑ S' ∈ 𝒮, ∑ q' ∈ marks P S',
      if (Dg P S q.1 q.2 x ∧ Dg P S' q'.1 q'.2 x) then (1 : ℝ) else 0) ≤
      mk P k * ∑ i ∈ range (k + 1), (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) *
        (mk P k * bnd n k i) := by
    intro S hS
    have hSk : S.card = k := (mem_powersetCard.1 hS).2
    rw [s055_ex_sum]
    have hw : ∀ q ∈ marks P S, ex (1 / 2) (fun x => ∑ S' ∈ 𝒮, ∑ q' ∈ marks P S',
        if (Dg P S q.1 q.2 x ∧ Dg P S' q'.1 q'.2 x) then (1 : ℝ) else 0) ≤
        ∑ i ∈ range (k + 1), (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) *
          (mk P k * bnd n k i) := by
      intro q hq
      rw [s055_ex_sum]
      have h1 : ∀ S' ∈ 𝒮, ex (1 / 2) (fun x => ∑ q' ∈ marks P S',
          if (Dg P S q.1 q.2 x ∧ Dg P S' q'.1 q'.2 x) then (1 : ℝ) else 0) ≤
            mk P k * bnd n k (S ∩ S').card := by
        intro S' hS'
        have hS'k : S'.card = k := (mem_powersetCard.1 hS').2
        rw [s055_ex_sum]
        calc ∑ q' ∈ marks P S', ex (1 / 2)
              (fun x => if (Dg P S q.1 q.2 x ∧ Dg P S' q'.1 q'.2 x) then (1 : ℝ) else 0)
            ≤ ∑ _q' ∈ marks P S', bnd n k (S ∩ S').card := by
              refine Finset.sum_le_sum fun q' hq' => ?_
              rw [s055_ex_ind, ← hSk]
              exact pr_pairG_le (mem_marks hq).1 (mem_marks hq').1 (by rw [hSk, hS'k])
          _ = mk P k * bnd n k (S ∩ S').card := by
              rw [Finset.sum_const, card_marks, hS'k, nsmul_eq_mul]
      refine (Finset.sum_le_sum h1).trans ?_
      have := s055_sum_inter_le S (fun i => mk P k * bnd n k i)
        (fun i => mul_nonneg (Nat.cast_nonneg _) (bnd_nonneg _ _ _))
      rw [hSk] at this
      exact this
    refine (Finset.sum_le_sum hw).trans (le_of_eq ?_)
    rw [Finset.sum_const, card_marks, hSk, nsmul_eq_mul]
  refine (Finset.sum_le_sum hinner).trans (le_of_eq ?_)
  rw [Finset.sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ## The second-moment inequality -/

lemma mk_pos (P : Par) {k : ℕ} (hk : 2 ≤ k) : 0 < mk P k := by
  unfold mk; split_ifs
  · have : k < k * k := by nlinarith
    omega
  · omega

open Classical in
/-- **The second moment for a fixed `n`.** -/
theorem s208_fixed (P : Par) (k m : ℕ) (hk : 2 ≤ k) (hkn : k < n)
    (hm : (m : ℝ) < (n - k : ℕ) * pmin k) (hε : epsH n k m < 1) :
    pr (1 / 2) (fun x : St n => ¬ MapsOnto (Rx x) (RF P)) ≤
      ratioR n k / (1 - epsH n k m) ^ 2 - 1 := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set ε := epsH n k m with hεdef
  set 𝒮 := (univ : Finset (Fin n)).powersetCard k
  set Pd : ℝ := (1 / 2) ^ (k ^ 2) * beta k ^ (n - k) with hP
  have hPpos : 0 < Pd := by have := beta_pos k; positivity
  have hch : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn.le
  have hmk : (0 : ℝ) < mk P k := by exact_mod_cast mk_pos P hk
  let W : St n → ℝ := fun x =>
    ∑ S ∈ 𝒮, ∑ q ∈ marks P S, if (Dg P S q.1 q.2 x ∧ Hev P S q.1 x) then (1 : ℝ) else 0
  have hW0 : ∀ x, 0 ≤ W x := fun x =>
    Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun q _ => by split_ifs <;> norm_num
  have hWY : ∀ x, W x ≤ YG P k x := fun x => Finset.sum_le_sum fun S _ =>
    Finset.sum_le_sum fun q _ => by
      by_cases h1 : Dg P S q.1 q.2 x <;> by_cases h2 : Hev P S q.1 x <;> simp [h1, h2]
  have hbad : ∀ S ∈ 𝒮, ∀ q ∈ marks P S,
      (1 - ε) * pr (1 / 2) (Dg P S q.1 q.2) ≤
        pr (1 / 2) (fun x => Dg P S q.1 q.2 x ∧ Hev P S q.1 x) := by
    intro S hS q hq
    have hSk : S.card = k := (mem_powersetCard.1 hS).2
    have hb := pr_badH_le (P := P) (j0 := q.2) (mem_marks hq).1 (by rw [hSk]; exact hk)
      (m := m) (by rw [hSk]; exact hm)
    rw [hSk] at hb
    have h1 := pr_and_add_or (p := (1 / 2 : ℝ)) (fun x => Dg P S q.1 q.2 x ∧ Hev P S q.1 x)
      (fun x => Dg P S q.1 q.2 x ∧ ¬ Hev P S q.1 x)
    have h2 : pr (1 / 2) (fun x => (Dg P S q.1 q.2 x ∧ Hev P S q.1 x) ∧
        Dg P S q.1 q.2 x ∧ ¬ Hev P S q.1 x) = 0 :=
      (pr_congr fun x => by tauto).trans pr_false
    have h3 : pr (1 / 2) (fun x => (Dg P S q.1 q.2 x ∧ Hev P S q.1 x) ∨
        Dg P S q.1 q.2 x ∧ ¬ Hev P S q.1 x) = pr (1 / 2) (Dg P S q.1 q.2) :=
      pr_congr fun x => by tauto
    nlinarith
  have hEY := ex_YG_eq (n := n) P k
  have hEW : (1 - ε) * ex (1 / 2) (YG (n := n) P k) ≤ ex (1 / 2) W := by
    have e1 : ex (1 / 2) W = ∑ S ∈ 𝒮, ∑ q ∈ marks P S,
        pr (1 / 2) (fun x => Dg P S q.1 q.2 x ∧ Hev P S q.1 x) := by
      simp only [W]
      rw [s055_ex_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [s055_ex_sum]
      exact Finset.sum_congr rfl fun q _ => s055_ex_ind _
    have e2 : ex (1 / 2) (YG (n := n) P k) =
        ∑ S ∈ 𝒮, ∑ q ∈ marks P S, pr (1 / 2) (Dg P S q.1 q.2) := by
      unfold YG
      rw [s055_ex_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [s055_ex_sum]
      exact Finset.sum_congr rfl fun q _ => s055_ex_ind _
    rw [e1, e2, Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun q hq => hbad S hS q hq
  have h1ε : 0 < 1 - ε := by linarith
  have hEYpos : 0 < ex (1 / 2) (YG (n := n) P k) := by rw [hEY]; positivity
  have hEWpos : 0 < ex (1 / 2) W := lt_of_lt_of_le (mul_pos h1ε hEYpos) hEW
  have hmain := pr_eq_zero_le hp hp1 W hEWpos
  have hsub : pr (1 / 2) (fun x : St n => ¬ MapsOnto (Rx x) (RF P)) ≤
      pr (1 / 2) (fun x => W x = 0) := by
    refine pr_mono hp hp1 fun x hx => ?_
    refine le_antisymm ?_ (hW0 x)
    refine Finset.sum_nonpos fun S hS => Finset.sum_nonpos fun q hq => ?_
    split_ifs with h
    · have hSk : S.card = k := (mem_powersetCard.1 hS).2
      exact absurd (partition (mem_marks hq).1 (by rw [hSk]; exact hk) (mem_marks hq).2
        (by
          by_contra hall
          push Not at hall
          have hSu : S = univ := eq_univ_of_forall hall
          have := congrArg Finset.card hSu
          rw [card_univ, Fintype.card_fin, hSk] at this
          omega) h.1 h.2) hx
    · exact le_refl 0
  have hW2 : ex (1 / 2) (fun x => W x ^ 2) ≤ ex (1 / 2) (fun x => YG (n := n) P k x ^ 2) :=
    s055_ex_mono hp hp1 fun x => pow_le_pow_left₀ (hW0 x) (hWY x) 2
  have hY2 := ex_YG2_le (n := n) P k
  have hnum0 : 0 ≤ ex (1 / 2) (fun x => W x ^ 2) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (wt_nonneg hp hp1 x) (sq_nonneg _)
  have hden : ((1 - ε) * ex (1 / 2) (YG (n := n) P k)) ^ 2 ≤ ex (1 / 2) W ^ 2 :=
    pow_le_pow_left₀ (by positivity) hEW 2
  have hratio : ex (1 / 2) (fun x => W x ^ 2) / ex (1 / 2) W ^ 2 ≤
      ratioR n k / (1 - ε) ^ 2 := by
    calc ex (1 / 2) (fun x => W x ^ 2) / ex (1 / 2) W ^ 2
        ≤ ex (1 / 2) (fun x => YG (n := n) P k x ^ 2) /
            ((1 - ε) * ex (1 / 2) (YG (n := n) P k)) ^ 2 :=
          div_le_div₀ (hnum0.trans hW2) hW2 (by positivity) hden
      _ ≤ (mk P k * n.choose k * ∑ i ∈ range (k + 1),
            (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * (mk P k * bnd n k i)) /
            ((1 - ε) * ex (1 / 2) (YG (n := n) P k)) ^ 2 :=
          div_le_div_of_nonneg_right hY2 (by positivity)
      _ = ratioR n k / (1 - ε) ^ 2 := by
          rw [hEY, ratioR, ← hP]
          have e : ∑ i ∈ range (k + 1),
              (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * (mk P k * bnd n k i) =
              mk P k * ∑ i ∈ range (k + 1), (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) *
                bnd n k i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          rw [e]
          field_simp
  linarith [hsub, hmain, hratio]

end Modal.S208
