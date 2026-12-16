import Maths.Random.AlmostSure
import Maths.Random.Indep
import Maths.Modal.RandomFrame
import Maths.Statements.S011
import Maths.Statements.S014

/-!
# S97 (monograph Corollary 3.4): the axiomatisation by absent frames is not finite

**Statement (S97).** Let `𝔄` be the set of absent frames with a central point (for the given `p`),
and `L_𝔄 = ML^r ⊕ {χ_ℱ : ℱ ∈ 𝔄}`. Then `L_𝔄 ⊆ ML^as`, and `L_𝔄` is not finitely axiomatisable over
`ML^r`. More generally, if `𝔅 ⊆ 𝔄` contains the cycle frames `C_r` for infinitely many odd primes
`r`, then `L_𝔅` is not finitely axiomatisable over `ML^r`. Hence, if `L_𝔄 = ML^as` (Conjecture 4.5),
`ML^as` is not finitely axiomatisable over `ML^r` (Conjecture 4.8).

**Two foundations proved here first** (both are cited in the book, not proved there):

* `s097_ffp` (Goranko and Kapron 2003, Corollary 1 with Proposition 12, in the form used by the
  book): a formula is in `ML^r` iff it is valid on every finite frame with a central point. Proof:
  the smallest filtration through the subformulae of `φ` of a frame in which every set of at most
  `2^N` points (`N` the number of subformulae) has a common "central witness" (a point with a loop
  and arrows to and from all of them) is a finite frame with a central point; frames with the
  extension property have such witnesses.
* `s097_MLr_subset_MLas` (`ML^r ⊆ ML^as`, Goranko and Kapron 2003, for every `0 < p ≤ 1`): with
  probability tending to `1`, `𝒢_n` has central witnesses for all sets of at most `2^N` points
  (`s097_tendsto_not_central`), and then a refutation of `φ` on `𝒢_n` filtrates to a finite frame
  with a central point that refutes `φ`, which validates `ML^r`.

The same probability estimate is proved for the full finite extension property (`s097KExt`, for
`0 < p < 1`, `s097_tendsto_not_KExt`); S204 uses it.

**Formal statements of S97.** Formulae over `ℕ`; finite frames on `Fin k`, their characteristic
formulae renamed into `ℕ` (`chiNat`).
* `s097LA p` is `L_𝔄`; `S097_sub` : `L_𝔄 ⊆ ML^as` (`0 < p ≤ 1`).
* `S097_general` : for a set `𝔅` of absent frames (on `Fin k`) that contains, for infinitely many
  odd primes `r`, a frame isomorphic to `C_r`, `L_𝔅` is not of the form `ML^r ⊕ Ψ` with `Ψ` finite.
  Absence of the members of `𝔅` (not membership in 𝔄 with a central point) is all that is used.
* `S097_not_fin_ax` : `L_𝔄` is not finitely axiomatisable over `ML^r` (`0 < p < 1`, via S16(a):
  `C_r` is absent).
* `S097_conj` : if `L_𝔄 = ML^as`, then `ML^as` is not finitely axiomatisable over `ML^r`.

**Differences from the book.** `ML^r` is the Lean `MLr` (formulae valid on every countable frame
with the extension property; uniqueness of `ℱ^r` is not formalised). "Finitely axiomatisable over
`ML^r`" is read as "`= ML^r ⊕ Ψ` for a finite set `Ψ` of formulae over `ℕ`". The second part uses
`0 < p < 1` (S14/S16 are proved there).
-/

namespace Modal

open Modal.Random Finset Filter Topology Formula

/-! ## The finite extension property and its probability -/

section ext

variable {W : Type*}

/-- The extension axioms for sets of at most `K` points. -/
def s097KExt (K : ℕ) (R : W → W → Prop) : Prop :=
  ∀ U₁ U₂ U₃ U₄ : Finset W, U₁.card ≤ K → U₂.card ≤ K → U₃.card ≤ K → U₄.card ≤ K →
    Disjoint U₁ U₃ → Disjoint U₂ U₄ → ∀ b : Bool,
    ∃ z, z ∉ U₁ ∧ z ∉ U₂ ∧ z ∉ U₃ ∧ z ∉ U₄ ∧
      (∀ u ∈ U₁, R z u) ∧ (∀ u ∈ U₂, R u z) ∧ (∀ u ∈ U₃, ¬ R z u) ∧ (∀ u ∈ U₄, ¬ R u z) ∧
      (R z z ↔ b = true)

/-- Every set of at most `K` points has a central witness. -/
def s097Central (K : ℕ) (R : W → W → Prop) : Prop :=
  ∀ U : Finset W, U.card ≤ K → ∃ z, R z z ∧ ∀ u ∈ U, R z u ∧ R u z

lemma ExtensionProperty.s097KExt {R : W → W → Prop} (h : ExtensionProperty R) (K : ℕ) :
    s097KExt K R := by
  intro U₁ U₂ U₃ U₄ _ _ _ _ d13 d24 b
  exact h U₁ U₂ U₃ U₄ U₁.finite_toSet U₂.finite_toSet U₃.finite_toSet U₄.finite_toSet
    (Finset.disjoint_coe.2 d13) (Finset.disjoint_coe.2 d24) b

lemma s097KExt.central {R : W → W → Prop} {K : ℕ} (h : s097KExt K R) : s097Central K R := by
  intro U hU
  obtain ⟨z, -, -, -, -, h1, h2, -, -, hl⟩ :=
    h U U ∅ ∅ hU hU (by simp) (by simp) (by simp) (by simp) true
  exact ⟨z, hl.2 rfl, fun u hu => ⟨h1 u hu, h2 u hu⟩⟩

lemma ExtensionProperty.s097Central {R : W → W → Prop} (h : ExtensionProperty R) (K : ℕ) :
    s097Central K R := (h.s097KExt K).central

end ext

section prob

variable {p : ℝ} {n : ℕ}

/-- The pattern of a witness `z` in a configuration given by `g`. -/
def s097Pat (U₁ U₂ U₃ U₄ : Finset (Fin n)) (b : Bool) (g : Fin n → Fin n → Bool) (z : Fin n) :
    Prop :=
  (∀ u ∈ U₁, g z u = true) ∧ (∀ u ∈ U₂, g u z = true) ∧ (∀ u ∈ U₃, g z u = false) ∧
    (∀ u ∈ U₄, g u z = false) ∧ g z z = b

/-- The arrows that the pattern of `z` looks at. -/
def s097Kz (U₁ U₂ U₃ U₄ : Finset (Fin n)) (z : Fin n) : Finset (Fin n × Fin n) :=
  (U₁ ∪ U₃).image (fun u => (z, u)) ∪ (U₂ ∪ U₄).image (fun u => (u, z)) ∪ {(z, z)}

/-- The required states of those arrows. -/
def s097cz (U₁ U₂ : Finset (Fin n)) (b : Bool) (z : Fin n) (i : Fin n × Fin n) : Bool :=
  if i = (z, z) then b else if i.1 = z then decide (i.2 ∈ U₁) else decide (i.1 ∈ U₂)

lemma s097_mem_Kz {U₁ U₂ U₃ U₄ : Finset (Fin n)} {z : Fin n} {i : Fin n × Fin n}
    (hi : i ∈ s097Kz U₁ U₂ U₃ U₄ z) :
    (i.1 = z ∧ (i.2 = z ∨ i.2 ∈ U₁ ∪ U₂ ∪ U₃ ∪ U₄)) ∨ (i.2 = z ∧ i.1 ∈ U₁ ∪ U₂ ∪ U₃ ∪ U₄) := by
  simp only [s097Kz, mem_union, mem_image, mem_singleton] at hi
  rcases hi with (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | rfl
  · left; refine ⟨rfl, Or.inr ?_⟩; simp only [mem_union]; tauto
  · right; refine ⟨rfl, ?_⟩; simp only [mem_union]; tauto
  · left; exact ⟨rfl, Or.inl rfl⟩

lemma s097_pat_iff {U₁ U₂ U₃ U₄ : Finset (Fin n)} {b : Bool} (d13 : Disjoint U₁ U₃)
    (d24 : Disjoint U₂ U₄) {z : Fin n} (hz : z ∉ U₁ ∪ U₂ ∪ U₃ ∪ U₄) (g : Fin n → Fin n → Bool) :
    s097Pat U₁ U₂ U₃ U₄ b g z ↔
      ∀ i ∈ s097Kz U₁ U₂ U₃ U₄ z, g i.1 i.2 = s097cz U₁ U₂ b z i := by
  simp only [mem_union, not_or] at hz
  obtain ⟨⟨⟨hz1, hz2⟩, hz3⟩, hz4⟩ := hz
  have ne : ∀ {u} {U : Finset (Fin n)}, u ∈ U → z ∉ U → u ≠ z := fun hu hz h => hz (h ▸ hu)
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩ i hi
    simp only [s097Kz, mem_union, mem_image, mem_singleton] at hi
    rcases hi with (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | rfl
    · rcases hu with hu | hu
      · have := ne hu hz1
        simp [s097cz, this, hu, h1 u hu]
      · have := ne hu hz3
        have hu1 : u ∉ U₁ := fun h => Finset.disjoint_left.1 d13 h hu
        simp [s097cz, this, hu1, h3 u hu]
    · rcases hu with hu | hu
      · have := ne hu hz2
        simp [s097cz, this, hu, h2 u hu]
      · have := ne hu hz4
        have hu2 : u ∉ U₂ := fun h => Finset.disjoint_left.1 d24 h hu
        simp [s097cz, this, hu2, h4 u hu]
    · simp [s097cz, h5]
  · intro h
    have mem1 : ∀ u ∈ U₁ ∪ U₃, (z, u) ∈ s097Kz U₁ U₂ U₃ U₄ z := fun u hu => by
      simp only [s097Kz, mem_union, mem_image, mem_singleton]
      exact Or.inl (Or.inl ⟨u, by simpa using hu, rfl⟩)
    have mem2 : ∀ u ∈ U₂ ∪ U₄, (u, z) ∈ s097Kz U₁ U₂ U₃ U₄ z := fun u hu => by
      simp only [s097Kz, mem_union, mem_image, mem_singleton]
      exact Or.inl (Or.inr ⟨u, by simpa using hu, rfl⟩)
    refine ⟨fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, ?_⟩
    · have := h _ (mem1 u (mem_union_left _ hu))
      have hne := ne hu hz1
      simpa [s097cz, hne, hu] using this
    · have := h _ (mem2 u (mem_union_left _ hu))
      have hne := ne hu hz2
      simpa [s097cz, hne, hu] using this
    · have := h _ (mem1 u (mem_union_right _ hu))
      have hne := ne hu hz3
      have hu1 : u ∉ U₁ := fun h => Finset.disjoint_left.1 d13 h hu
      simpa [s097cz, hne, hu1] using this
    · have := h _ (mem2 u (mem_union_right _ hu))
      have hne := ne hu hz4
      have hu2 : u ∉ U₂ := fun h => Finset.disjoint_left.1 d24 h hu
      simpa [s097cz, hne, hu2] using this
    · have := h (z, z) (by simp [s097Kz])
      simpa [s097cz] using this

lemma s097_card_Kz (U₁ U₂ U₃ U₄ : Finset (Fin n)) (z : Fin n) {K : ℕ} (h1 : U₁.card ≤ K)
    (h2 : U₂.card ≤ K) (h3 : U₃.card ≤ K) (h4 : U₄.card ≤ K) :
    (s097Kz U₁ U₂ U₃ U₄ z).card ≤ 4 * K + 1 := by
  classical
  unfold s097Kz
  calc _ ≤ ((U₁ ∪ U₃).image (fun u => (z, u)) ∪ (U₂ ∪ U₄).image (fun u => (u, z))).card +
          ({(z, z)} : Finset (Fin n × Fin n)).card := card_union_le _ _
    _ ≤ ((U₁ ∪ U₃).image (fun u => (z, u))).card +
          ((U₂ ∪ U₄).image (fun u => (u, z))).card + 1 := by
        simp only [card_singleton]
        exact Nat.add_le_add_right (card_union_le _ _) 1
    _ ≤ (U₁ ∪ U₃).card + (U₂ ∪ U₄).card + 1 :=
        Nat.add_le_add_right (Nat.add_le_add card_image_le card_image_le) 1
    _ ≤ 4 * K + 1 := by
        have := card_union_le U₁ U₃
        have := card_union_le U₂ U₄
        omega

/-- **One pattern.** The probability that no point outside the `U`'s has the pattern is at most
`(1 - q^{4K+1})^{n - 4K}`, where `q` bounds the probability of each required arrow state. -/
theorem s097_noWitness_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {K : ℕ} (U₁ U₂ U₃ U₄ : Finset (Fin n))
    (b : Bool) (h1 : U₁.card ≤ K) (h2 : U₂.card ≤ K) (h3 : U₃.card ≤ K) (h4 : U₄.card ≤ K)
    (d13 : Disjoint U₁ U₃) (d24 : Disjoint U₂ U₄) {q : ℝ} (hq0 : 0 ≤ q) (hqp : q ≤ p)
    (hq1 : q ≤ 1 - p ∨ (U₃ = ∅ ∧ U₄ = ∅ ∧ b = true)) :
    prob p (fun E : Config n => ∀ z, z ∉ U₁ ∪ U₂ ∪ U₃ ∪ U₄ → ¬ s097Pat U₁ U₂ U₃ U₄ b E z) ≤
      (1 - q ^ (4 * K + 1)) ^ (n - 4 * K) := by
  classical
  set U := U₁ ∪ U₂ ∪ U₃ ∪ U₄ with hU
  set Z : Finset (Fin n) := Uᶜ with hZ
  set c : ℝ := q ^ (4 * K + 1) with hc
  have hq1' : q ≤ 1 := hqp.trans hp1
  have hc0 : 0 ≤ c := pow_nonneg hq0 _
  have hc1 : c ≤ 1 := pow_le_one₀ hq0 hq1'
  rw [prob_eq_pr]
  have hev : (fun x : Fin n × Fin n → Bool => ∀ z, z ∉ U → ¬ s097Pat U₁ U₂ U₃ U₄ b
      (fun u v => x (u, v)) z) = fun x => ∀ z ∈ Z,
        (fun z x => ¬ ∀ i ∈ s097Kz U₁ U₂ U₃ U₄ z, x i = s097cz U₁ U₂ b z i) z x := by
    funext x
    apply propext
    simp only [hZ, mem_compl]
    refine forall_congr' fun z => imp_congr_right fun hz => not_congr ?_
    exact s097_pat_iff d13 d24 hz _
  rw [hev, pr_forall_finset Z _ (fun z => ↑(s097Kz U₁ U₂ U₃ U₄ z))]
  rotate_left
  · intro z _ x y hxy
    exact not_congr (forall₂_congr fun i hi => by rw [hxy i hi])
  · intro z hz z' hz' hne
    simp only [hZ, mem_compl] at hz hz'
    rw [Set.disjoint_left]
    intro i hi hi'
    rcases s097_mem_Kz hi with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      rcases s097_mem_Kz hi' with ⟨f1, f2⟩ | ⟨f1, f2⟩
    · exact hne (e1.symm.trans f1)
    · rcases e2 with e2 | e2
      · exact hne (e2.symm.trans f1)
      · exact hz' (f1 ▸ e2)
    · rcases f2 with f2 | f2
      · exact hne (e1.symm.trans f2)
      · exact hz (e1 ▸ f2)
    · exact hne (e1.symm.trans f1)
  -- each factor
  have hfac : ∀ z ∈ Z, pr p (fun x : Fin n × Fin n → Bool =>
      ¬ ∀ i ∈ s097Kz U₁ U₂ U₃ U₄ z, x i = s097cz U₁ U₂ b z i) ≤ 1 - c := by
    intro z hz
    have hs := pr_add_not (p := p) (fun x : Fin n × Fin n → Bool =>
      ∀ i ∈ s097Kz U₁ U₂ U₃ U₄ z, x i = s097cz U₁ U₂ b z i)
    rw [pr_allEq] at hs
    have hlow : c ≤ ∏ i ∈ s097Kz U₁ U₂ U₃ U₄ z, af p (s097cz U₁ U₂ b z i) := by
      have hqi : ∀ i ∈ s097Kz U₁ U₂ U₃ U₄ z, q ≤ af p (s097cz U₁ U₂ b z i) := by
        intro i hi
        cases hci : s097cz U₁ U₂ b z i
        · simp only [af, Bool.false_eq_true, ↓reduceIte]
          rcases hq1 with hq1 | ⟨e3, e4, eb⟩
          · exact hq1
          · exfalso
            simp only [hZ, mem_compl] at hz
            simp only [s097Kz, e3, e4, union_empty, mem_union, mem_image, mem_singleton] at hi
            rcases hi with (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | rfl
            · have hne : u ≠ z := fun h => hz (by rw [hU]; simp [← h, hu])
              simp [s097cz, hne, hu] at hci
            · have hne : u ≠ z := fun h => hz (by rw [hU]; simp [← h, hu])
              simp [s097cz, hne, hu] at hci
            · simp [s097cz, eb] at hci
        · simpa [af] using hqp
      calc c = q ^ (4 * K + 1) := rfl
        _ ≤ q ^ (s097Kz U₁ U₂ U₃ U₄ z).card :=
            pow_le_pow_of_le_one hq0 hq1' (s097_card_Kz _ _ _ _ z h1 h2 h3 h4)
        _ = ∏ _i ∈ s097Kz U₁ U₂ U₃ U₄ z, q := by rw [prod_const]
        _ ≤ _ := prod_le_prod₀ (fun _ _ => hq0) hqi
    linarith
  have hZcard : n - 4 * K ≤ Z.card := by
    have hUc : U.card ≤ 4 * K := by
      rw [hU]
      have := card_union_le (U₁ ∪ U₂ ∪ U₃) U₄
      have := card_union_le (U₁ ∪ U₂) U₃
      have := card_union_le U₁ U₂
      omega
    have : Z.card = n - U.card := by rw [hZ, card_compl, Fintype.card_fin]
    omega
  calc ∏ z ∈ Z, pr p (fun x : Fin n × Fin n → Bool =>
          ¬ ∀ i ∈ s097Kz U₁ U₂ U₃ U₄ z, x i = s097cz U₁ U₂ b z i)
      ≤ ∏ _z ∈ Z, (1 - c) := prod_le_prod₀ (fun z _ => by
          have := pr_add_not (p := p) (fun x : Fin n × Fin n → Bool =>
            ∀ i ∈ s097Kz U₁ U₂ U₃ U₄ z, x i = s097cz U₁ U₂ b z i)
          have h0 : 0 ≤ pr p (fun x : Fin n × Fin n → Bool =>
            ∀ i ∈ s097Kz U₁ U₂ U₃ U₄ z, x i = s097cz U₁ U₂ b z i) := by
            unfold pr; exact sum_nonneg fun x _ => by
              split_ifs
              · exact prod_nonneg fun i _ => af_nonneg hp0 hp1 _
              · exact le_rfl
          have h1' : 0 ≤ pr p (fun x : Fin n × Fin n → Bool =>
            ¬ ∀ i ∈ s097Kz U₁ U₂ U₃ U₄ z, x i = s097cz U₁ U₂ b z i) := by
            unfold pr; exact sum_nonneg fun x _ => by
              split_ifs
              · exact prod_nonneg fun i _ => af_nonneg hp0 hp1 _
              · exact le_rfl
          exact h1') hfac
    _ = (1 - c) ^ Z.card := prod_const _
    _ ≤ (1 - c) ^ (n - 4 * K) :=
        pow_le_pow_of_le_one (by linarith) (by linarith) hZcard

/-- The sets of at most `K` points. -/
def s097Small (n K : ℕ) : Finset (Finset (Fin n)) := univ.filter fun U => U.card ≤ K

lemma s097_card_small (n K : ℕ) : (s097Small n K).card ≤ (K + 1) * (n + 1) ^ K := by
  classical
  have hsub : s097Small n K ⊆ (range (K + 1)).biUnion fun j => powersetCard j univ := by
    intro U hU
    simp only [s097Small, mem_filter, mem_univ, true_and] at hU
    simp only [mem_biUnion, mem_range, mem_powersetCard, subset_univ, true_and]
    exact ⟨U.card, by omega, rfl⟩
  calc (s097Small n K).card ≤ _ := card_le_card hsub
    _ ≤ ∑ j ∈ range (K + 1), (powersetCard j (univ : Finset (Fin n))).card := card_biUnion_le
    _ ≤ ∑ _j ∈ range (K + 1), (n + 1) ^ K := sum_le_sum fun j hj => by
        rw [card_powersetCard, card_univ, Fintype.card_fin]
        have hj' : j ≤ K := by simpa [Nat.lt_succ_iff] using hj
        calc n.choose j ≤ n ^ j := Nat.choose_le_pow n j
          _ ≤ (n + 1) ^ j := Nat.pow_le_pow_left (Nat.le_succ n) j
          _ ≤ (n + 1) ^ K := Nat.pow_le_pow_right (Nat.succ_pos n) hj'
    _ = (K + 1) * (n + 1) ^ K := by rw [sum_const, card_range, smul_eq_mul]

/-- A polynomial times a geometric sequence tends to `0`. -/
lemma s097_tendsto_poly_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (C : ℝ) (a b : ℕ) :
    Tendsto (fun n : ℕ => C * ((n : ℝ) + 1) ^ a * r ^ (n - b)) atTop (𝓝 0) := by
  have hr : |r| < 1 := by rwa [abs_of_nonneg hr0]
  -- `(m + b + 1)^a r^m ≤ (2(b+1))^a m^a r^m` for `m ≥ 1`
  have hm : Tendsto (fun m : ℕ => ((m : ℝ) + b + 1) ^ a * r ^ m) atTop (𝓝 0) := by
    have h0 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one a hr).const_mul
      ((2 * ((b : ℝ) + 1)) ^ a)
    rw [mul_zero] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun m => by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hle : (m : ℝ) + b + 1 ≤ 2 * (b + 1) * m := by nlinarith
    calc ((m : ℝ) + b + 1) ^ a * r ^ m ≤ (2 * (b + 1) * m) ^ a * r ^ m :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle a) (by positivity)
      _ = (2 * (b + 1)) ^ a * ((m : ℝ) ^ a * r ^ m) := by rw [mul_pow]; ring
  have := ((hm.comp (tendsto_sub_atTop_nat b)).const_mul C)
  rw [mul_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop b] with n hn
  simp only [Function.comp_apply]
  have : ((n - b : ℕ) : ℝ) + b = n := by rw [Nat.cast_sub hn]; ring
  rw [this, mul_assoc]

/-- **The finite extension axioms hold almost surely** (`0 < p < 1`). -/
theorem s097_tendsto_not_KExt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (K : ℕ) :
    Tendsto (fun n => prob p (fun E : Config n => ¬ s097KExt K (rel E))) atTop (𝓝 0) := by
  classical
  set q := min p (1 - p) with hq
  have hq0 : 0 < q := lt_min hp0 (by linarith)
  have hqp : q ≤ p := min_le_left _ _
  have hq1 : q ≤ 1 - p := min_le_right _ _
  set c := q ^ (4 * K + 1)
  have hc0 : 0 < c := pow_pos hq0 _
  have hc1 : c ≤ 1 := pow_le_one₀ hq0.le (hqp.trans hp1.le)
  have hbound : ∀ n, prob p (fun E : Config n => ¬ s097KExt K (rel E)) ≤
      (2 * (K + 1 : ℝ) ^ 4) * ((n : ℝ) + 1) ^ (4 * K) * (1 - c) ^ (n - 4 * K) := by
    intro n
    set S := s097Small n K
    let T := S ×ˢ S ×ˢ S ×ˢ S ×ˢ (univ : Finset Bool)
    let ev : (Finset (Fin n) × Finset (Fin n) × Finset (Fin n) × Finset (Fin n) × Bool) →
        Config n → Prop := fun t E => Disjoint t.1 t.2.2.1 ∧ Disjoint t.2.1 t.2.2.2.1 ∧
      ∀ z, z ∉ t.1 ∪ t.2.1 ∪ t.2.2.1 ∪ t.2.2.2.1 →
        ¬ s097Pat t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 E z
    calc prob p (fun E : Config n => ¬ s097KExt K (rel E))
        ≤ prob p (fun E => ∃ t ∈ T, ev t E) := by
          refine prob_mono hp0.le hp1.le fun E hE => ?_
          simp only [s097KExt, not_forall, not_exists] at hE
          obtain ⟨U₁, U₂, U₃, U₄, c1, c2, c3, c4, d13, d24, b, hno⟩ := hE
          refine ⟨(U₁, U₂, U₃, U₄, b), ?_, d13, d24, fun z hz hpat => ?_⟩
          · simp [T, S, s097Small, c1, c2, c3, c4]
          · simp only [mem_union, not_or] at hz
            obtain ⟨h1, h2, h3, h4, h5⟩ := hpat
            refine hno z ⟨hz.1.1.1, hz.1.1.2, hz.1.2, hz.2, h1, h2, fun u hu => ?_,
              fun u hu => ?_, ?_⟩
            · simp [rel, h3 u hu]
            · simp [rel, h4 u hu]
            · simp [rel, h5]
      _ ≤ ∑ t ∈ T, prob p (ev t) := prob_exists_le hp0.le hp1.le _ _
      _ ≤ ∑ _t ∈ T, (1 - c) ^ (n - 4 * K) := sum_le_sum fun t ht => by
          simp only [T, S, s097Small, mem_product, mem_filter, mem_univ, true_and, and_true] at ht
          by_cases hd : Disjoint t.1 t.2.2.1 ∧ Disjoint t.2.1 t.2.2.2.1
          · refine (prob_mono hp0.le hp1.le fun E h => h.2.2).trans ?_
            exact s097_noWitness_le hp0.le hp1.le _ _ _ _ _ ht.1 ht.2.1 ht.2.2.1 ht.2.2.2
              hd.1 hd.2 hq0.le hqp (Or.inl hq1)
          · have : prob p (ev t) = 0 := by
              unfold prob
              refine sum_eq_zero fun E _ => ?_
              split_ifs with h
              · exact absurd ⟨h.1, h.2.1⟩ hd
              · rfl
            rw [this]
            exact pow_nonneg (by linarith) _
      _ = T.card * (1 - c) ^ (n - 4 * K) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * (K + 1 : ℝ) ^ 4) * ((n : ℝ) + 1) ^ (4 * K) * (1 - c) ^ (n - 4 * K) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith) _)
          have hT : T.card = S.card * (S.card * (S.card * (S.card * 2))) := by
            simp [T, card_product]
          have hS : (S.card : ℝ) ≤ (K + 1) * ((n : ℝ) + 1) ^ K := by
            exact_mod_cast s097_card_small n K
          have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
          rw [hT]
          push_cast
          calc (S.card : ℝ) * (S.card * (S.card * (S.card * 2))) = 2 * (S.card : ℝ) ^ 4 := by
                ring
            _ ≤ 2 * ((K + 1) * ((n : ℝ) + 1) ^ K) ^ 4 := by gcongr
            _ = _ := by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (s097_tendsto_poly_geom (by linarith) (by linarith) _ _ _)
    (fun n => prob_nonneg hp0.le hp1.le _) hbound

/-- **Central witnesses exist almost surely** (`0 < p ≤ 1`). -/
theorem s097_tendsto_not_central {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (K : ℕ) :
    Tendsto (fun n => prob p (fun E : Config n => ¬ s097Central K (rel E))) atTop (𝓝 0) := by
  classical
  set c := p ^ (4 * K + 1)
  have hc0 : 0 < c := pow_pos hp0 _
  have hc1 : c ≤ 1 := pow_le_one₀ hp0.le hp1
  have hbound : ∀ n, prob p (fun E : Config n => ¬ s097Central K (rel E)) ≤
      (K + 1 : ℝ) * ((n : ℝ) + 1) ^ K * (1 - c) ^ (n - 4 * K) := by
    intro n
    set S := s097Small n K
    let ev : Finset (Fin n) → Config n → Prop := fun U E =>
      ∀ z, z ∉ U ∪ U ∪ ∅ ∪ ∅ → ¬ s097Pat U U ∅ ∅ true E z
    calc prob p (fun E : Config n => ¬ s097Central K (rel E))
        ≤ prob p (fun E => ∃ U ∈ S, ev U E) := by
          refine prob_mono hp0.le hp1 fun E hE => ?_
          simp only [s097Central, not_forall, not_exists] at hE
          obtain ⟨U, hU, hno⟩ := hE
          exact ⟨U, by simp [S, s097Small, hU], fun z _ hpat =>
            hno z ⟨hpat.2.2.2.2, fun u hu => ⟨hpat.1 u hu, hpat.2.1 u hu⟩⟩⟩
      _ ≤ ∑ U ∈ S, prob p (ev U) := prob_exists_le hp0.le hp1 _ _
      _ ≤ ∑ _U ∈ S, (1 - c) ^ (n - 4 * K) := sum_le_sum fun U hU => by
          simp only [S, s097Small, mem_filter, mem_univ, true_and] at hU
          exact s097_noWitness_le hp0.le hp1 U U ∅ ∅ true hU hU (by simp) (by simp)
            (by simp) (by simp) hp0.le le_rfl (Or.inr ⟨rfl, rfl, rfl⟩)
      _ = S.card * (1 - c) ^ (n - 4 * K) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith) _)
          exact_mod_cast s097_card_small n K
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (s097_tendsto_poly_geom (by linarith) (by linarith) _ _ _)
    (fun n => prob_nonneg hp0.le hp1 _) hbound

end prob

/-! ## Filtration: the finite frame property of `ML^r` -/

section filtration

variable {α : Type*}

/-- The subformulae of a formula (with repetitions). -/
def s097Sub : Formula α → List (Formula α)
  | .var a => [.var a]
  | .falsum => [.falsum]
  | .neg φ => .neg φ :: s097Sub φ
  | .conj φ ψ => .conj φ ψ :: (s097Sub φ ++ s097Sub ψ)
  | .disj φ ψ => .disj φ ψ :: (s097Sub φ ++ s097Sub ψ)
  | .imp φ ψ => .imp φ ψ :: (s097Sub φ ++ s097Sub ψ)
  | .box φ => .box φ :: s097Sub φ
  | .dia φ => .dia φ :: s097Sub φ

lemma s097_self_mem (φ : Formula α) : φ ∈ s097Sub φ := by cases φ <;> simp [s097Sub]

lemma s097_sub_trans {φ ψ : Formula α} (h : ψ ∈ s097Sub φ) : s097Sub ψ ⊆ s097Sub φ := by
  induction φ with
  | var a => simp only [s097Sub, List.mem_singleton] at h; subst h; exact List.Subset.refl _
  | falsum => simp only [s097Sub, List.mem_singleton] at h; subst h; exact List.Subset.refl _
  | neg φ ih =>
    simp only [s097Sub, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.Subset.refl _
    · exact List.Subset.trans (ih h) (List.subset_cons_self _ _)
  | conj φ χ ih1 ih2 | disj φ χ ih1 ih2 | imp φ χ ih1 ih2 =>
    simp only [s097Sub, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact List.Subset.refl _
    · exact List.Subset.trans (ih1 h) (fun x hx => by simp [s097Sub, hx])
    · exact List.Subset.trans (ih2 h) (fun x hx => by simp [s097Sub, hx])
  | box φ ih | dia φ ih =>
    simp only [s097Sub, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.Subset.refl _
    · exact List.Subset.trans (ih h) (List.subset_cons_self _ _)

lemma s097_child {φ ψ θ : Formula α} (h : ψ ∈ s097Sub φ) (hθ : θ ∈ s097Sub ψ) :
    θ ∈ s097Sub φ := s097_sub_trans h hθ

variable {W : Type*} (R : W → W → Prop) (V : α → Set W) (φ : Formula α)

open Classical in
/-- The truth profile of a point on the subformulae of `φ`. -/
noncomputable def s097Prof (w : W) : Fin (s097Sub φ).length → Bool :=
  fun k => decide (Sat R V ((s097Sub φ).get k) w)

/-- The points of the filtration: the realised profiles. -/
abbrev s097Pt : Type _ := {π : Fin (s097Sub φ).length → Bool // ∃ a, s097Prof R V φ a = π}

/-- The smallest filtration. -/
def s097RF (π ρ : s097Pt R V φ) : Prop :=
  ∃ a b, s097Prof R V φ a = π.1 ∧ s097Prof R V φ b = ρ.1 ∧ R a b

/-- Its valuation. -/
def s097VF (a : α) : Set (s097Pt R V φ) := {π | ∃ w, s097Prof R V φ w = π.1 ∧ w ∈ V a}

/-- The class of a point. -/
noncomputable def s097cls (w : W) : s097Pt R V φ := ⟨s097Prof R V φ w, w, rfl⟩

variable {R V φ}

lemma s097_prof_eq {a b : W} (h : s097Prof R V φ a = s097Prof R V φ b) {ψ : Formula α}
    (hψ : ψ ∈ s097Sub φ) : Sat R V ψ a ↔ Sat R V ψ b := by
  classical
  obtain ⟨k, hk⟩ := List.mem_iff_get.1 hψ
  have := congrFun h k
  simp only [s097Prof, hk, decide_eq_decide] at this
  exact this

lemma s097_cls_surj (π : s097Pt R V φ) : ∃ a, s097cls R V φ a = π := by
  obtain ⟨a, ha⟩ := π.2
  exact ⟨a, Subtype.ext ha⟩

/-- **The filtration lemma.** -/
lemma s097_filt_sat {ψ : Formula α} (hψ : ψ ∈ s097Sub φ) (a : W) :
    Sat (s097RF R V φ) (s097VF R V φ) ψ (s097cls R V φ a) ↔ Sat R V ψ a := by
  induction ψ generalizing a with
  | var q =>
    simp only [sat_var, s097cls]
    constructor
    · rintro ⟨w, hw, hwq⟩
      exact (s097_prof_eq hw hψ).1 hwq
    · exact fun h => ⟨a, rfl, h⟩
  | falsum => simp
  | neg θ ih =>
    have := ih (s097_child hψ (by simp [s097Sub, s097_self_mem])) a
    simp [this]
  | conj θ χ ih1 ih2 | disj θ χ ih1 ih2 | imp θ χ ih1 ih2 =>
    have h1 := ih1 (s097_child hψ (by simp [s097Sub, s097_self_mem])) a
    have h2 := ih2 (s097_child hψ (by simp [s097Sub, s097_self_mem])) a
    simp [h1, h2]
  | box θ ih =>
    have hθ := s097_child (θ := θ) hψ (by simp [s097Sub, s097_self_mem])
    simp only [sat_box]
    constructor
    · intro h b hab
      exact (ih hθ b).1 (h _ ⟨a, b, rfl, rfl, hab⟩)
    · intro h ρ hρ
      obtain ⟨a', b', ha', hb', hab'⟩ := hρ
      have hbox : Sat R V (box θ) a' := (s097_prof_eq ha' hψ).2 h
      have hρ' : ρ = s097cls R V φ b' := Subtype.ext hb'.symm
      rw [hρ']
      exact (ih hθ b').2 (hbox b' hab')
  | dia θ ih =>
    have hθ := s097_child (θ := θ) hψ (by simp [s097Sub, s097_self_mem])
    simp only [sat_dia]
    constructor
    · rintro ⟨ρ, hρ, hs⟩
      obtain ⟨a', b', ha', hb', hab'⟩ := hρ
      have hρ' : ρ = s097cls R V φ b' := Subtype.ext hb'.symm
      rw [hρ'] at hs
      have hdia : Sat R V (dia θ) a' := ⟨b', hab', (ih hθ b').1 hs⟩
      exact (s097_prof_eq ha' hψ).1 hdia
    · rintro ⟨b, hab, hb⟩
      exact ⟨_, ⟨a, b, rfl, rfl, hab⟩, (ih hθ b).2 hb⟩

instance : Finite (s097Pt R V φ) := Subtype.finite

/-- A central point of the filtration, from a central witness of representatives. -/
lemma s097_filt_central (hc : s097Central (2 ^ (s097Sub φ).length) R) :
    ∃ x, IsCentral (s097RF R V φ) x := by
  classical
  choose rep hrep using fun π : s097Pt R V φ => s097_cls_surj π
  set U : Finset W := univ.image rep
  have hU : U.card ≤ 2 ^ (s097Sub φ).length := by
    calc U.card ≤ (univ : Finset (s097Pt R V φ)).card := card_image_le
      _ = Fintype.card (s097Pt R V φ) := card_univ
      _ ≤ Fintype.card (Fin (s097Sub φ).length → Bool) :=
          Fintype.card_subtype_le _
      _ = 2 ^ (s097Sub φ).length := by simp
  obtain ⟨z, hzz, hzU⟩ := hc U hU
  refine ⟨s097cls R V φ z, ⟨z, z, rfl, rfl, hzz⟩, fun π => ?_⟩
  have hmem : rep π ∈ U := mem_image_of_mem _ (mem_univ _)
  have hπ : s097Prof R V φ (rep π) = π.1 := congrArg Subtype.val (hrep π)
  exact ⟨⟨z, rep π, rfl, hπ, (hzU _ hmem).1⟩, ⟨rep π, z, hπ, rfl, (hzU _ hmem).2⟩⟩

/-- A finite frame on some `Fin k` with the same validity and a central point. -/
lemma s097_toFin {S : Type*} [Finite S] {RF : S → S → Prop} {x : S} (hx : IsCentral RF x)
    {φ : Formula α} (h : ¬ ValidOn RF φ) :
    ∃ (k : ℕ) (RF' : Fin k → Fin k → Prop), (∃ x, IsCentral RF' x) ∧ ¬ ValidOn RF' φ := by
  classical
  have := Fintype.ofFinite S
  let e := Fintype.equivFin S
  refine ⟨Fintype.card S, fun i j => RF (e.symm i) (e.symm j), ⟨e x, ?_⟩, fun hv => h ?_⟩
  · refine ⟨by simpa using hx.1, fun u => ?_⟩
    simpa using hx.2 (e.symm u)
  · refine ValidOn.of_mapsOnto ⟨e.symm, e.symm.surjective, fun _ _ h => h, fun u t ht => ?_⟩ hv
    exact ⟨e t, by simpa using ht, by simp⟩

/-- **Filtration.** A frame with central witnesses for all sets of at most `2^N` points
(`N = |Sub φ|`) that refutes `φ` gives a finite frame with a central point that refutes `φ`. -/
theorem s097_filtration (hc : s097Central (2 ^ (s097Sub φ).length) R) {w : W}
    (h : ¬ Sat R V φ w) :
    ∃ (k : ℕ) (RF : Fin k → Fin k → Prop), (∃ x, IsCentral RF x) ∧ ¬ ValidOn RF φ := by
  obtain ⟨x, hx⟩ := s097_filt_central (V := V) hc
  refine s097_toFin hx fun hv => h ?_
  exact (s097_filt_sat (s097_self_mem φ) w).1 (hv _ _)

/-- **The finite frame property of `ML^r`** (Goranko and Kapron 2003): `φ ∈ ML^r` iff `φ` is valid
on every finite frame with a central point. -/
theorem s097_ffp {φ : Formula α} :
    φ ∈ MLr α ↔ ∀ (k : ℕ) (RF : Fin k → Fin k → Prop), (∃ x, IsCentral RF x) → ValidOn RF φ := by
  constructor
  · rintro hφ k RF ⟨x, hx⟩
    exact validOn_MLr hx hφ
  · intro h W R _ hEP V w
    by_contra hw
    obtain ⟨k, RF, hc, hnv⟩ := s097_filtration (hEP.s097Central _) hw
    exact hnv (h k RF hc)

/-- **`ML^r ⊆ ML^as`** (Goranko and Kapron 2003), for every `0 < p ≤ 1`. -/
theorem s097_MLr_subset_MLas {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) : MLr α ⊆ MLas p α := by
  intro φ hφ
  set K := 2 ^ (s097Sub φ).length
  have ht := s097_tendsto_not_central hp0 hp1 K
  refine mem_MLas_of_lower hp0.le hp1
    (fun n => 1 - prob p (fun E : Config n => ¬ s097Central K (rel E)))
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht) fun n => ?_
  have hs := prob_add_not (p := p) (fun E : Config n => s097Central K (rel E))
  have : prob p (fun E : Config n => s097Central K (rel E)) ≤ Pn p n φ :=
    prob_mono hp0.le hp1 fun E hc V w => by
      by_contra hw
      obtain ⟨k, RF, ⟨x, hx⟩, hnv⟩ := s097_filtration hc hw
      exact hnv (validOn_MLr hx hφ)
  linarith

end filtration

/-! ## Corollary 97 -/

section cor97

variable {p : ℝ}

/-- `ML^r` is closed under derivation (soundness on the frames with the extension property). -/
theorem s097_MLr_normal {α : Type*} {φ : Formula α} (h : Derives (MLr α) φ) : φ ∈ MLr α := by
  intro W R hW hEP
  exact Derives.sound (fun ψ (hψ : ψ ∈ MLr α) => hψ W R hW hEP) h

/-- `L_𝔅 = ML^r ⊕ {χ_ℱ : ℱ ∈ 𝔅}` for a set `𝔅` of finite frames on `Fin k`. -/
def s097LB (B : Set (Σ k : ℕ, Fin k → Fin k → Prop)) : Set (Formula ℕ) :=
  {φ | Derives (MLr ℕ ∪ {ψ | ∃ F ∈ B, ψ = chiNat F.2}) φ}

/-- `𝔄`: the absent finite frames with a central point (on `Fin k`). -/
def s097A (p : ℝ) : Set (Σ k : ℕ, Fin k → Fin k → Prop) :=
  {F | (∃ x, IsCentral F.2 x) ∧ Absent p F.2}

/-- `L_𝔄`, the logic of Conjecture 4.5. -/
def s097LA (p : ℝ) : Set (Formula ℕ) := s097LB (s097A p)

/-- Absence transfers up along `↠` (if `ℱ ↠ ℱ'` and `ℱ'` is absent, so is `ℱ`). -/
lemma s097_absent_of_mapsOnto (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {S S' : Type*} {RF : S → S → Prop}
    {RF' : S' → S' → Prop} (h : MapsOnto RF RF') (hA : Absent p RF') : Absent p RF :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hA
    (fun _ => prob_nonneg hp0 hp1 _) (fun _ => prob_mono hp0 hp1 fun _ hE => hE.trans h)

/-- An image of a present frame is not absent. -/
lemma s097_not_absent_of_present (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {S S' : Type*} {R₀ : S → S → Prop}
    {RF : S' → S' → Prop} (hP : Present p R₀) (h : MapsOnto R₀ RF) : ¬ Absent p RF := by
  intro hA
  have := tendsto_nhds_unique hP (s097_absent_of_mapsOnto hp0 hp1 h hA)
  norm_num at this

/-- **S97, first part**: `L_𝔄 ⊆ ML^as` (for `0 < p ≤ 1`). More generally `L_𝔅 ⊆ ML^as` for every
set `𝔅` of absent frames. -/
theorem S097_sub_LB (hp0 : 0 < p) (hp1 : p ≤ 1) {B : Set (Σ k : ℕ, Fin k → Fin k → Prop)}
    (hB : ∀ F ∈ B, Absent p F.2) : s097LB B ⊆ MLas p ℕ := by
  intro φ hφ
  refine MLas_normal hp0.le hp1 (Derives.mono ?_ hφ)
  rintro ψ (hψ | ⟨F, hF, rfl⟩)
  · exact s097_MLr_subset_MLas hp0 hp1 hψ
  · rw [chiNat, mem_MLas_subst_var_iff Fin.val_injective]
    exact (chi_mem_MLas_iff_absent hp0 hp1 _).2 (hB F hF)

theorem S097_sub (hp0 : 0 < p) (hp1 : p ≤ 1) : s097LA p ⊆ MLas p ℕ :=
  S097_sub_LB hp0 hp1 fun _ hF => hF.2

/-- **S97, general form** (`0 < p < 1`): if every frame of `𝔅` is absent and `𝔅` contains, for
infinitely many odd primes `r`, a frame isomorphic to `C_r`, then `L_𝔅` is not finitely
axiomatisable over `ML^r`. -/
theorem S097_general (hp0 : 0 < p) (hp1 : p < 1) (B : Set (Σ k : ℕ, Fin k → Fin k → Prop))
    (hB : ∀ F ∈ B, Absent p F.2)
    (hC : ∀ N : ℕ, ∃ r, N < r ∧ r.Prime ∧ r ≠ 2 ∧ ∃ F ∈ B, s014Iso (CycleFrame r) F.2) :
    ¬ ∃ Ψ : Finset (Formula ℕ), ∀ φ, φ ∈ s097LB B ↔ Derives (MLr ℕ ∪ ↑Ψ) φ := by
  classical
  rintro ⟨Ψ, hΨ⟩
  -- the axioms used by the derivations of the formulae of `Ψ`
  have hcomp : ∀ ψ ∈ Ψ, ∃ Γ₀ : Finset (Formula ℕ),
      (↑Γ₀ : Set (Formula ℕ)) ⊆ MLr ℕ ∪ {χ | ∃ F ∈ B, χ = chiNat F.2} ∧ Derives ↑Γ₀ ψ :=
    fun ψ hψ => Derives.compact ((hΨ ψ).2 (Derives.ax (Or.inr hψ)))
  choose! Γ₀ hΓ₀ hd using hcomp
  set Γ := Ψ.biUnion Γ₀
  let size : Formula ℕ → ℕ := fun χ => if h : ∃ F ∈ B, χ = chiNat F.2 then h.choose.1 else 0
  set N := Γ.sup size
  obtain ⟨r, hrN, hr, hr2, Fr, hFr, hiso⟩ := hC N
  -- `C_r` validates every axiom used
  have hvalid : ∀ γ ∈ Γ, ValidOn (CycleFrame r) γ := by
    intro γ hγ
    obtain ⟨ψ, hψ, hγψ⟩ := mem_biUnion.1 hγ
    rcases hΓ₀ ψ hψ hγψ with hγ' | hγ'
    · exact validOn_MLr (cycleFrame_central r) hγ'
    · have hex : ∃ F ∈ B, γ = chiNat F.2 := hγ'
      obtain ⟨hF, heq⟩ := hex.choose_spec
      have hsz : size γ = hex.choose.1 := by simp only [size, hex, ↓reduceDIte]
      have hle : hex.choose.1 ≤ N := hsz ▸ Finset.le_sup (f := size) hγ
      rw [heq, validOn_chiNat_iff]
      have hA := hB _ hF
      refine S016_valid_chi hr hr2 _ (fun h => ?_) (fun h => ?_) (fun h => ?_)
      · exact s097_not_absent_of_present hp0.le hp1.le (S016a.{0} hr hr2 hp0 hp1).2.1
          h.mapsOnto hA
      · exact s097_not_absent_of_present hp0.le hp1.le (S016a.{0} hr hr2 hp0 hp1).2.2.1
          h.mapsOnto hA
      · have := h.card_eq
        simp only [Fintype.card_option, Fintype.card_fin] at this
        omega
  have hΨv : ∀ ψ ∈ Ψ, ValidOn (CycleFrame r) ψ := fun ψ hψ =>
    Derives.sound (fun γ hγ => hvalid γ (mem_biUnion.2 ⟨ψ, hψ, hγ⟩)) (hd ψ hψ)
  -- so `C_r` validates `L_𝔅`, but refutes `χ_{F_r}`
  have hall : ∀ φ ∈ s097LB B, ValidOn (CycleFrame r) φ := fun φ hφ =>
    Derives.sound (fun ψ hψ => by
      rcases hψ with h | h
      · exact validOn_MLr (cycleFrame_central r) h
      · exact hΨv ψ h) ((hΨ φ).1 hφ)
  have hmem : chiNat Fr.2 ∈ s097LB B := Derives.ax (Or.inr ⟨Fr, hFr, rfl⟩)
  have hv := hall _ hmem
  rw [validOn_chiNat_iff] at hv
  have : Nonempty (Option (Fin r)) := ⟨none⟩
  exact (lemma_2_2 (CycleFrame r) (cycleFrame_central r).twoStepComplete Fr.2).2
    hiso.mapsOnto hv

/-- A copy of `C_r` on `Fin (r + 1)`. -/
noncomputable def s097CycleFin (r : ℕ) : Σ k : ℕ, Fin k → Fin k → Prop :=
  ⟨r + 1, fun i j => CycleFrame r (finSuccEquiv r i) (finSuccEquiv r j)⟩

lemma s097_cycleFin_iso (r : ℕ) : s014Iso (CycleFrame r) (s097CycleFin r).2 :=
  ⟨(finSuccEquiv r).symm, fun u v => by
    exact Iff.of_eq (congrArg₂ (CycleFrame r) (Equiv.apply_symm_apply (finSuccEquiv r) u).symm
      (Equiv.apply_symm_apply (finSuccEquiv r) v).symm)⟩

/-- **S97** (`0 < p < 1`): `L_𝔄` is not finitely axiomatisable over `ML^r`. -/
theorem S097_not_fin_ax (hp0 : 0 < p) (hp1 : p < 1) :
    ¬ ∃ Ψ : Finset (Formula ℕ), ∀ φ, φ ∈ s097LA p ↔ Derives (MLr ℕ ∪ ↑Ψ) φ := by
  refine S097_general hp0 hp1 (s097A p) (fun _ hF => hF.2) fun N => ?_
  obtain ⟨r, hr, hrN⟩ := Nat.exists_infinite_primes (N + 3)
  refine ⟨r, by omega, hrN, by omega, s097CycleFin r, ⟨?_, ?_⟩, s097_cycleFin_iso r⟩
  · obtain ⟨e, he⟩ := s097_cycleFin_iso r
    refine ⟨e none, ?_, fun u => ?_⟩
    · rw [← he]; exact (cycleFrame_central r).1
    · obtain ⟨v, rfl⟩ := e.surjective u
      rw [← he, ← he]; exact (cycleFrame_central r).2 v
  · have hr3 : 3 ≤ r := by omega
    obtain ⟨e, he⟩ := s097_cycleFin_iso r
    refine s097_absent_of_mapsOnto hp0.le hp1.le ⟨e.symm, e.symm.surjective, fun u v h => ?_,
      fun u t ht => ⟨e t, ?_, by simp⟩⟩ (S016a.{0} hrN (by omega) hp0 hp1).1
    · rw [he]; simpa using h
    · rw [he] at ht; simpa using ht

/-- **S97, last sentence**: if Conjecture 4.5 holds (`L_𝔄 = ML^as`), then `ML^as` is not finitely
axiomatisable over `ML^r` (Conjecture 4.8). (S171 proves the conclusion unconditionally.) -/
theorem S097_conj (hp0 : 0 < p) (hp1 : p < 1) (h : s097LA p = MLas p ℕ) :
    ¬ ∃ Ψ : Finset (Formula ℕ), ∀ φ, φ ∈ MLas p ℕ ↔ Derives (MLr ℕ ∪ ↑Ψ) φ := by
  rw [← h]; exact S097_not_fin_ax hp0 hp1

end cor97

end Modal
