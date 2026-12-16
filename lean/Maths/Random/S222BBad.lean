import Maths.Random.S222BProb

/-!
# S222(b): `P(H | D) → 1`

`pr_badB_le`: for `(S, r, J)` and a natural `m` with `m < μ₀ ≤ μ_σ` for every admissible signature
`σ` (`μ_σ = N P(σ)/β` the conditional mean of `|V_σ|`, `N = |(S ∪ {r})ᶜ|`):

  `P(Dj ∧ ¬Hb) ≤ P(Dj) · 16 (μ₀/(μ₀-m)² + n 2^{-m})`.

For each of the (at most 16) signatures: `|V_σ| < m` (Chebyshev restricted to `Dj`, as in Theorem
207, instead of the book's Chernoff bound), or `|V_σ| ≥ m` and some point other than `r` has no
arrow into `V_σ` (conditioning on the arrows at `r` and into `S ∪ {r}`, which decide `Dj` and the
`V_σ`; the arrows from points other than `r` to points outside `S ∪ {r}` are fair coins; the
book's "fair coins" step).
-/

namespace Modal.S222

open Modal.Random Modal.S207 Modal.S208 Finset

variable {n : ℕ} {S : Finset (Fin n)} {r : Fin n} {J : Finset (Fin n)}

lemma pbJ_nonneg (j : ℕ) (b : Bool) : 0 ≤ pbJ j b := by
  have : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  cases b <;> simp only [pbJ] <;> norm_num; linarith

/-- The points outside `S ∪ {r}` with signature `σ`. -/
noncomputable def Vs (S : Finset (Fin n)) (r : Fin n) (J : Finset (Fin n))
    (σ : Bool × Bool × Bool × Bool) (x : St n) : Finset (Fin n) := by
  classical exact (insert r S)ᶜ.filter fun v => sig4 S r J v x = σ

lemma mem_Vs {σ : Bool × Bool × Bool × Bool} {x : St n} {v : Fin n} :
    v ∈ Vs S r J σ x ↔ v ∈ (insert r S)ᶜ ∧ sig4 S r J v x = σ := by
  classical
  simp [Vs]

/-- The arrows deciding `Dj` and the signatures. -/
def Kj (S : Finset (Fin n)) (r : Fin n) : Set (Fin n × Fin n) :=
  {i | i.1 = r ∨ i.2 ∈ S ∨ i.2 = r}

lemma dep_Dj : Modal.Random.DependsOn (Dj S r J) (Kj S r) := by
  have h1 := (dep_Dr (S := S) (r := r)).mono (K' := Kj S r) (fun i hi => by
    rcases hi with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h))
  have h2 : Modal.Random.DependsOn (Jm S r J) (Kj S r) := by
    intro x y h
    exact forall₂_congr fun s hs => by rw [h (s, r) (Or.inr (Or.inr rfl))]
  exact (h1.and h2).mono (Set.union_subset le_rfl le_rfl)

lemma Vs_dep (_hJ : J ⊆ S) (σ : Bool × Bool × Bool × Bool) {x y : St n}
    (h : ∀ i ∈ Kj S r, x i = y i) : Vs S r J σ x = Vs S r J σ y := by
  ext v
  simp only [mem_Vs]
  refine and_congr_right fun _ => ?_
  have := dep_sig4 (r := r) _hJ v σ x y (fun i hi => h i (by
    simp only [Kw, Kv, coe_union, coe_singleton, coe_product, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_prod] at hi
    rcases hi with (h1 | ⟨-, h2⟩) | h3
    · exact Or.inl (by rw [h1])
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (by rw [h3]))))
  exact this

lemma dep_noArrowJ (Q : Finset (Fin n)) (hQ : Q ⊆ (insert r S)ᶜ) :
    Modal.Random.DependsOn (fun x : St n => ∃ u ∈ univ.erase r, ∀ u' ∈ Q, x (u, u') = false)
      (Kj S r)ᶜ := by
  intro x y h
  show (∃ u ∈ univ.erase r, ∀ u' ∈ Q, x (u, u') = false) ↔
    (∃ u ∈ univ.erase r, ∀ u' ∈ Q, y (u, u') = false)
  refine exists_congr fun u => and_congr_right fun hu => forall₂_congr fun u' hu' => ?_
  have hq := mem_compl.1 (hQ hu')
  have : (u, u') ∈ (Kj S r)ᶜ := by
    simp only [Kj, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or]
    exact ⟨ne_of_mem_erase hu, fun h' => hq (mem_insert_of_mem h'),
      fun h' => hq (h' ▸ mem_insert_self _ _)⟩
  rw [h _ this]

/-- Few points of signature `σ`. -/
lemma pr_Bsmall (hr : r ∉ S) (hJ : J ⊆ S) {σ : Bool × Bool × Bool × Bool}
    (hσ : ok (toQ σ) = true) {m : ℝ}
    (hm : m < (insert r S)ᶜ.card * (ps J.card (S \ J).card σ / beta S.card)) :
    pr (1 / 2) (fun x => Dj S r J x ∧ ((Vs S r J σ x).card : ℝ) < m) ≤
      pr (1 / 2) (Dj S r J) * ((insert r S)ᶜ.card * (ps J.card (S \ J).card σ / beta S.card) /
        ((insert r S)ᶜ.card * (ps J.card (S \ J).card σ / beta S.card) - m) ^ 2) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set q := ps J.card (S \ J).card σ / beta S.card
  set μ := ((insert r S)ᶜ.card : ℝ) * q
  have hq0 : 0 ≤ q := by
    have := beta_pos S.card
    have := pbJ_nonneg J.card σ.2.2.1
    have := pbJ_nonneg (S \ J).card σ.2.2.2
    unfold q ps; positivity
  have hC := s207_cheb (insert r S)ᶜ (Dj S r J) (fun v x => sig4 S r J v x = σ) hq0
    (fun v hv => by
      rw [pr_Dj_one hr _ (fun v => dep_sig4 hJ v σ) (fun v x h => cond_of_sig4 hJ hσ h) hv,
        pr_sig4 hr hJ (mem_compl.1 hv)])
    (fun v hv v' hv' h => by
      rw [pr_Dj_two hr _ (fun v => dep_sig4 hJ v σ) (fun v x h => cond_of_sig4 hJ hσ h) hv hv'
        h, pr_sig4 hr hJ (mem_compl.1 hv), pr_sig4 hr hJ (mem_compl.1 hv')]
      ring)
    (s := μ - m) (by linarith)
  refine le_trans (pr_mono hp hp1 fun x hx => ⟨hx.1, ?_⟩) hC
  have h3 : μ - m ≤ |((Vs S r J σ x).card : ℝ) - (insert r S)ᶜ.card * q| := by
    rw [abs_sub_comm, abs_of_pos (by linarith [hx.2])]
    linarith [hx.2]
  convert h3 using 5
  ext v; simp [mem_Vs]

/-- Many points of signature `σ`, but some point misses them. -/
lemma pr_Bmiss (hJ : J ⊆ S) (σ : Bool × Bool × Bool × Bool) (m : ℕ) :
    pr (1 / 2) (fun x => Dj S r J x ∧ m ≤ (Vs S r J σ x).card ∧
      ∃ u ∈ univ.erase r, ∀ u' ∈ Vs S r J σ x, x (u, u') = false) ≤
      pr (1 / 2) (Dj S r J) * (n * (1 / 2) ^ m) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have key := s055_pr_condition_mul hp hp1 (K := Kj S r) (Dj S r J) dep_Dj (Vs S r J σ)
    (fun x y h => Vs_dep hJ σ h) (fun Q => m ≤ Q.card ∧ Q ⊆ (insert r S)ᶜ)
    (fun Q x => ∃ u ∈ univ.erase r, ∀ u' ∈ Q, x (u, u') = false)
    (fun Q hQ => dep_noArrowJ Q hQ.2) (ε := n * (1 / 2) ^ m) (by positivity)
    (fun Q hQ => (pr_noArrow_le' _ Q).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hQ.1) (by positivity)))
  refine le_trans (pr_mono hp hp1 fun x hx => ?_) key
  exact ⟨hx.1, ⟨hx.2.1, fun v hv => (mem_Vs.1 hv).1⟩, hx.2.2⟩

/-- The admissible signatures. -/
noncomputable def W4 : Finset (Bool × Bool × Bool × Bool) :=
  univ.filter fun σ => ok (toQ σ) = true

lemma card_W4 : W4.card ≤ 16 := by
  calc W4.card ≤ (univ : Finset (Bool × Bool × Bool × Bool)).card := card_filter_le _ _
    _ = 16 := rfl

/-- **`P(Dj ∧ ¬Hb) ≤ 16 ε P(Dj)`.** -/
theorem pr_badB_le (hr : r ∉ S) (hJ : J ⊆ S) {m : ℕ} {μ0 : ℝ} (hm : (m : ℝ) < μ0)
    (hμ : ∀ σ ∈ W4, μ0 ≤ (insert r S)ᶜ.card * (ps J.card (S \ J).card σ / beta S.card)) :
    pr (1 / 2) (fun x => Dj S r J x ∧ ¬ Hb S r J x) ≤
      pr (1 / 2) (Dj S r J) * (16 * (μ0 / (μ0 - m) ^ 2 + n * (1 / 2) ^ m)) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set E1 : Bool × Bool × Bool × Bool → St n → Prop :=
    fun σ x => Dj S r J x ∧ ((Vs S r J σ x).card : ℝ) < m
  set E2 : Bool × Bool × Bool × Bool → St n → Prop :=
    fun σ x => Dj S r J x ∧ m ≤ (Vs S r J σ x).card ∧
      ∃ u ∈ univ.erase r, ∀ u' ∈ Vs S r J σ x, x (u, u') = false
  have hsplit : ∀ x, (Dj S r J x ∧ ¬ Hb S r J x) → ∃ σ ∈ W4, E1 σ x ∨ E2 σ x := by
    rintro x ⟨hD, hH⟩
    simp only [Hb, not_forall, not_exists, not_and] at hH
    obtain ⟨c, a, b1, b0, hok, u, hur, hno⟩ := hH
    refine ⟨(c, a, b1, b0), mem_filter.2 ⟨mem_univ _, hok⟩, ?_⟩
    by_cases hc : m ≤ (Vs S r J (c, a, b1, b0) x).card
    · refine Or.inr ⟨hD, hc, u, mem_erase.2 ⟨hur, mem_univ _⟩, fun u' hu' => ?_⟩
      obtain ⟨h1, h2⟩ := mem_Vs.1 hu'
      have := hno u' h1 (by rw [sigv_eq, h2]; rfl)
      simpa using this
    · refine Or.inl ⟨hD, ?_⟩
      push Not at hc
      exact_mod_cast hc
  have hterm : ∀ σ ∈ W4, pr (1 / 2) (fun x => E1 σ x ∨ E2 σ x) ≤
      pr (1 / 2) (Dj S r J) * (μ0 / (μ0 - m) ^ 2 + n * (1 / 2) ^ m) := by
    intro σ hσ
    have hok : ok (toQ σ) = true := (mem_filter.1 hσ).2
    have hμσ := hμ σ hσ
    have h1 := pr_Bsmall (m := (m : ℝ)) hr hJ hok (by linarith)
    have h1' : pr (1 / 2) (E1 σ) ≤ pr (1 / 2) (Dj S r J) * (μ0 / (μ0 - m) ^ 2) := by
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (pr_nonneg hp hp1 _))
      exact mu_ratio_mono hm hμσ hm0
    have h2 := pr_Bmiss (r := r) hJ σ m
    refine (pr_or_le hp hp1 _ _).trans ?_
    have : pr (1 / 2) (E2 σ) ≤ pr (1 / 2) (Dj S r J) * (n * (1 / 2) ^ m) := h2
    nlinarith
  have hPD : 0 ≤ pr (1 / 2) (Dj S r J) := pr_nonneg hp hp1 _
  have hε0 : 0 ≤ μ0 / (μ0 - m) ^ 2 + n * (1 / 2) ^ m := by
    have : 0 < μ0 := by linarith
    positivity
  calc pr (1 / 2) (fun x => Dj S r J x ∧ ¬ Hb S r J x)
      ≤ pr (1 / 2) (fun x => ∃ σ ∈ W4, E1 σ x ∨ E2 σ x) := pr_mono hp hp1 hsplit
    _ ≤ ∑ σ ∈ W4, pr (1 / 2) (fun x => E1 σ x ∨ E2 σ x) := pr_exists_le hp hp1 _ _
    _ ≤ ∑ _σ ∈ W4, pr (1 / 2) (Dj S r J) * (μ0 / (μ0 - m) ^ 2 + n * (1 / 2) ^ m) :=
        Finset.sum_le_sum hterm
    _ = W4.card * (pr (1 / 2) (Dj S r J) * (μ0 / (μ0 - m) ^ 2 + n * (1 / 2) ^ m)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 16 * (pr (1 / 2) (Dj S r J) * (μ0 / (μ0 - m) ^ 2 + n * (1 / 2) ^ m)) := by
        gcongr; exact_mod_cast card_W4
    _ = _ := by ring

end Modal.S222
