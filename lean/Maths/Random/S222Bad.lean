import Maths.Random.S222Ratio

/-!
# S222: the conditions `G` given `D` (the book's proof of (a))

`pr_badA_le`: with `O = (S ∪ {r})ᶜ`, `N = |O|`, `π = 2^{-(k+1)}/β`, `μ = Nπ` (the conditional
mean of `|E|`), a natural `m < μ` and a natural `M ≥ 2μ - m`,

  `P(D ∧ ¬G) ≤ P(D) (μ/(μ-m)² + n 2^{-m} + n 2^{-(N-M)} + (1/(2β))^N)`.

The four terms: `|E|` deviates from `μ` by at least `μ - m` (Chebyshev restricted to `D`, Theorem
207's `s207_cheb`, with the factorial moments `P(D ∧ X ⊆ E) = P(D) π^{|X|}`); some point outside
`S ∪ {r}` has no arrow into `E` while `|E| ≥ m` (the book: `n 2^{-1.2k}`); some point other than
`r` has no arrow to `O \ E` while `|E| ≤ M` (the book: the points outside `S` with an arrow into
`S`, `n 0.51^{n/3}`); `r` has no successor (then `r` has no arrow to `O \ E`). The second and third
are the book's "fair coins": the arrows from points other than `r` to points outside `S` are
independent of `D` and of `E` (conditioning, `s055_pr_condition_mul`). The book's Chernoff bound
for `|E|` is replaced by Chebyshev.
-/

namespace Modal.S222

open Modal.Random Modal.S207 Finset

variable {n : ℕ} {S : Finset (Fin n)} {r : Fin n}

/-- `π = 2^{-(k+1)}/β`. -/
noncomputable def piE (k : ℕ) : ℝ := (1 / 2) ^ (k + 1) / beta k

lemma pr_Dr_inE_one (hr : r ∉ S) {v : Fin n} (hv : v ∈ (insert r S)ᶜ) :
    pr (1 / 2) (fun x => Dr S r x ∧ inE S v x) = piE S.card * pr (1 / 2) (Dr S r) := by
  have h := pr_Dr_inE hr {v} (by simpa using hv)
  rw [pr_congr (B := fun x => Dr S r x ∧ ∀ u ∈ ({v} : Finset _), inE S u x)
    (fun x => by simp), h, pr_Dr hr, piE]
  have hN : 1 ≤ (insert r S)ᶜ.card := Finset.card_pos.2 ⟨v, hv⟩
  have hb := (beta_pos S.card).ne'
  obtain ⟨N', hN'⟩ : ∃ N', (insert r S)ᶜ.card = N' + 1 := ⟨(insert r S)ᶜ.card - 1, by omega⟩
  rw [card_singleton, hN', Nat.add_sub_cancel, pow_succ (beta S.card) N']
  field_simp

lemma pr_Dr_inE_two (hr : r ∉ S) {v v' : Fin n} (hv : v ∈ (insert r S)ᶜ)
    (hv' : v' ∈ (insert r S)ᶜ) (h : v ≠ v') :
    pr (1 / 2) (fun x => Dr S r x ∧ inE S v x ∧ inE S v' x) =
      piE S.card ^ 2 * pr (1 / 2) (Dr S r) := by
  have hsub : ({v, v'} : Finset (Fin n)) ⊆ (insert r S)ᶜ := by
    intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
  have h2 := pr_Dr_inE hr {v, v'} hsub
  rw [pr_congr (B := fun x => Dr S r x ∧ ∀ u ∈ ({v, v'} : Finset _), inE S u x)
    (fun x => by simp), h2, pr_Dr hr, piE]
  have hN : 2 ≤ (insert r S)ᶜ.card := by
    have := Finset.card_le_card hsub; rwa [card_pair h] at this
  have hb := (beta_pos S.card).ne'
  obtain ⟨N', hN'⟩ : ∃ N', (insert r S)ᶜ.card = N' + 2 := ⟨(insert r S)ᶜ.card - 2, by omega⟩
  rw [card_pair h, hN', Nat.add_sub_cancel, pow_add (beta S.card) N' 2]
  field_simp

/-- The arrows that `D` and `E` depend on. -/
def Kr (S : Finset (Fin n)) (r : Fin n) : Set (Fin n × Fin n) := {i | i.1 = r ∨ i.2 ∈ S}

lemma dep_Dr : Modal.Random.DependsOn (Dr S r) (Kr S r) := by
  intro x y h
  simp only [Dr, Ain, Nr, S207.cond]
  refine and_congr (forall₂_congr fun u hu => forall₂_congr fun v hv => by
    rw [h (u, v) (Or.inr hv)]) (and_congr (forall₂_congr fun v _ => by
    rw [h (r, v) (Or.inl rfl)]) (forall₂_congr fun v _ => not_congr (and_congr ?_ ?_)))
  · rw [h (r, v) (Or.inl rfl)]
  · exact forall₂_congr fun s hs => by rw [h (v, s) (Or.inr hs)]

lemma Eset_dep {x y : St n} (h : ∀ i ∈ Kr S r, x i = y i) : Eset S r x = Eset S r y := by
  ext v
  simp only [mem_Eset, inE]
  exact and_congr_right fun _ => forall₂_congr fun s hs => by rw [h (v, s) (Or.inr hs)]

lemma Eset_sub (x : St n) : Eset S r x ⊆ (insert r S)ᶜ :=
  fun _v hv => mem_compl.2 (mem_Eset.1 hv).1

/-- No arrow from some `v ∈ A` to the points of `Q` (a union bound). -/
lemma pr_noArrow_le' (A : Finset (Fin n)) (Q : Finset (Fin n)) :
    pr (1 / 2) (fun x : St n => ∃ v ∈ A, ∀ u ∈ Q, x (v, u) = false) ≤ n * (1 / 2) ^ Q.card := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  refine (pr_exists_le hp hp1 _ _).trans ?_
  have : ∀ v ∈ A, pr (1 / 2) (fun x : St n => ∀ u ∈ Q, x (v, u) = false) = (1 / 2) ^ Q.card :=
    fun v _ => by
      have := s055_pr_noSee (p := (1 / 2 : ℝ)) v Q
      rwa [half_sub] at this
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc (A.card : ℝ) ≤ (univ : Finset (Fin n)).card := by exact_mod_cast card_le_univ _
    _ = n := by simp

lemma dep_noArrow' (A Q : Finset (Fin n)) (hA : r ∉ A) (hQ : Q ⊆ (insert r S)ᶜ) :
    Modal.Random.DependsOn (fun x : St n => ∃ v ∈ A, ∀ u ∈ Q, x (v, u) = false) (Kr S r)ᶜ := by
  intro x y h
  show (∃ v ∈ A, ∀ u ∈ Q, x (v, u) = false) ↔ (∃ v ∈ A, ∀ u ∈ Q, y (v, u) = false)
  refine exists_congr fun v => and_congr_right fun hv => forall₂_congr fun u hu => ?_
  have : (v, u) ∈ (Kr S r)ᶜ := by
    simp only [Kr, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or]
    refine ⟨fun e => hA (e ▸ hv), fun hu' => ?_⟩
    exact mem_compl.1 (hQ hu) (mem_insert_of_mem hu')
  rw [h _ this]

lemma notMem_O : r ∉ (insert r S)ᶜ := fun h => mem_compl.1 h (mem_insert_self _ _)

/-- `P(D ∧ |E| ≥ m ∧ some v ∈ O misses E) ≤ P(D) n 2^{-m}`. -/
lemma pr_A3 (m : ℕ) :
    pr (1 / 2) (fun x => Dr S r x ∧ m ≤ (Eset S r x).card ∧
      ∃ v ∈ (insert r S)ᶜ, ∀ u ∈ Eset S r x, x (v, u) = false) ≤
      pr (1 / 2) (Dr S r) * (n * (1 / 2) ^ m) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have key := s055_pr_condition_mul hp hp1 (K := Kr S r) (Dr S r) dep_Dr (Eset S r)
    (fun x y h => Eset_dep h) (fun Q => m ≤ Q.card ∧ Q ⊆ (insert r S)ᶜ)
    (fun Q x => ∃ v ∈ (insert r S)ᶜ, ∀ u ∈ Q, x (v, u) = false)
    (fun Q hQ => dep_noArrow' _ Q notMem_O hQ.2) (ε := n * (1 / 2) ^ m) (by positivity)
    (fun Q hQ => (pr_noArrow_le' _ Q).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hQ.1) (by positivity)))
  refine le_trans (pr_mono hp hp1 fun x hx => ?_) key
  exact ⟨hx.1, ⟨hx.2.1, Eset_sub x⟩, hx.2.2⟩

/-- `P(D ∧ |E| ≤ M ∧ some u ≠ r misses O \ E) ≤ P(D) n 2^{-(N-M)}`. -/
lemma pr_A4 (M : ℕ) :
    pr (1 / 2) (fun x => Dr S r x ∧ (Eset S r x).card ≤ M ∧
      ∃ u ∈ univ.erase r, ∀ t ∈ (insert r S)ᶜ \ Eset S r x, x (u, t) = false) ≤
      pr (1 / 2) (Dr S r) * (n * (1 / 2) ^ ((insert r S)ᶜ.card - M)) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have key := s055_pr_condition_mul hp hp1 (K := Kr S r) (Dr S r) dep_Dr (Eset S r)
    (fun x y h => Eset_dep h) (fun Q => Q.card ≤ M ∧ Q ⊆ (insert r S)ᶜ)
    (fun Q x => ∃ u ∈ univ.erase r, ∀ t ∈ (insert r S)ᶜ \ Q, x (u, t) = false)
    (fun Q _ => dep_noArrow' _ _ (notMem_erase r univ) sdiff_subset)
    (ε := n * (1 / 2) ^ ((insert r S)ᶜ.card - M)) (by positivity)
    (fun Q hQ => (pr_noArrow_le' _ _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (by rw [card_sdiff_of_subset hQ.2]; omega)) (by positivity)))
  refine le_trans (pr_mono hp hp1 fun x hx => ?_) key
  exact ⟨hx.1, ⟨hx.2.1, Eset_sub x⟩, hx.2.2⟩

/-- `P(D ∧ r has no arrow into O) = P(D) (1/(2β))^N`. -/
lemma pr_A5 (hr : r ∉ S) :
    pr (1 / 2) (fun x => Dr S r x ∧ ∀ t ∈ (insert r S)ᶜ, x (r, t) = false) ≤
      pr (1 / 2) (Dr S r) * (1 / (2 * beta S.card)) ^ (insert r S)ᶜ.card := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hb := beta_pos S.card
  rw [pr_congr (B := fun x => Ain S x ∧ Nr S r x ∧
      ∀ v ∈ (insert r S)ᶜ, (fun v x => x (r, v) = false) v x) (fun x => by
    simp only [Dr]
    constructor
    · rintro ⟨⟨h1, h2, -⟩, h3⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2, fun v hv => cond_of_inE (h3 v hv)⟩, h3⟩)]
  rw [pr_prod hr _ (fun v _ => by
    intro x y hh; show x (r, v) = false ↔ y (r, v) = false; rw [hh (r, v) (by simp [Kv])])]
  have e1 : ∀ v ∈ (insert r S)ᶜ, pr (1 / 2) (fun x : St n => x (r, v) = false) = 1 / 2 := by
    intro v _
    rw [pr_congr (B := fun x : St n => ∀ i ∈ ({(r, v)} : Finset _), x i = false)
      (fun x => by simp), pr_allFalse]
    norm_num
  rw [Finset.prod_congr rfl e1, Finset.prod_const, pr_Dr hr]
  apply le_of_eq
  have hC : (1 / (2 * beta S.card)) ^ (insert r S)ᶜ.card * beta S.card ^ (insert r S)ᶜ.card =
      (1 / 2) ^ (insert r S)ᶜ.card := by
    rw [← mul_pow]; congr 1; field_simp
  rw [mul_assoc, mul_comm (beta S.card ^ _), hC]

open Classical in
/-- **The conditions `G` given `D`.** -/
theorem pr_badA_le (hr : r ∉ S) (m M : ℕ)
    (hm : (m : ℝ) < (insert r S)ᶜ.card * piE S.card)
    (hM : 2 * ((insert r S)ᶜ.card * piE S.card) - m ≤ M) :
    pr (1 / 2) (fun x => Dr S r x ∧ ¬ Gr S r x) ≤ pr (1 / 2) (Dr S r) *
      (((insert r S)ᶜ.card * piE S.card) / ((insert r S)ᶜ.card * piE S.card - m) ^ 2 +
        n * (1 / 2) ^ m + n * (1 / 2) ^ ((insert r S)ᶜ.card - M) +
          (1 / (2 * beta S.card)) ^ (insert r S)ᶜ.card) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set O := (insert r S)ᶜ with hO
  set μ := (O.card : ℝ) * piE S.card with hμ
  have hpi0 : 0 ≤ piE S.card := div_nonneg (by positivity) (beta_pos _).le
  have hs : 0 < μ - m := by linarith
  have hC := s207_cheb O (Dr S r) (fun v x => inE S v x) hpi0
    (fun v hv => pr_Dr_inE_one hr hv) (fun v hv v' hv' h => pr_Dr_inE_two hr hv hv' h) hs
  have hC' : pr (1 / 2) (fun x => Dr S r x ∧
      μ - m ≤ |((Eset S r x).card : ℝ) - O.card * piE S.card|) ≤
      pr (1 / 2) (Dr S r) * (O.card * piE S.card / (μ - m) ^ 2) := by
    refine le_trans (le_of_eq (pr_congr fun x => ?_)) hC
    have e : (Eset S r x).card = (O.filter fun v => inE S v x).card := by
      congr 1; ext v; simp [Eset, hO]
    rw [e]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩ <;> convert h2 using 5 <;> (ext; simp)
  have hEcard : ∀ x, (Eset S r x).card = (O.filter fun v => inE S v x).card := by
    intro x; congr 1; ext v; simp [Eset, hO]
  have hsplit : ∀ x, (Dr S r x ∧ ¬ Gr S r x) →
      ((Dr S r x ∧ μ - m ≤ |((Eset S r x).card : ℝ) - O.card * piE S.card|) ∨
       (Dr S r x ∧ m ≤ (Eset S r x).card ∧ ∃ v ∈ O, ∀ u ∈ Eset S r x, x (v, u) = false)) ∨
      ((Dr S r x ∧ (Eset S r x).card ≤ M ∧
          ∃ u ∈ univ.erase r, ∀ t ∈ O \ Eset S r x, x (u, t) = false) ∨
       (Dr S r x ∧ ∀ t ∈ O, x (r, t) = false)) := by
    rintro x ⟨hD, hG⟩
    by_cases hdev : μ - m ≤ |((Eset S r x).card : ℝ) - O.card * piE S.card|
    · exact Or.inl (Or.inl ⟨hD, hdev⟩)
    push Not at hdev
    rw [← hμ] at hdev
    have habs := abs_lt.1 hdev
    have hlo : m ≤ (Eset S r x).card := by
      have : (m : ℝ) < (Eset S r x).card := by linarith [habs.1]
      exact_mod_cast this.le
    have hhi : (Eset S r x).card ≤ M := by
      have : ((Eset S r x).card : ℝ) < M := by linarith [habs.2]
      exact_mod_cast this.le
    simp only [Gr, not_and_or, not_forall, not_exists, exists_prop] at hG
    rcases hG with hG | hG
    · obtain ⟨v, hv, hno⟩ := hG
      refine Or.inl (Or.inr ⟨hD, hlo, v, hv, fun u hu => ?_⟩)
      rcases hno u with h | h
      · exact absurd hu h
      · simpa using h
    · obtain ⟨u, hno⟩ := hG
      by_cases hur : u = r
      · subst hur
        refine Or.inr (Or.inr ⟨hD, fun t ht => ?_⟩)
        by_cases htE : t ∈ Eset S u x
        · have hc := hD.2.2 t ht
          simp only [S207.cond, not_and] at hc
          by_contra hx
          exact hc (by simpa using hx) (mem_Eset.1 htE).2
        · rcases hno t with h | h
          · exact absurd (mem_sdiff.2 ⟨ht, htE⟩) h
          · simpa using h
      · refine Or.inr (Or.inl ⟨hD, hhi, u, mem_erase.2 ⟨hur, mem_univ _⟩, fun t ht => ?_⟩)
        rcases hno t with h | h
        · exact absurd ht h
        · simpa using h
  refine (pr_mono hp hp1 hsplit).trans ?_
  refine (pr_or_le hp hp1 _ _).trans ?_
  have h12 := (pr_or_le hp hp1 _ _).trans (add_le_add hC' (pr_A3 (S := S) (r := r) m))
  have h34 := (pr_or_le hp hp1 _ _).trans (add_le_add (pr_A4 (S := S) (r := r) M) (pr_A5 hr))
  have : pr (1 / 2) (Dr S r) * (O.card * piE S.card / (μ - m) ^ 2) =
      pr (1 / 2) (Dr S r) * (μ / (μ - m) ^ 2) := by rw [hμ]
  rw [this] at h12
  rw [← hO] at h12 h34
  nlinarith [h12, h34]

end Modal.S222
