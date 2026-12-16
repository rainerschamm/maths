import Maths.Statements.S099
import Maths.Statements.S005
import Maths.Modal.RandomFrame
import Maths.Random.S017Sum

/-!
# S17 (monograph Theorem 4.17, `thm:sparse`): the sparse-frame theorem, with S18, S19, S50, S20

Source: `thesis/statements/017-sparse-frames.md`, `018-no-small-clusters.md`,
`019-not-all-large.md`, `050-sparse-subset.md`, `020-eighteen-axioms.md` and the monograph,
chapter 4, section "The sparse-frame theorem" (labels `lem:no-small-clusters`,
`lem:not-all-large`, `thm:sparse`, `thm:sparse-subset`, `cor:eighteen-axioms`).

`ℱ` is a finite frame (`RF` on a `Fintype S`) with a central point `x`; the non-central points
are `NC = {y ≠ x}`, `m = |NC|`. `q = 1 - p`, `L = log n / log(1/q)`, `λ = (2m+1)/(2m+2)` and
`k₀ = ⌈λ L⌉` (`s017k0 p m n`). An `ℱ`-partition of `𝒢_n` is a surjective p-morphism
(`MapsOnto (rel E) RF`). A *host* for `y_j` (`s017IsHost RF x c j`) is a non-central
`c ≠ y_j` with `c ↛ y_j` and all other arrows between `c` and the non-central points present.

## Statements (all for `0 < p < 1`)

* **S18** (`S018`, `s018_cluster`): the event `E_A` (`s017EA`) has, for large `n`,
  `Pr(E_A) ≤ n^{k₀+m} exp(-½ p^{2m} n^{1/(2m+2)})`; and outside `E_A`, in every `ℱ`-partition
  the cluster of a non-central point without a host has at least `k₀` points.
* **S19** (`S019`): if at least `m' + 1` pairs are forbidden among `m' ≤ m` index points, then
  `Pr(E_B) ≤ n^{-k₀/2}` for every `n ≥ 1` (`E_B` is `s099EB` of S99; the book's Lemma 19 is
  the case `m' = m`).
* **S50** (`S050_bound`, `S050`): for a set `Y'` of non-central points with (S1') more than
  `|Y'|` absent arrows among `Y'` and (S2') no point of `Y'` with a host in `ℱ`, for large `n`
  `Pr(𝒢_n ↠ ℱ) ≤ n^{k₀+m} exp(-½ p^{2m} n^{1/(2m+2)}) + n^{-k₀/2}`, and `ℱ` is absent.
* **S17** (`S017_bound`, `S017`, `S017_chi`): the case `Y' = NC`: (S1) at least `m + 1` absent
  arrows among the non-central points, (S2) no host. The same bound; `ℱ` absent;
  `χ_ℱ ∈ ML^as \ ML^r`.
* **S20** (`S020_hyp`, `S020`): the eighteen frames with three non-central points and codes
  `20, 21, 28, 29, 73, 82, 83, 89, 98, 99, 105, 113, 115, 121, 211, 214, 285, 309`
  (chapter 2 coding, `s017codeFrame`: bit `(i-1)m + (j-1)` of the code is `y_i → y_j`) satisfy
  (S1) and (S2) (checked by `decide`), so they are absent and `χ_ℱ ∈ ML^as \ ML^r`.

## Approach

The book's proof, step by step. The event `E_A` is formulated with maps `a : Fin k → Fin n`
(`1 ≤ k < k₀`) and `r : Fin (m-1) → Fin n` in place of the sets `P` and `U`, with no `a i`
equal to an `r l` (the book's `P ∩ U = ∅`; without it the event would be trivial); it contains
the book's event (enumerate `P` and `U`), so the bound covers it. For one `(a, r)` and an outside
point `w` the conditions (a)–(d) concern the disjoint sets of arrows `{w} × A`, `A × {w}`,
`{(w,w)} ∪ {w} × R ∪ R × {w}`, so their probability is `q^{|A|}(1 - q^{|A|}) p^{|T|} ≥
q^{k₀-1} p^{2m}`; for different `w` the arrow sets are disjoint (`s017_prob_EA_term`). The union
bound gives `k₀ n^{k₀-1} n^{m-1}(1 - q^{k₀-1}p^{2m})^{n-(k₀-1)-(m-1)}` (`s017_prob_EA`), and the
analysis (`Maths/Random/S017Sum.lean`) turns this into the book's bound. Lemma 19 is S99's
`s099_prob_EB` with the book's arithmetic (`s017_EB_rate`). The limits (absence) reuse
`s099_tendsto_A`, `s099_tendsto_B`.

## Referee notes

* In Lemma 18's consequence, condition (c) (a loop at `w`) is never used: the loop `y_c → y_c`
  already follows from (d) with the representative `u_c ∈ P_c` (`c ∉ {j}`, and `u_c` is one of
  the `m - 1` representatives). `s018_cluster` proves the consequence as stated, with `E_A`
  including (c); dropping (c) would improve `p^{2m}` to `p^{2m-1}`. Harmless.
* With `m = 1` there is no `c ≠ j` and the consequence is immediate; the book's argument covers
  it.
* "For large `n`" in Lemma 18 is needed twice: `n - k₀ - m ≥ n/2` and `k₀ ≤ n`.
* Theorem 50 needs no separate non-emptiness hypothesis: (S1') forces `Y' ≠ ∅`.

**Not verified:** the remainder of S20 (that the eighteen frames are *axiom frames*: no kernel,
no image `K_5` or `K_9`, and the classification of the frames with two non-central points), and
the table of counts (71 of 104, 2705 of 3044, 370 with S50). The remarks after S17 (frames 27,
31, 283; the numerical thresholds) are not formalised.
-/

namespace Modal

open Modal.Random Finset Filter Topology Real

/-! ## Definitions -/

/-- A **host** for the non-central point `j`: a non-central `c ≠ j` with `c ↛ j` and every other
arrow between `c` and the non-central points present (`c → i` for `i ≠ j`, loop included;
`i → c` for all non-central `i`, `j` included). -/
def s017IsHost {S : Type*} (RF : S → S → Prop) (x c j : S) : Prop :=
  c ≠ x ∧ j ≠ x ∧ c ≠ j ∧ ¬ RF c j ∧ (∀ i, i ≠ x → i ≠ j → RF c i) ∧ ∀ i, i ≠ x → RF i c

/-- `λ = (2m+1)/(2m+2)`. -/
noncomputable def s017lam (m : ℕ) : ℝ := (2 * m + 1) / (2 * m + 2)

/-- `k₀ = ⌈λ L⌉` with `L = log n / log(1/q)`. -/
noncomputable def s017k0 (p : ℝ) (m n : ℕ) : ℕ :=
  ⌈s017lam m * Real.log (n : ℝ) / (-Real.log (1 - p))⌉₊

/-- The event `E_A` of Lemma 18 (with maps for the sets `P`, `U`): there are `1 ≤ k < k₀`,
points `a : Fin k → Fin n` and `r : ι → Fin n` (no `a` equal to an `r`, as `P ∩ U = ∅`) such
that no other point `w` has (a) no arrow into the `a`'s, (b) an arrow from some `a`, (c) a loop,
(d) arrows to and from every `r`. -/
def s017EA (ι : Type*) (k0 : ℕ) {n : ℕ} (E : Config n) : Prop :=
  ∃ k, 1 ≤ k ∧ k < k0 ∧ ∃ a : Fin k → Fin n, ∃ r : ι → Fin n, (∀ i l, a i ≠ r l) ∧
    ∀ w, w ∉ Set.range a →
    w ∉ Set.range r → ¬ ((∀ i, E w (a i) = false) ∧ (∃ i, E (a i) w = true) ∧ E w w = true ∧
      ∀ l, E w (r l) = true ∧ E (r l) w = true)

lemma s017_lam_pos (m : ℕ) : 0 < s017lam m := by unfold s017lam; positivity

lemma s017_lam_lt_one (m : ℕ) : s017lam m < 1 := by
  unfold s017lam; rw [div_lt_one (by positivity)]; linarith

lemma s017_one_sub_lam (m : ℕ) : 1 - s017lam m = 1 / (2 * m + 2) := by
  unfold s017lam; field_simp; ring

/-- `(m'+1) λ ≥ m' + 1/2` when `m' ≤ m` (the book's `(m'+1)(2m+1) ≥ (2m'+1)(m+1)`). -/
lemma s017_lam_ge {m m' : ℕ} (h : m' ≤ m) : (m' : ℝ) + 1 / 2 ≤ (m' + 1) * s017lam m := by
  unfold s017lam
  have hm : (m' : ℝ) ≤ m := by exact_mod_cast h
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  nlinarith

lemma s017_k0_lo (p : ℝ) (m n : ℕ) :
    s017lam m * Real.log (n : ℝ) / (-Real.log (1 - p)) ≤ s017k0 p m n := Nat.le_ceil _

lemma s017_k0_hi {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m n : ℕ) :
    ((s017k0 p m n - 1 : ℕ) : ℝ) ≤ s017lam m * Real.log (n : ℝ) / (-Real.log (1 - p)) := by
  have hc : 0 < -Real.log (1 - p) := by
    have : Real.log (1 - p) < 0 := Real.log_neg (by linarith) (by linarith)
    linarith
  have hx : 0 ≤ s017lam m * Real.log (n : ℝ) / (-Real.log (1 - p)) :=
    div_nonneg (mul_nonneg (s017_lam_pos m).le (Real.log_natCast_nonneg n)) hc.le
  have h1 := Nat.ceil_le_floor_add_one (s017lam m * Real.log (n : ℝ) / (-Real.log (1 - p)))
  have h2 : s017k0 p m n - 1 ≤ ⌊s017lam m * Real.log (n : ℝ) / (-Real.log (1 - p))⌋₊ := by
    unfold s017k0; omega
  exact (Nat.cast_le.2 h2).trans (Nat.floor_le hx)

lemma s017_k0_hi' {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m n : ℕ) :
    (s017k0 p m n : ℝ) ≤ s017lam m * Real.log (n : ℝ) / (-Real.log (1 - p)) + 1 := by
  have := s017_k0_hi hp0 hp1 m n
  have h : s017k0 p m n ≤ (s017k0 p m n - 1) + 1 := by omega
  have h' : (s017k0 p m n : ℝ) ≤ ((s017k0 p m n - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast h
  linarith

/-! ## Lemma 18: the probability of `E_A` -/

section EA

variable {p : ℝ}

/-- An event that some coordinate of `K` is present depends only on `K`. -/
lemma s017_dep_some {ι' : Type*} (K : Finset ι') :
    Modal.Random.DependsOn (fun x : ι' → Bool => ∃ c ∈ K, x c = true) ↑K := fun x y h => by
  show (∃ c ∈ K, x c = true) ↔ ∃ c ∈ K, y c = true
  constructor
  · rintro ⟨c, hc, h'⟩; exact ⟨c, hc, by rw [← h c (Finset.mem_coe.2 hc)]; exact h'⟩
  · rintro ⟨c, hc, h'⟩; exact ⟨c, hc, by rw [h c (Finset.mem_coe.2 hc)]; exact h'⟩

lemma s017_pr_nonneg (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (A : (ι' → Bool) → Prop) : 0 ≤ pr p A := by
  classical
  unfold pr
  refine Finset.sum_nonneg fun x _ => ?_
  split_ifs
  · exact Finset.prod_nonneg fun i _ => af_nonneg hp0 hp1 _
  · exact le_rfl

/-- The conditions (a)–(d) for an outside point `w`, as an event on the arrows. -/
def s017Good {n : ℕ} (A R : Finset (Fin n)) (w : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ c ∈ ({w} : Finset (Fin n)) ×ˢ A, x c = false) ∧ (∃ c ∈ A ×ˢ ({w} : Finset (Fin n)),
    x c = true) ∧ ∀ c ∈ insert (w, w) (({w} : Finset (Fin n)) ×ˢ R ∪ R ×ˢ {w}), x c = true

/-- The arrows that the conditions for `w` look at. -/
def s017Box {n : ℕ} (A R : Finset (Fin n)) (w : Fin n) : Finset (Fin n × Fin n) :=
  ({w} : Finset (Fin n)) ×ˢ (insert w (A ∪ R)) ∪ (insert w (A ∪ R)) ×ˢ {w}

lemma s017_good_dep {n : ℕ} (A R : Finset (Fin n)) (w : Fin n) :
    Modal.Random.DependsOn (s017Good A R w) ↑(s017Box A R w) := by
  have h1 := (s099_dep_all (({w} : Finset (Fin n)) ×ˢ A) false).and
    ((s017_dep_some (A ×ˢ ({w} : Finset (Fin n)))).and
      (s099_dep_all (insert (w, w) (({w} : Finset (Fin n)) ×ˢ R ∪ R ×ˢ {w})) true))
  refine h1.mono ?_
  intro c hc
  simp only [Set.mem_union, Finset.mem_coe, Finset.mem_product, Finset.mem_singleton,
    Finset.mem_insert, Finset.mem_union, s017Box] at hc ⊢
  rcases c with ⟨u, v⟩
  simp only [Prod.mk.injEq] at hc ⊢
  tauto

lemma s017_pr_good (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n K : ℕ} (A R : Finset (Fin n)) (w : Fin n)
    (hwA : w ∉ A) (hAR : ∀ v ∈ A, v ∉ R) (hA1 : 1 ≤ A.card) (hAK : A.card ≤ K) {r : ℕ}
    (hR : R.card ≤ r) :
    (1 - p) ^ K * p ^ (2 * r + 2) ≤ pr p (s017Good A R w) := by
  classical
  set F1 := ({w} : Finset (Fin n)) ×ˢ A
  set F2 := A ×ˢ ({w} : Finset (Fin n))
  set F3 := insert (w, w) (({w} : Finset (Fin n)) ×ˢ R ∪ R ×ˢ {w})
  have hq0 : 0 ≤ 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  have hd12 : Disjoint (↑F1 : Set (Fin n × Fin n)) (↑F2 ∪ ↑F3) := by
    rw [Set.disjoint_union_right]
    constructor <;>
    · rw [Finset.disjoint_coe, Finset.disjoint_left]
      rintro ⟨u, v⟩ h1 h2
      simp only [F1, F2, F3, Finset.mem_product, Finset.mem_singleton, Finset.mem_insert,
        Finset.mem_union, Prod.mk.injEq] at h1 h2
      obtain ⟨hu, hv⟩ := h1
      first
        | exact hwA (hu ▸ h2.1)
        | rcases h2 with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
          · exact hwA (h ▸ hv)
          · exact hAR v hv h
          · exact hwA (h ▸ hv)
  have hd23 : Disjoint (↑F2 : Set (Fin n × Fin n)) ↑F3 := by
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨u, v⟩ h1 h2
    simp only [F2, F3, Finset.mem_product, Finset.mem_singleton, Finset.mem_insert,
      Finset.mem_union, Prod.mk.injEq] at h1 h2
    obtain ⟨hu, -⟩ := h1
    rcases h2 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact hwA (h ▸ hu)
    · exact hwA (h ▸ hu)
    · exact hAR u hu h
  have hpr : pr p (s017Good A R w) =
      (1 - p) ^ F1.card * ((1 - (1 - p) ^ F2.card) * p ^ F3.card) := by
    unfold s017Good
    rw [pr_and (s099_dep_all F1 false) ((s017_dep_some F2).and (s099_dep_all F3 true)) hd12,
      pr_and (s017_dep_some F2) (s099_dep_all F3 true) hd23, pr_allFalse, pr_someTrue,
      pr_allTrue]
  have hc1 : F1.card = A.card := by simp [F1]
  have hc2 : F2.card = A.card := by simp [F2]
  have hc3 : F3.card ≤ 2 * r + 1 := by
    calc F3.card ≤ (({w} : Finset (Fin n)) ×ˢ R ∪ R ×ˢ {w}).card + 1 := Finset.card_insert_le _ _
      _ ≤ (({w} : Finset (Fin n)) ×ˢ R).card + (R ×ˢ ({w} : Finset (Fin n))).card + 1 := by
          gcongr; exact Finset.card_union_le _ _
      _ ≤ 2 * r + 1 := by simp; omega
  rw [hpr, hc1, hc2]
  have h1 : (1 - p) ^ K ≤ (1 - p) ^ A.card := pow_le_pow_of_le_one hq0 hq1 hAK
  have h2 : p ≤ 1 - (1 - p) ^ A.card := by
    have : (1 - p) ^ A.card ≤ 1 - p := by
      calc (1 - p) ^ A.card ≤ (1 - p) ^ 1 := pow_le_pow_of_le_one hq0 hq1 hA1
        _ = 1 - p := pow_one _
    linarith
  have h3 : p ^ (2 * r + 1) ≤ p ^ F3.card := pow_le_pow_of_le_one hp0 hp1 hc3
  calc (1 - p) ^ K * p ^ (2 * r + 2) = (1 - p) ^ K * (p * p ^ (2 * r + 1)) := by ring
    _ ≤ (1 - p) ^ A.card * ((1 - (1 - p) ^ A.card) * p ^ F3.card) :=
        mul_le_mul h1 (mul_le_mul h2 h3 (by positivity) (by linarith)) (by positivity)
          (by positivity)

/-- The bound for one choice of `a` and `r`: `(1 - q^K p^{2|ι|+2})^{n - K - |ι|}` for
`1 ≤ k ≤ K`. -/
lemma s017_prob_EA_term (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ι : Type*} [Fintype ι] {k K n : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ K) (a : Fin k → Fin n) (r : ι → Fin n) (hdisj : ∀ i l, a i ≠ r l) :
    prob p (fun E : Config n => ∀ w, w ∉ Set.range a → w ∉ Set.range r →
      ¬ ((∀ i, E w (a i) = false) ∧ (∃ i, E (a i) w = true) ∧ E w w = true ∧
        ∀ l, E w (r l) = true ∧ E (r l) w = true)) ≤
      (1 - (1 - p) ^ K * p ^ (2 * Fintype.card ι + 2)) ^ (n - K - Fintype.card ι) := by
  classical
  set A : Finset (Fin n) := univ.image a
  set R : Finset (Fin n) := univ.image r
  set W' : Finset (Fin n) := univ.filter fun w => w ∉ A ∧ w ∉ R
  have hW : ∀ w, w ∈ W' ↔ (w ∉ Set.range a ∧ w ∉ Set.range r) := by
    intro w; simp [W', A, R, Set.mem_range]
  have hG : ∀ w x, s017Good A R w x ↔ ((∀ i, x (w, a i) = false) ∧ (∃ i, x (a i, w) = true) ∧
      x (w, w) = true ∧ ∀ l, x (w, r l) = true ∧ x (r l, w) = true) := by
    intro w x
    simp only [s017Good, A, R, Finset.mem_product, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union, Prod.forall, Prod.exists,
      Prod.mk.injEq]
    constructor
    · rintro ⟨h1, ⟨u, v, ⟨⟨i, rfl⟩, rfl⟩, h2⟩, h3⟩
      exact ⟨fun i => h1 _ _ ⟨rfl, i, rfl⟩, ⟨i, h2⟩, h3 _ _ (Or.inl ⟨rfl, rfl⟩),
        fun l => ⟨h3 _ _ (Or.inr (Or.inl ⟨rfl, l, rfl⟩)),
          h3 _ _ (Or.inr (Or.inr ⟨⟨l, rfl⟩, rfl⟩))⟩⟩
    · rintro ⟨h1, ⟨i, h2⟩, h3, h4⟩
      refine ⟨?_, ⟨a i, w, ⟨⟨i, rfl⟩, rfl⟩, h2⟩, ?_⟩
      · rintro u v ⟨rfl, i, rfl⟩; exact h1 i
      · rintro u v (⟨rfl, rfl⟩ | ⟨rfl, l, rfl⟩ | ⟨⟨l, rfl⟩, rfl⟩)
        exacts [h3, (h4 l).1, (h4 l).2]
  have hconv : ∀ x : Fin n × Fin n → Bool,
      (∀ w, w ∉ Set.range a → w ∉ Set.range r →
        ¬ ((∀ i, x (w, a i) = false) ∧ (∃ i, x (a i, w) = true) ∧ x (w, w) = true ∧
          ∀ l, x (w, r l) = true ∧ x (r l, w) = true)) ↔
      ∀ w ∈ W', ¬ s017Good A R w x := by
    intro x
    refine forall_congr' fun w => ?_
    rw [hW, hG]
    exact ⟨fun h hw => h hw.1 hw.2, fun h h1 h2 => h ⟨h1, h2⟩⟩
  have hAR : ∀ v ∈ A, v ∉ R := by
    simp only [A, R, Finset.mem_image, Finset.mem_univ, true_and]
    rintro v ⟨i, rfl⟩ ⟨l, hl⟩
    exact hdisj i l hl.symm
  set c := (1 - p) ^ K * p ^ (2 * Fintype.card ι + 2)
  have hq0 : 0 ≤ 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  have hc0 : 0 ≤ c := by positivity
  have hA1 : 1 ≤ A.card := by
    have : (⟨0, by omega⟩ : Fin k) ∈ (univ : Finset (Fin k)) := Finset.mem_univ _
    exact Finset.card_pos.2 ⟨a ⟨0, by omega⟩, Finset.mem_image_of_mem a this⟩
  have hAK : A.card ≤ K := (Finset.card_image_le.trans (by simp)).trans hk
  have hR : R.card ≤ Fintype.card ι := Finset.card_image_le.trans (by simp)
  have hcard : n - K - Fintype.card ι ≤ W'.card := by
    have h1 : W' = univ \ (A ∪ R) := by
      ext w; simp [W', not_or]
    have h2 : (univ \ (A ∪ R)).card = n - (A ∪ R).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have h3 : (A ∪ R).card ≤ A.card + R.card := Finset.card_union_le _ _
    rw [h1, h2]; omega
  have hgood : ∀ w ∈ W', c ≤ pr p (s017Good A R w) := by
    intro w hw
    simp only [W', Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact s017_pr_good hp0 hp1 A R w hw.1 hAR hA1 hAK hR
  rw [prob_eq_pr, pr_congr hconv,
    pr_forall_finset W' (fun w x => ¬ s017Good A R w x) _ (fun w _ => (s017_good_dep A R w).not)]
  · calc ∏ w ∈ W', pr p (fun x => ¬ s017Good A R w x)
        ≤ ∏ _w ∈ W', (1 - c) := Finset.prod_le_prod₀
            (fun w _ => s017_pr_nonneg hp0 hp1 _)
            (fun w hw => by
              have h := pr_add_not (p := p) (s017Good A R w)
              have := hgood w hw; linarith)
      _ = (1 - c) ^ W'.card := Finset.prod_const _
      _ ≤ (1 - c) ^ (n - K - Fintype.card ι) := by
          have hc1 : c ≤ 1 := by
            have h1 : (1 - p) ^ K ≤ 1 := pow_le_one₀ hq0 hq1
            have h2 : p ^ (2 * Fintype.card ι + 2) ≤ 1 := pow_le_one₀ hp0 hp1
            nlinarith [pow_nonneg hq0 K]
          exact pow_le_pow_of_le_one (by linarith) (by linarith) hcard
  · intro w hw w' hw' hne
    simp only [W', Finset.mem_filter, Finset.mem_univ, true_and] at hw hw'
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨u, v⟩ h1 h2
    simp only [s017Box, Finset.mem_union, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_insert] at h1 h2
    rcases h1 with ⟨rfl, h1⟩ | ⟨h1, rfl⟩ <;> rcases h2 with ⟨h, h2⟩ | ⟨h2, h⟩
    · exact hne h
    · rcases h2 with h2 | h2 | h2
      · exact hne h2
      · exact hw.1 h2
      · exact hw.2 h2
    · rcases h2 with h2 | h2 | h2
      · exact hne h2
      · exact hw.1 h2
      · exact hw.2 h2
    · exact hne h

/-- The union bound: `Pr(E_A) ≤ k₀ n^{k₀-1} n^{|ι|} (1 - q^{k₀-1} p^{2|ι|+2})^{n-(k₀-1)-|ι|}`. -/
lemma s017_prob_EA (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ι : Type*) [Fintype ι] (k0 : ℕ) {n : ℕ}
    (hn : 1 ≤ n) :
    prob p (fun E : Config n => s017EA ι k0 E) ≤
      k0 * ((n : ℝ) ^ (k0 - 1) * (n : ℝ) ^ Fintype.card ι) *
        (1 - (1 - p) ^ (k0 - 1) * p ^ (2 * Fintype.card ι + 2)) ^
          (n - (k0 - 1) - Fintype.card ι) := by
  classical
  set B := (1 - (1 - p) ^ (k0 - 1) * p ^ (2 * Fintype.card ι + 2)) ^
    (n - (k0 - 1) - Fintype.card ι)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc prob p (fun E : Config n => s017EA ι k0 E)
      ≤ prob p (fun E : Config n => ∃ k ∈ range k0, (fun k E => 1 ≤ k ∧ ∃ a ∈ (univ : Finset
          (Fin k → Fin n)), ∃ r ∈ (univ.filter fun r : ι → Fin n => ∀ i l, a i ≠ r l),
            ∀ w, w ∉ Set.range a → w ∉ Set.range r →
              ¬ ((∀ i, E w (a i) = false) ∧ (∃ i, E (a i) w = true) ∧ E w w = true ∧
                ∀ l, E w (r l) = true ∧ E (r l) w = true)) k E) :=
        prob_mono hp0 hp1 fun E ⟨k, hk1, hk, a, r, hd, h⟩ =>
          ⟨k, Finset.mem_range.2 hk, hk1, a, Finset.mem_univ _, r,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩, h⟩
    _ ≤ ∑ k ∈ range k0, prob p (fun E : Config n => 1 ≤ k ∧ ∃ a ∈ (univ : Finset
          (Fin k → Fin n)), ∃ r ∈ (univ.filter fun r : ι → Fin n => ∀ i l, a i ≠ r l),
            ∀ w, w ∉ Set.range a → w ∉ Set.range r →
              ¬ ((∀ i, E w (a i) = false) ∧ (∃ i, E (a i) w = true) ∧ E w w = true ∧
                ∀ l, E w (r l) = true ∧ E (r l) w = true)) :=
        prob_exists_le hp0 hp1 _ _
    _ ≤ ∑ _k ∈ range k0, (n : ℝ) ^ (k0 - 1) * (n : ℝ) ^ Fintype.card ι * B := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : k ≤ k0 - 1 := by have := Finset.mem_range.1 hk; omega
        by_cases hk1 : 1 ≤ k
        · calc _ ≤ prob p (fun E : Config n => ∃ a ∈ (univ : Finset (Fin k → Fin n)),
                  ∃ r ∈ (univ.filter fun r : ι → Fin n => ∀ i l, a i ≠ r l),
                    ∀ w, w ∉ Set.range a → w ∉ Set.range r →
                      ¬ ((∀ i, E w (a i) = false) ∧ (∃ i, E (a i) w = true) ∧
                        E w w = true ∧ ∀ l, E w (r l) = true ∧ E (r l) w = true)) :=
                prob_mono hp0 hp1 fun E h => h.2
            _ ≤ ∑ a ∈ (univ : Finset (Fin k → Fin n)), prob p (fun E : Config n =>
                  ∃ r ∈ (univ.filter fun r : ι → Fin n => ∀ i l, a i ≠ r l),
                    ∀ w, w ∉ Set.range a → w ∉ Set.range r →
                      ¬ ((∀ i, E w (a i) = false) ∧ (∃ i, E (a i) w = true) ∧
                        E w w = true ∧ ∀ l, E w (r l) = true ∧ E (r l) w = true)) :=
                prob_exists_le hp0 hp1 _ _
            _ ≤ ∑ _a ∈ (univ : Finset (Fin k → Fin n)), ∑ _r ∈ (univ : Finset (ι → Fin n)), B :=
                Finset.sum_le_sum fun a _ => (prob_exists_le hp0 hp1 _ _).trans
                  ((Finset.sum_le_sum fun r hr => s017_prob_EA_term hp0 hp1 hk1 hk' a r
                    (Finset.mem_filter.1 hr).2).trans
                    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                      fun _ _ _ => by
                        have hq0 : 0 ≤ 1 - p := by linarith
                        have : (1 - p) ^ (k0 - 1) * p ^ (2 * Fintype.card ι + 2) ≤ 1 :=
                          s099_mul_le_one (pow_le_one₀ hq0 (by linarith)) (pow_nonneg hp0 _)
                            (pow_le_one₀ hp0 hp1)
                        exact pow_nonneg (by linarith) _))
            _ = (n : ℝ) ^ k * (n : ℝ) ^ Fintype.card ι * B := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                  nsmul_eq_mul]
                push_cast; ring
            _ ≤ (n : ℝ) ^ (k0 - 1) * (n : ℝ) ^ Fintype.card ι * B := by
                have hq0 : 0 ≤ 1 - p := by linarith
                have : (1 - p) ^ (k0 - 1) * p ^ (2 * Fintype.card ι + 2) ≤ 1 :=
                  s099_mul_le_one (pow_le_one₀ hq0 (by linarith)) (pow_nonneg hp0 _)
                    (pow_le_one₀ hp0 hp1)
                have hB : 0 ≤ B := pow_nonneg (by linarith) _
                gcongr
        · calc _ ≤ prob p (fun _ : Config n => False) :=
                prob_mono hp0 hp1 fun E h => hk1 h.1
            _ = 0 := by
                have := prob_add_not (p := p) (fun _ : Config n => False)
                simp only [not_false_eq_true] at this
                rw [prob_true] at this; linarith
            _ ≤ _ := by
                have hq0 : 0 ≤ 1 - p := by linarith
                have : (1 - p) ^ (k0 - 1) * p ^ (2 * Fintype.card ι + 2) ≤ 1 :=
                  s099_mul_le_one (pow_le_one₀ hq0 (by linarith)) (pow_nonneg hp0 _)
                    (pow_le_one₀ hp0 hp1)
                have hB : 0 ≤ B := pow_nonneg (by linarith) _
                positivity
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end EA

/-! ## Lemma 18 (S18) and Lemma 19 (S19) -/

/-- **S18**, the probability: for `m ≥ 1` and large `n`,
`Pr(E_A) ≤ n^{k₀+m} exp(-½ p^{2m} n^{1/(2m+2)})`, where `E_A` uses `m - 1` points `U`. -/
theorem S018 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ n : ℕ in atTop, prob p (fun E : Config n => s017EA (Fin (m - 1)) (s017k0 p m n) E) ≤
      (n : ℝ) ^ (s017k0 p m n + m) *
        Real.exp (-(1 / 2 * p ^ (2 * m) * (n : ℝ) ^ ((1 : ℝ) / (2 * m + 2)))) := by
  filter_upwards [s017_EA_rate hp0 hp1 m hm (s017_lam_pos m).le (s017k0 p m)
    (s017_k0_hi hp0 hp1 m), eventually_ge_atTop 1] with n h hn
  have h1 := s017_prob_EA hp0.le hp1.le (Fin (m - 1)) (s017k0 p m n) hn
  rw [Fintype.card_fin, show 2 * (m - 1) + 2 = 2 * m by omega] at h1
  rw [s017_one_sub_lam] at h
  exact h1.trans h

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **S18**, the consequence: outside `E_A`, in every `ℱ`-partition the cluster of a non-central
point `j` without a host has at least `k₀` points. (Condition (c) of `E_A` is not used.) -/
theorem s018_cluster {RF : S → S → Prop} {x : S} (hx : IsCentral RF x) {n : ℕ} {E : Config n}
    {f : Fin n → S} (hs : Function.Surjective f) (hf : IsPMorphism (rel E) RF f) (k0 : ℕ)
    (hEA : ¬ s017EA (Fin ((univ.filter fun y => y ≠ x).card - 1)) k0 E) {j : S} (hjx : j ≠ x)
    (hj : ∀ c, ¬ s017IsHost RF x c j) : k0 ≤ (univ.filter fun u => f u = j).card := by
  classical
  by_contra hsmall
  push Not at hsmall
  set P := univ.filter fun u => f u = j
  have hP1 : 1 ≤ P.card := Finset.card_pos.2
    ⟨(hs j).choose, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hs j).choose_spec⟩⟩
  let a : Fin P.card → Fin n := fun i => (P.equivFin.symm i).val
  have hfa : ∀ i, f (a i) = j := fun i => (Finset.mem_filter.1 (P.equivFin.symm i).property).2
  have hPa : ∀ v, f v = j → v ∈ Set.range a := by
    intro v hv
    have hvP : v ∈ P := Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩
    exact ⟨P.equivFin ⟨v, hvP⟩, by simp [a]⟩
  have hT : Fintype.card {y : S // y ≠ x ∧ y ≠ j} = (univ.filter fun y => y ≠ x).card - 1 := by
    rw [Fintype.card_subtype]
    have : (univ.filter fun y : S => y ≠ x ∧ y ≠ j) = (univ.filter fun y => y ≠ x).erase j := by
      ext y; simp [and_comm]
    rw [this, Finset.card_erase_of_mem (by simp [hjx])]
  let e : Fin ((univ.filter fun y => y ≠ x).card - 1) ≃ {y : S // y ≠ x ∧ y ≠ j} :=
    (Fintype.equivFinOfCardEq hT).symm
  let r : Fin ((univ.filter fun y => y ≠ x).card - 1) → Fin n := fun l =>
    Classical.choose (hs (e l).val)
  have hr : ∀ l, f (r l) = (e l).val := fun l => Classical.choose_spec (hs (e l).val)
  have hdisj : ∀ i l, a i ≠ r l := fun i l h => (e l).property.2 (by rw [← hr l, ← h, hfa])
  refine hEA ⟨P.card, hP1, hsmall, a, r, hdisj, fun w hwa _ ⟨h1, ⟨i0, h2⟩, _, h4⟩ => ?_⟩
  have hnot : ¬ RF (f w) j := by
    intro h
    obtain ⟨v, hv, hfv⟩ := hf.back w j h
    obtain ⟨i, rfl⟩ := hPa v hfv
    have : E w (a i) = true := hv
    rw [h1 i] at this
    exact Bool.false_ne_true this
  refine hj (f w) ⟨fun h => hnot (h ▸ (hx.2 j).1), hjx, fun h => hwa (hPa w h), hnot,
    fun i hix hij => ?_, fun i hix => ?_⟩
  · have := hf.forth w (r (e.symm ⟨i, hix, hij⟩)) (h4 _).1
    rwa [hr, Equiv.apply_symm_apply] at this
  · by_cases hij : i = j
    · subst hij
      have := hf.forth (a i0) w h2
      rwa [hfa] at this
    · have := hf.forth (r (e.symm ⟨i, hix, hij⟩)) w (h4 _).2
      rwa [hr, Equiv.apply_symm_apply] at this

/-- **S19** (and its form in S50): if `m' ≤ m` index points carry at least `m' + 1` forbidden
pairs, then `Pr(E_B) ≤ n^{-k₀/2}` for every `n ≥ 1`. The book's Lemma 19 is `m' = m`. -/
theorem S019 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ab : Finset (ι × ι)) (m : ℕ) (hι : Fintype.card ι ≤ m) (hAb : Fintype.card ι + 1 ≤ Ab.card)
    (n : ℕ) (hn : 1 ≤ n) :
    prob p (fun E : Config n => s099EB Ab (s017k0 p m n) E) ≤
      (n : ℝ) ^ (-(s017k0 p m n : ℝ) / 2) := by
  refine (s099_prob_EB hp0.le hp1.le Ab _ n).trans ?_
  refine le_trans ?_ (s017_EB_rate hp0 hp1 (Fintype.card ι) (s017_lam_ge hι) _ n hn
    (s017_k0_lo p m n))
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Nat.cast_nonneg _) _)
  exact pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.mul_le_mul_right _ hAb)

/-! ## Theorem 50 (S50) and Theorem 17 (S17) -/

omit [Fintype S] in
/-- Lemma 19's configuration for a subset `Y'`: if every cluster of a point of `Y'` has at least
`k₀` points, then `E_B` holds for the absent arrows among `Y'`. -/
lemma s017_EB_of {RF : S → S → Prop} [DecidableRel RF] {n : ℕ} {E : Config n} {f : Fin n → S}
    (hf : IsPMorphism (rel E) RF f) (k0 : ℕ) (Y' : Finset S)
    (hbig : ∀ y ∈ Y', k0 ≤ (univ.filter fun u => f u = y).card) :
    s099EB ((univ : Finset (Y' × Y')).filter fun ab => ¬ RF ab.1.val ab.2.val) k0 E := by
  classical
  let P : Y' → Finset (Fin n) := fun y => univ.filter fun u => f u = y.val
  let s : Y' → Fin k0 → Fin n := fun y i =>
    ((P y).equivFin.symm (Fin.castLE (hbig y.val y.property) i)).val
  have hs : ∀ y i, f (s y i) = y.val := fun y i =>
    (Finset.mem_filter.1 ((P y).equivFin.symm (Fin.castLE (hbig y.val y.property) i)).property).2
  refine ⟨s, ?_, ?_⟩
  · rintro ⟨y, i⟩ ⟨y', i'⟩ h
    simp only at h
    have hyy : y = y' := Subtype.ext (by rw [← hs y i, ← hs y' i', h])
    subst hyy
    have h2 := (P y).equivFin.symm.injective (Subtype.ext h)
    have h3 : i = i' := Fin.castLE_injective _ h2
    rw [h3]
  · intro ab hab i j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
    by_contra h
    have h' : rel E (s ab.1 i) (s ab.2 j) := by simpa [rel] using h
    have := hf.forth _ _ h'
    rw [hs, hs] at this
    exact hab this

/-- Every `ℱ`-partition lies in `E_A ∪ E_B` (the proofs of S17 and S50). -/
lemma s017_prob_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {RF : S → S → Prop} [DecidableRel RF]
    {x : S} (hx : IsCentral RF x) (Y' : Finset S) (hY'x : x ∉ Y')
    (hS2 : ∀ j ∈ Y', ∀ c, ¬ s017IsHost RF x c j) (k0 n : ℕ) :
    prob p (fun E : Config n => MapsOnto (rel E) RF) ≤
      prob p (fun E : Config n => s017EA (Fin ((univ.filter fun y => y ≠ x).card - 1)) k0 E) +
      prob p (fun E : Config n => s099EB ((univ : Finset (Y' × Y')).filter
        fun ab => ¬ RF ab.1.val ab.2.val) k0 E) := by
  refine (prob_mono hp0.le hp1.le fun E ⟨f, hs, hf⟩ => ?_).trans (prob_or_le hp0.le hp1.le _ _)
  by_cases hEA : s017EA (Fin ((univ.filter fun y => y ≠ x).card - 1)) k0 E
  · exact Or.inl hEA
  · exact Or.inr (s017_EB_of hf k0 Y' fun y hy =>
      s018_cluster hx hs hf k0 hEA (fun h => hY'x (h ▸ hy)) (hS2 y hy))

omit [Fintype S] [DecidableEq S] in
/-- The number of absent arrows among `Y'`, counted on the subtype. -/
lemma s017_card_Ab {RF : S → S → Prop} [DecidableRel RF] (Y' : Finset S) :
    ((univ : Finset (Y' × Y')).filter fun ab => ¬ RF ab.1.val ab.2.val).card =
      ((Y' ×ˢ Y').filter fun ab => ¬ RF ab.1 ab.2).card := by
  refine Finset.card_bij (fun ab _ => (ab.1.val, ab.2.val)) ?_ ?_ ?_
  · intro ab hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
    simp [hab, ab.1.property, ab.2.property]
  · intro ab _ ab' _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  · intro ab hab
    simp only [Finset.mem_filter, Finset.mem_product] at hab
    exact ⟨(⟨ab.1, hab.1.1⟩, ⟨ab.2, hab.1.2⟩), by simp [hab.2], rfl⟩

/-- **S50** (monograph Theorem 4.19, `thm:sparse-subset`), the bound: for a set `Y'` of
non-central points with (S1') more than `|Y'|` absent arrows among `Y'` and (S2') no point of `Y'`
with a host, for large `n`
`Pr(𝒢_n ↠ ℱ) ≤ n^{k₀+m} exp(-½ p^{2m} n^{1/(2m+2)}) + n^{-k₀/2}` (`λ`, `k₀` with `m`). -/
theorem S050_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {RF : S → S → Prop} [DecidableRel RF]
    {x : S} (hx : IsCentral RF x) (Y' : Finset S) (hY'x : x ∉ Y')
    (hS1 : Y'.card < ((Y' ×ˢ Y').filter fun ab => ¬ RF ab.1 ab.2).card)
    (hS2 : ∀ j ∈ Y', ∀ c, ¬ s017IsHost RF x c j) :
    ∀ᶠ n : ℕ in atTop, prob p (fun E : Config n => MapsOnto (rel E) RF) ≤
      (n : ℝ) ^ (s017k0 p (univ.filter fun y => y ≠ x).card n +
          (univ.filter fun y => y ≠ x).card) *
        Real.exp (-(1 / 2 * p ^ (2 * (univ.filter fun y => y ≠ x).card) *
          (n : ℝ) ^ ((1 : ℝ) / (2 * (univ.filter fun y => y ≠ x).card + 2)))) +
      (n : ℝ) ^ (-(s017k0 p (univ.filter fun y => y ≠ x).card n : ℝ) / 2) := by
  set m := (univ.filter fun y => y ≠ x).card
  have hsub : Y' ⊆ univ.filter fun y => y ≠ x := fun y hy =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hY'x (h ▸ hy)⟩
  have hm' : Y'.card ≤ m := Finset.card_le_card hsub
  have hY0 : 0 < Y'.card := by
    rcases Nat.eq_zero_or_pos Y'.card with h | h
    · rw [Finset.card_eq_zero.1 h] at hS1; simp at hS1
    · exact h
  have hm : 1 ≤ m := by omega
  filter_upwards [S018 hp0 hp1 m hm, eventually_ge_atTop 1] with n hA hn
  refine (s017_prob_le hp0 hp1 hx Y' hY'x hS2 _ n).trans (add_le_add hA ?_)
  refine S019 hp0 hp1 _ m (by simpa using hm') ?_ n hn
  rw [s017_card_Ab, Fintype.card_coe]
  omega

/-- **S50**: under (S1') and (S2'), `ℱ` is absent. -/
theorem S050 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {RF : S → S → Prop} [DecidableRel RF]
    {x : S} (hx : IsCentral RF x) (Y' : Finset S) (hY'x : x ∉ Y')
    (hS1 : Y'.card < ((Y' ×ˢ Y').filter fun ab => ¬ RF ab.1 ab.2).card)
    (hS2 : ∀ j ∈ Y', ∀ c, ¬ s017IsHost RF x c j) :
    Absent p RF := by
  set m := (univ.filter fun y => y ≠ x).card
  have hsub : Y' ⊆ univ.filter fun y => y ≠ x := fun y hy =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hY'x (h ▸ hy)⟩
  have hm' : Y'.card ≤ m := Finset.card_le_card hsub
  set m' := Y'.card
  have hAb : m' + 1 ≤ ((univ : Finset (Y' × Y')).filter fun ab => ¬ RF ab.1.val ab.2.val).card := by
    rw [s017_card_Ab]; omega
  have hY0 : 0 < m' := by
    rcases Nat.eq_zero_or_pos Y'.card with h | h
    · rw [Finset.card_eq_zero.1 h] at hS1; simp at hS1
    · exact h
  have hm : 1 ≤ m := by omega
  set Ab := (univ : Finset (Y' × Y')).filter fun ab => ¬ RF ab.1.val ab.2.val
  have hA := s099_tendsto_A hp0 hp1 (2 * m) (s017_lam_pos m).le (s017_lam_lt_one m)
    (s017k0 p m) (s017_k0_hi' hp0 hp1 m)
  have hB := s099_tendsto_B hp0 hp1 m' (s017_lam_pos m) (s017_lam_ge hm') (s017k0 p m)
    (s017_k0_lo p m)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hA.add hB) (Eventually.of_forall fun n => prob_nonneg hp0.le hp1.le _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine (s017_prob_le hp0 hp1 hx Y' hY'x hS2 (s017k0 p m n) n).trans (add_le_add ?_ ?_)
  · have h1 := s017_prob_EA hp0.le hp1.le (Fin (m - 1)) (s017k0 p m n) hn
    rw [Fintype.card_fin, show 2 * (m - 1) + 2 = 2 * m by omega] at h1
    exact h1.trans (s017_EA_le_s099 hp0 hp1 m _ n hn)
  · refine (s099_prob_EB hp0.le hp1.le Ab _ n).trans ?_
    rw [Fintype.card_coe, Nat.mul_comm (s017k0 p m n) m']
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Nat.cast_nonneg _) _)
    exact pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.mul_le_mul_right _ hAb)

/-- **S17** (monograph Theorem 4.17, `thm:sparse`), the bound: if (S1) at least `m + 1` of the
arrows among the `m` non-central points are absent and (S2) `ℱ` has no host, then for large `n`
`Pr(𝒢_n ↠ ℱ) ≤ n^{k₀+m} exp(-½ p^{2m} n^{1/(2m+2)}) + n^{-k₀/2}`. -/
theorem S017_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {RF : S → S → Prop} [DecidableRel RF]
    {x : S} (hx : IsCentral RF x)
    (hS1 : (univ.filter fun y => y ≠ x).card + 1 ≤
      (((univ.filter fun y => y ≠ x) ×ˢ (univ.filter fun y => y ≠ x)).filter
        fun ab => ¬ RF ab.1 ab.2).card)
    (hS2 : ∀ c j, ¬ s017IsHost RF x c j) :
    ∀ᶠ n : ℕ in atTop, prob p (fun E : Config n => MapsOnto (rel E) RF) ≤
      (n : ℝ) ^ (s017k0 p (univ.filter fun y => y ≠ x).card n +
          (univ.filter fun y => y ≠ x).card) *
        Real.exp (-(1 / 2 * p ^ (2 * (univ.filter fun y => y ≠ x).card) *
          (n : ℝ) ^ ((1 : ℝ) / (2 * (univ.filter fun y => y ≠ x).card + 2)))) +
      (n : ℝ) ^ (-(s017k0 p (univ.filter fun y => y ≠ x).card n : ℝ) / 2) :=
  S050_bound hp0 hp1 hx (univ.filter fun y => y ≠ x) (by simp) (by omega) fun j _ c => hS2 c j

/-- **S17**: under (S1) and (S2), `ℱ` is absent. -/
theorem S017 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {RF : S → S → Prop} [DecidableRel RF]
    {x : S} (hx : IsCentral RF x)
    (hS1 : (univ.filter fun y => y ≠ x).card + 1 ≤
      (((univ.filter fun y => y ≠ x) ×ˢ (univ.filter fun y => y ≠ x)).filter
        fun ab => ¬ RF ab.1 ab.2).card)
    (hS2 : ∀ c j, ¬ s017IsHost RF x c j) :
    Absent p RF :=
  S050 hp0 hp1 hx (univ.filter fun y => y ≠ x) (by simp) (by omega) fun j _ c => hS2 c j

/-- **S17**, the last claim: `χ_ℱ ∈ ML^as \ ML^r`. -/
theorem S017_chi {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {RF : S → S → Prop} [DecidableRel RF]
    {x : S} (hx : IsCentral RF x)
    (hS1 : (univ.filter fun y => y ≠ x).card + 1 ≤
      (((univ.filter fun y => y ≠ x) ×ˢ (univ.filter fun y => y ≠ x)).filter
        fun ab => ¬ RF ab.1 ab.2).card)
    (hS2 : ∀ c j, ¬ s017IsHost RF x c j) :
    chi RF ∈ MLas p S ∧ chi RF ∉ MLr S :=
  ⟨(chi_mem_MLas_iff_absent hp0 hp1.le RF).2 (S017 hp0 hp1 hx hS1 hS2),
    (chi_notMem_MLr_iff RF).2 ⟨x, hx⟩⟩

/-! ## Corollary 20 (S20): the eighteen frames -/

/-- The arrows of the frame with code `c` and `m` non-central points (chapter 2): bit
`m i + j` of `c` (0-based) is the arrow `y_{i+1} → y_{j+1}`; `none` is the central point. -/
def s017codeB (m c : ℕ) : Option (Fin m) → Option (Fin m) → Bool
  | some i, some j => Nat.testBit c (m * i.val + j.val)
  | _, _ => true

/-- The frame with code `c` and `m` non-central points. -/
def s017codeFrame (m c : ℕ) : Option (Fin m) → Option (Fin m) → Prop :=
  fun a b => s017codeB m c a b = true

instance (m c : ℕ) : DecidableRel (s017codeFrame m c) := fun a b =>
  inferInstanceAs (Decidable (s017codeB m c a b = true))

lemma s017codeFrame_central (m c : ℕ) : IsCentral (s017codeFrame m c) none :=
  ⟨rfl, fun u => by cases u <;> exact ⟨rfl, rfl⟩⟩

/-- For `m = 2` the code is the pattern of S5. -/
lemma s017codeFrame_two (c : ℕ) : s017codeFrame 2 c = pattern2 c := by
  funext a b
  rcases a with _ | i <;> rcases b with _ | j <;> simp [s017codeFrame, s017codeB, pattern2]

/-- The eighteen codes of Corollary 20. -/
def s020codes : List ℕ :=
  [20, 21, 28, 29, 73, 82, 83, 89, 98, 99, 105, 113, 115, 121, 211, 214, 285, 309]

/-- The eighteen frames satisfy (S1) and (S2) (checked by `decide`). -/
theorem S020_hyp : ∀ c ∈ s020codes,
    (univ.filter fun y : Option (Fin 3) => y ≠ none).card + 1 ≤
      (((univ.filter fun y : Option (Fin 3) => y ≠ none) ×ˢ
        (univ.filter fun y : Option (Fin 3) => y ≠ none)).filter
          fun ab => ¬ s017codeFrame 3 c ab.1 ab.2).card ∧
    ∀ a b : Option (Fin 3), ¬ s017IsHost (s017codeFrame 3 c) none a b := by
  intro c hc
  simp only [s020codes, List.mem_cons, List.not_mem_nil, or_false] at hc
  unfold s017IsHost
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> decide

/-- **S20** (monograph Corollary 4.20, `cor:eighteen-axioms`), the part verified here: the
eighteen frames are absent, and `χ_ℱ ∈ ML^as \ ML^r`, for every `0 < p < 1`. -/
theorem S020 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : ∀ c ∈ s020codes,
    Absent p (s017codeFrame 3 c) ∧ chi (s017codeFrame 3 c) ∈ MLas p (Option (Fin 3)) ∧
      chi (s017codeFrame 3 c) ∉ MLr (Option (Fin 3)) := by
  intro c hc
  obtain ⟨h1, h2⟩ := S020_hyp c hc
  have := S017_chi hp0 hp1 (s017codeFrame_central 3 c) h1 h2
  exact ⟨S017 hp0 hp1 (s017codeFrame_central 3 c) h1 h2, this⟩

end Modal
