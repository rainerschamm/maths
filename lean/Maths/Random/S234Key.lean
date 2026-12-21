import Maths.Random.S234Cond
import Maths.Statements.S055

/-!
# S234, part 4: the key (the classes of `D` and `E₀`) for `ψ₁`: the sizes of the classes

The *key* of a frame is the family of the patterns of the points of `D` and `E₀`, that is, the
classes `D_i` (8) and `E_j` (4).

* `s234_Conc h πD πE` (the book's (S2), with the deviation `h/8`, `h/4` in place of `k^{0.6}`):
  `| 8 |D_i| - |D| | ≤ h` and `| 4 |E_j| - |E₀| | ≤ h` for all classes;
* `s234_conc_KG`: if `9 |D| - 8 ≤ 8 |E₀| ≤ 9 |D|` (that is `|E| = |E₀| + 1 = ⌈9k/8⌉`) and
  `32 q + 60 h + 32 ≤ k = |D|`, then (S2) makes the key good for the book's set of labels
  `s234_S1` with `s₀ = k - q`, `s₁ = k + q`: an admissible `M` (`4 |M_D| + 9 |M_E| ≤ 31`) has
  `s(M) ≤ k - q`, and every other `M` with `M_D` proper has `4 |M_D| + 9 |M_E| ≥ 33`, so
  `s(M) ≥ k + q`. These are the book's margins `k/32`;
* `s234_pr_notConc`: `P(¬ (S2)) ≤ (64 |D| + 16 |E₀|)/(h + 1)²` (Chebyshev; the book: Hoeffding);
* `s234_pr_notN2`: some point of `D ∪ E₀` has no arrow into some class `E_j` with probability
  at most `4 (|D| + |E₀|) (7/8)^{|E₀|}`.
-/

namespace Modal.S234

open Finset Modal.Random Modal.S045 Modal.S230

local notation "Dep" => Modal.Random.DependsOn

variable {n : ℕ} (D E0 : Finset (Fin n)) (r y : Fin n)

/-- (S2): the sizes of the classes, up to `h/8` resp. `h/4`. -/
def s234_Conc (h : ℕ) (πD : Fin n → s234_I) (πE : Fin n → s234_J) : Prop :=
  (∀ i, D.card ≤ 8 * (D.filter fun d => πD d = i).card + h ∧
    8 * (D.filter fun d => πD d = i).card ≤ D.card + h) ∧
  ∀ j, E0.card ≤ 4 * (E0.filter fun e => πE e = j).card + h ∧
    4 * (E0.filter fun e => πE e = j).card ≤ E0.card + h

/-- Every point of `D ∪ E₀` has an arrow into every class `E_j`. -/
def s234_N2 (x : s234_St n) : Prop :=
  ∀ u ∈ D ∪ E0, ∀ j, ∃ e ∈ E0, s234_patE r y x e = j ∧ x (u, e) = true

/-- The coordinates of the key, and of the arrows from `D ∪ E₀` into `E₀`. -/
def s234_K2 : Set (Fin n × Fin n) :=
  {c | (c.1 ∈ D ∪ E0 ∧ (c.2 ∈ E0 ∨ c.2 = r ∨ c.2 = y)) ∨ (c.1 = r ∧ c.2 ∈ D)}

variable {D E0 r y}

/-! ## From the sizes to a good key -/

/-- The number of points in the classes of `M` is the sum of the sizes of the classes. -/
lemma s234_card_classes {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Finset (Fin n))
    (π : Fin n → ι) (M : ι → Bool) :
    (Q.filter fun d => M (π d) = true).card =
      ∑ i ∈ univ.filter (fun i => M i = true), (Q.filter fun d => π d = i).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := π) (t := univ.filter fun i => M i = true)
    (fun d hd => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hd).2⟩)]
  refine Finset.sum_congr rfl fun i hi => ?_
  congr 1
  rw [filter_filter]
  refine filter_congr fun d _ => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [h]; exact (mem_filter.1 hi).2

lemma s234_classes_le {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Finset (Fin n))
    (π : Fin n → ι) (M : ι → Bool) {c N h : ℕ}
    (hi : ∀ i, c * (Q.filter fun d => π d = i).card ≤ N + h) :
    c * (Q.filter fun d => M (π d) = true).card ≤ s234_cnt M * (N + h) := by
  rw [s234_card_classes, Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => hi i).trans (le_of_eq ?_)
  rw [Finset.sum_const, smul_eq_mul]; rfl

lemma s234_classes_ge {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Finset (Fin n))
    (π : Fin n → ι) (M : ι → Bool) {c N h : ℕ}
    (hi : ∀ i, N ≤ c * (Q.filter fun d => π d = i).card + h) :
    s234_cnt M * N ≤ c * (Q.filter fun d => M (π d) = true).card + s234_cnt M * h := by
  rw [s234_card_classes, Finset.mul_sum]
  have h1 : ∑ i ∈ univ.filter (fun i => M i = true), N ≤
      ∑ i ∈ univ.filter (fun i => M i = true), (c * (Q.filter fun d => π d = i).card + h) :=
    Finset.sum_le_sum fun i _ => hi i
  rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    at h1
  exact h1

lemma s234_cnt_le {ι : Type*} [Fintype ι] (M : ι → Bool) : s234_cnt M ≤ Fintype.card ι :=
  card_le_univ _

lemma s234_cnt_lt {ι : Type*} [Fintype ι] {M : ι → Bool} (h : ∃ i, M i = false) :
    s234_cnt M < Fintype.card ι := by
  obtain ⟨i, hi⟩ := h
  refine card_lt_card (filter_ssubset.2 ⟨i, mem_univ _, ?_⟩)
  rw [hi]; exact Bool.false_ne_true

/-- **The margins**: with the sizes of (S2) and `|E| = ⌈9k/8⌉` the key is good for the book's
set of labels, with `s₀ = k - q` and `s₁ = k + q`. -/
theorem s234_conc_KG {h q : ℕ} {πD : Fin n → s234_I} {πE : Fin n → s234_J}
    (hC : s234_Conc D E0 h πD πE) (hE1 : 9 * D.card ≤ 8 * E0.card + 8)
    (hE2 : 8 * E0.card ≤ 9 * D.card) (hq : 32 * q + 60 * h + 32 ≤ D.card) :
    s234_KG D E0 s234_S1 (D.card - q) (D.card + q) πD πE := by
  obtain ⟨hCD, hCE⟩ := hC
  have c8 : Fintype.card s234_I = 8 := by simp
  have c4 : Fintype.card s234_J = 4 := by simp
  refine ⟨fun i => ?_, fun j => ?_, fun l hl => ?_, fun l hl hp => ?_⟩
  · have h1 := (hCD i).1
    have : 0 < (D.filter fun d => πD d = i).card := by omega
    obtain ⟨d, hd⟩ := card_pos.1 this
    exact ⟨d, (mem_filter.1 hd).1, (mem_filter.1 hd).2⟩
  · have h1 := (hCE j).1
    have : 0 < (E0.filter fun e => πE e = j).card := by omega
    obtain ⟨e, he⟩ := card_pos.1 this
    exact ⟨e, (mem_filter.1 he).1, (mem_filter.1 he).2⟩
  · have hw := s234_mem_S1.1 hl
    unfold s234_w1 at hw
    have hA := s234_classes_le D πD l.2.2.1 (fun i => (hCD i).2)
    have hB := s234_classes_le E0 πE l.2.2.2 (fun j => (hCE j).2)
    unfold s234_sP
    generalize (D.filter fun d => l.2.2.1 (πD d) = true).card = A at hA ⊢
    generalize (E0.filter fun e => l.2.2.2 (πE e) = true).card = B at hB ⊢
    generalize s234_cnt l.2.2.1 = a at hw hA
    generalize s234_cnt l.2.2.2 = b at hw hB
    generalize D.card = k at *
    generalize E0.card = e at *
    have ha : a ≤ 7 := by omega
    have hb : b ≤ 3 := by omega
    interval_cases a <;> interval_cases b <;> omega
  · have hw : ¬ s234_w1 l := fun h => hl (s234_mem_S1.2 h)
    unfold s234_w1 at hw
    have ha := s234_cnt_lt hp
    have hb := s234_cnt_le l.2.2.2
    rw [c8] at ha
    rw [c4] at hb
    have hA := s234_classes_ge D πD l.2.2.1 (fun i => (hCD i).1)
    have hB := s234_classes_ge E0 πE l.2.2.2 (fun j => (hCE j).1)
    unfold s234_sP
    generalize (D.filter fun d => l.2.2.1 (πD d) = true).card = A at hA ⊢
    generalize (E0.filter fun e => l.2.2.2 (πE e) = true).card = B at hB ⊢
    generalize s234_cnt l.2.2.1 = a at hw hA ha
    generalize s234_cnt l.2.2.2 = b at hw hB hb
    generalize D.card = k at *
    generalize E0.card = e at *
    interval_cases a <;> interval_cases b <;> omega

/-! ## Dependence on the key -/

lemma s234_conc_congr {πD πD' : Fin n → s234_I} {πE πE' : Fin n → s234_J}
    (hD : ∀ d ∈ D, πD d = πD' d) (hE : ∀ e ∈ E0, πE e = πE' e) (h : ℕ) :
    s234_Conc D E0 h πD πE ↔ s234_Conc D E0 h πD' πE' := by
  have e1 : ∀ i, (D.filter fun d => πD d = i) = D.filter fun d => πD' d = i := fun i =>
    filter_congr fun d hd => by rw [hD d hd]
  have e2 : ∀ j, (E0.filter fun e => πE e = j) = E0.filter fun e => πE' e = j := fun j =>
    filter_congr fun e he => by rw [hE e he]
  unfold s234_Conc
  simp only [e1, e2]

lemma s234_patD_congr {x x' : s234_St n} (h : ∀ c ∈ s234_K2 D E0 r y, x c = x' c) :
    ∀ d ∈ D, s234_patD r y x d = s234_patD r y x' d := by
  intro d hd
  unfold s234_patD
  rw [h (r, d) (Or.inr ⟨rfl, hd⟩), h (d, r) (Or.inl ⟨mem_union_left _ hd, Or.inr (Or.inl rfl)⟩),
    h (d, y) (Or.inl ⟨mem_union_left _ hd, Or.inr (Or.inr rfl)⟩)]

lemma s234_patE_congr {x x' : s234_St n} (h : ∀ c ∈ s234_K2 D E0 r y, x c = x' c) :
    ∀ e ∈ E0, s234_patE r y x e = s234_patE r y x' e := by
  intro e he
  unfold s234_patE
  rw [h (e, r) (Or.inl ⟨mem_union_right _ he, Or.inr (Or.inl rfl)⟩),
    h (e, y) (Or.inl ⟨mem_union_right _ he, Or.inr (Or.inr rfl)⟩)]

lemma s234_dep_conc (h : ℕ) :
    Dep (fun x : s234_St n => ¬ s234_Conc D E0 h (s234_patD r y x) (s234_patE r y x))
      (s234_K2 D E0 r y) :=
  fun _ _ hx => not_congr (s234_conc_congr (s234_patD_congr hx) (s234_patE_congr hx) h)

lemma s234_dep_N2 :
    Dep (fun x : s234_St n => ¬ s234_N2 D E0 r y x) (s234_K2 D E0 r y) := by
  have key : ∀ {x x' : s234_St n}, (∀ c ∈ s234_K2 D E0 r y, x c = x' c) →
      s234_N2 D E0 r y x → s234_N2 D E0 r y x' := by
    intro x x' h hN u hu i
    obtain ⟨e, he, hi, hx⟩ := hN u hu i
    refine ⟨e, he, ?_, ?_⟩
    · rw [← s234_patE_congr h e he, hi]
    · rw [← h (u, e) (Or.inl ⟨hu, Or.inl he⟩), hx]
  exact fun x x' h => not_congr ⟨key h, key fun c hc => (h c hc).symm⟩

/-! ## The sizes of the classes: Chebyshev -/

lemma s234_patD_eq_iff (x : s234_St n) (u : Fin n) (i : s234_I) :
    s234_patD r y x u = i ↔ x (r, u) = i.1 ∧ x (u, r) = i.2.1 ∧ x (u, y) = i.2.2 := by
  unfold s234_patD
  rw [Prod.ext_iff, Prod.ext_iff]

lemma s234_patE_eq_iff (x : s234_St n) (u : Fin n) (j : s234_J) :
    s234_patE r y x u = j ↔ x (u, r) = j.1 ∧ x (u, y) = j.2 := by
  unfold s234_patE; exact Prod.ext_iff

/-- One `D`-class: Chebyshev. -/
lemma s234_cheb_D (hc : s234_Cf D E0 r y) (i : s234_I) {s : ℝ} (hs : 0 < s) :
    pr (1 / 2) (fun x : s234_St n =>
      s ≤ |((D.filter fun d => s234_patD r y x d = i).card : ℝ) - D.card * (1 / 8)|) ≤
      D.card * (1 / 8) / s ^ 2 := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hne : ∀ d ∈ D, d ≠ r := fun d hd h => hc.hrD (h ▸ hd)
  have hdep : ∀ d : Fin n, Dep (fun x : s234_St n => s234_patD r y x d = i)
      {c | c = (r, d) ∨ c = (d, r) ∨ c = (d, y)} := fun d x x' h => by
    change s234_patD r y x d = i ↔ s234_patD r y x' d = i
    unfold s234_patD
    rw [h (r, d) (Or.inl rfl), h (d, r) (Or.inr (Or.inl rfl)), h (d, y) (Or.inr (Or.inr rfl))]
  have h1 : ∀ d ∈ D, pr (1 / 2) (fun x : s234_St n => s234_patD r y x d = i) = 1 / 8 := by
    intro d hd
    rw [pr_congr fun x => s234_patD_eq_iff x d i]
    exact s230_pr_eq3 (fun h => hne d hd (Prod.mk.inj h).2)
      (fun h => hne d hd (Prod.mk.inj h).1.symm) (fun h => hc.hry (Prod.mk.inj h).2) _ _ _
  refine s055_cheb hp hp1 D (fun d x => s234_patD r y x d = i) (by norm_num) h1 ?_ hs
  intro d hd d' hd' hdd'
  rw [pr_and (hdep d) (hdep d'), h1 d hd, h1 d' hd']
  · norm_num
  · rw [Set.disjoint_left]
    rintro c (rfl | rfl | rfl) (h | h | h)
    · exact hdd' (Prod.mk.inj h).2
    · exact hne d' hd' (Prod.mk.inj h).1.symm
    · exact hne d' hd' (Prod.mk.inj h).1.symm
    · exact hne d hd (Prod.mk.inj h).1
    · exact hdd' (Prod.mk.inj h).1
    · exact hdd' (Prod.mk.inj h).1
    · exact hne d hd (Prod.mk.inj h).1
    · exact hdd' (Prod.mk.inj h).1
    · exact hdd' (Prod.mk.inj h).1

/-- One `E`-class: Chebyshev. -/
lemma s234_cheb_E (hc : s234_Cf D E0 r y) (j : s234_J) {s : ℝ} (hs : 0 < s) :
    pr (1 / 2) (fun x : s234_St n =>
      s ≤ |((E0.filter fun e => s234_patE r y x e = j).card : ℝ) - E0.card * (1 / 4)|) ≤
      E0.card * (1 / 4) / s ^ 2 := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hdep : ∀ e : Fin n, Dep (fun x : s234_St n => s234_patE r y x e = j)
      {c | c = (e, r) ∨ c = (e, y)} := fun e x x' h => by
    change s234_patE r y x e = j ↔ s234_patE r y x' e = j
    unfold s234_patE
    rw [h (e, r) (Or.inl rfl), h (e, y) (Or.inr rfl)]
  have h1 : ∀ e ∈ E0, pr (1 / 2) (fun x : s234_St n => s234_patE r y x e = j) = 1 / 4 := by
    intro e _
    rw [pr_congr fun x => s234_patE_eq_iff x e j]
    exact s230_pr_eq2 (fun h => hc.hry (Prod.mk.inj h).2) _ _
  refine s055_cheb hp hp1 E0 (fun e x => s234_patE r y x e = j) (by norm_num) h1 ?_ hs
  intro e he e' he' hee'
  rw [pr_and (hdep e) (hdep e'), h1 e he, h1 e' he']
  · norm_num
  · rw [Set.disjoint_left]
    rintro c (rfl | rfl) (h | h) <;> exact hee' (Prod.mk.inj h).1

/-- **(S2) fails with small probability.** -/
theorem s234_pr_notConc (hc : s234_Cf D E0 r y) (h : ℕ) :
    pr (1 / 2) (fun x : s234_St n =>
      ¬ s234_Conc D E0 h (s234_patD r y x) (s234_patE r y x)) ≤
      (64 * D.card + 16 * E0.card) / ((h : ℝ) + 1) ^ 2 := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hh : (0 : ℝ) < (h : ℝ) + 1 := by positivity
  have hsplit : ∀ x : s234_St n,
      ¬ s234_Conc D E0 h (s234_patD r y x) (s234_patE r y x) →
      (∃ i ∈ (univ : Finset s234_I), ((h : ℝ) + 1) / 8 ≤
        |((D.filter fun d => s234_patD r y x d = i).card : ℝ) - D.card * (1 / 8)|) ∨
      (∃ j ∈ (univ : Finset s234_J), ((h : ℝ) + 1) / 4 ≤
        |((E0.filter fun e => s234_patE r y x e = j).card : ℝ) - E0.card * (1 / 4)|) := by
    intro x hx
    unfold s234_Conc at hx
    rw [not_and_or] at hx
    rcases hx with hx | hx
    · push Not at hx
      obtain ⟨i, hi⟩ := hx
      refine Or.inl ⟨i, mem_univ _, ?_⟩
      generalize (D.filter fun d => s234_patD r y x d = i).card = c at hi ⊢
      by_cases h1 : D.card ≤ 8 * c + h
      · have h2 := hi h1
        have h3 : (D.card : ℝ) + h + 1 ≤ 8 * c := by exact_mod_cast h2
        rw [le_abs]; left; linarith
      · have h3 : 8 * (c : ℝ) + h + 1 ≤ D.card := by
          push Not at h1; exact_mod_cast h1
        rw [le_abs]; right; linarith
    · push Not at hx
      obtain ⟨j, hj⟩ := hx
      refine Or.inr ⟨j, mem_univ _, ?_⟩
      generalize (E0.filter fun e => s234_patE r y x e = j).card = c at hj ⊢
      by_cases h1 : E0.card ≤ 4 * c + h
      · have h2 := hj h1
        have h3 : (E0.card : ℝ) + h + 1 ≤ 4 * c := by exact_mod_cast h2
        rw [le_abs]; left; linarith
      · have h3 : 4 * (c : ℝ) + h + 1 ≤ E0.card := by
          push Not at h1; exact_mod_cast h1
        rw [le_abs]; right; linarith
  refine (pr_mono hp hp1 hsplit).trans ((pr_or_le hp hp1 _ _).trans ?_)
  have hD : pr (1 / 2) (fun x : s234_St n => ∃ i ∈ (univ : Finset s234_I), ((h : ℝ) + 1) / 8 ≤
      |((D.filter fun d => s234_patD r y x d = i).card : ℝ) - D.card * (1 / 8)|) ≤
      64 * D.card / ((h : ℝ) + 1) ^ 2 := by
    refine (pr_exists_le hp hp1 _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => s234_cheb_D hc i (by positivity)).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have : ((univ : Finset s234_I).card : ℝ) = 8 := by simp [Finset.card_univ]
    rw [this]; field_simp; ring
  have hE : pr (1 / 2) (fun x : s234_St n => ∃ j ∈ (univ : Finset s234_J), ((h : ℝ) + 1) / 4 ≤
      |((E0.filter fun e => s234_patE r y x e = j).card : ℝ) - E0.card * (1 / 4)|) ≤
      16 * E0.card / ((h : ℝ) + 1) ^ 2 := by
    refine (pr_exists_le hp hp1 _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => s234_cheb_E hc j (by positivity)).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have : ((univ : Finset s234_J).card : ℝ) = 4 := by simp [Finset.card_univ]
    rw [this]; field_simp; ring
  refine (add_le_add hD hE).trans (le_of_eq ?_)
  rw [add_div]

/-! ## Arrows from `D ∪ E₀` into the classes of `E₀` -/

/-- Some point of `D ∪ E₀` misses some class `E_j`. -/
theorem s234_pr_notN2 (hc : s234_Cf D E0 r y) :
    pr (1 / 2) (fun x : s234_St n => ¬ s234_N2 D E0 r y x) ≤
      4 * ((D ∪ E0).card : ℝ) * (7 / 8 : ℝ) ^ E0.card := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hsplit : ∀ x : s234_St n, ¬ s234_N2 D E0 r y x →
      ∃ u ∈ D ∪ E0, ∃ i ∈ (univ : Finset s234_J), ∀ e ∈ E0,
        ¬ (x (e, r) = i.1 ∧ x (e, y) = i.2 ∧ x (u, e) = true) := by
    intro x hx
    unfold s234_N2 at hx
    push Not at hx
    obtain ⟨u, hu, i, hi⟩ := hx
    refine ⟨u, hu, i, mem_univ _, fun e he ⟨h1, h2, h3⟩ => ?_⟩
    exact absurd h3 (by
      have := hi e he ((s234_patE_eq_iff x e i).2 ⟨h1, h2⟩)
      simpa using this)
  refine (pr_mono hp hp1 hsplit).trans ((pr_exists_le hp hp1 _ _).trans ?_)
  have hone : ∀ u ∈ D ∪ E0, ∀ i : s234_J,
      pr (1 / 2) (fun x : s234_St n => ∀ e ∈ E0,
        ¬ (x (e, r) = i.1 ∧ x (e, y) = i.2 ∧ x (u, e) = true)) = (7 / 8 : ℝ) ^ E0.card := by
    intro u _ i
    rw [pr_forall_finset E0 _ (fun e => {c | c = (e, r) ∨ c = (e, y) ∨ c = (u, e)})
      (fun e _ => (s230_dep_eq3 _ _ _ _ _ _).not)]
    · rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun e he => ?_
      have her : e ≠ r := fun h => hc.hrE (h ▸ he)
      have hey : e ≠ y := fun h => hc.hyE (h ▸ he)
      have h1 := s230_pr_eq3 (a := ((e, r) : Fin n × Fin n)) (b := (e, y)) (c := (u, e))
        (fun h => hc.hry (Prod.mk.inj h).2) (fun h => her (Prod.mk.inj h).2.symm)
        (fun h => hey (Prod.mk.inj h).2.symm) i.1 i.2 true
      have h2 := pr_add_not (p := (1 / 2 : ℝ)) (fun x : s234_St n =>
        x (e, r) = i.1 ∧ x (e, y) = i.2 ∧ x (u, e) = true)
      linarith
    · intro e he e' he' hee'
      have her : e ≠ r := fun h => hc.hrE (h ▸ he)
      have hey : e ≠ y := fun h => hc.hyE (h ▸ he)
      have her' : e' ≠ r := fun h => hc.hrE (h ▸ he')
      have hey' : e' ≠ y := fun h => hc.hyE (h ▸ he')
      rw [Set.disjoint_left]
      rintro c (rfl | rfl | rfl) (h | h | h)
      · exact hee' (Prod.mk.inj h).1
      · exact hee' (Prod.mk.inj h).1
      · exact her' (Prod.mk.inj h).2.symm
      · exact hee' (Prod.mk.inj h).1
      · exact hee' (Prod.mk.inj h).1
      · exact hey' (Prod.mk.inj h).2.symm
      · exact her (Prod.mk.inj h).2
      · exact hey (Prod.mk.inj h).2
      · exact hee' (Prod.mk.inj h).2
  have hu : ∀ u ∈ D ∪ E0, pr (1 / 2) (fun x : s234_St n => ∃ i ∈ (univ : Finset s234_J),
      ∀ e ∈ E0, ¬ (x (e, r) = i.1 ∧ x (e, y) = i.2 ∧ x (u, e) = true)) ≤
        4 * (7 / 8 : ℝ) ^ E0.card := by
    intro u hu
    refine (pr_exists_le hp hp1 _ _).trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl fun i _ => hone u hu i, Finset.sum_const]
    simp
  refine (Finset.sum_le_sum hu).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]; ring

end Modal.S234
