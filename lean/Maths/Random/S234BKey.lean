import Maths.Random.S234BCond
import Maths.Random.S234Key

/-!
# S234, part 13: the classes for `ψ₂`: sizes and margins

The classes of `D⁻` and `E` are given by the arrows inside `U = D⁻ ∪ E ∪ {r, y}` (the *key*);
the classes of `K` by an assignment `a : Fin n → Option (Bool × Bool)` (`a v = some (c, α)` iff
`v ∈ K_{cα}`, `a v = none` for the bulk; `s234b_K0 a`, `s234b_Ba a`). Together they give fixed
classes `s234b_Qa a` with the pattern `s234b_pa x a`.

* `s234b_Conc1 h x` (the book's (S2) for `D⁻` and `E`): `|4 |D_i| - |D⁻|| ≤ h`,
  `|2 |E_j| - |E|| ≤ h`; `s234b_ConcK h k a` (for `K`): `|5 |K_l| - 3k| ≤ h` (the book: `u/4`
  with `u = 2.4 k`);
* `s234b_conc_KG`: with `|D⁻| = k - 1`, `|E| = ⌈9k/8⌉` and `80 q + 204 h + 70 ≤ 5k` these sizes
  make the classes good for the book's set of labels `s234b_S2` with `s₀ = k - q`,
  `s₁ = k + q`: an admissible `M` has `20 |M_D| + 45 |M_E| + 48 |M_K| ≤ 68`, every other `M` with
  `M_D` proper has it `≥ 85` (the book's margins `k/16`);
* `s234b_pr_notConc1`: `P(¬ Conc1) ≤ (16 |D⁻| + 4 |E|)/(h + 1)²` (Chebyshev);
* `s234b_pr_notN2a`: some point of `D⁻ ∪ E` has no arrow into some class `E_α` with probability
  at most `2 (|D⁻| + |E|) (3/4)^{|E|}`.
-/

namespace Modal.S234

open Finset Modal.Random Modal.S045 Modal.S230

local notation "Dep" => Modal.Random.DependsOn

variable {n : ℕ} (Dm E : Finset (Fin n)) (r y : Fin n)

/-- The points of `K` for the assignment `a`. -/
def s234b_K0 (a : Fin n → Option (Bool × Bool)) : Finset (Fin n) :=
  (s234b_R Dm E r y).filter fun v => (a v).isSome = true

/-- The bulk for the assignment `a`. -/
def s234b_Ba (a : Fin n → Option (Bool × Bool)) : Finset (Fin n) :=
  (s234b_R Dm E r y).filter fun v => a v = none

/-- `Q = D⁻ ∪ E ∪ K` for the assignment `a`. -/
def s234b_Qa (a : Fin n → Option (Bool × Bool)) : Finset (Fin n) :=
  Dm ∪ E ∪ s234b_K0 Dm E r y a

/-- The pattern for the key of `x` and the assignment `a`. -/
def s234b_pa (x : s234_St n) (a : Fin n → Option (Bool × Bool)) (u : Fin n) : s234b_X :=
  if u ∈ Dm then .inl (s234b_patD r x u) else if u ∈ E then .inr (.inl (x (u, r)))
  else .inr (.inr ((a u).getD (false, false)))

/-- (S2) for `D⁻` and `E`. -/
def s234b_Conc1 (h : ℕ) (x : s234_St n) : Prop :=
  (∀ i, Dm.card ≤ 4 * (Dm.filter fun d => s234b_patD r x d = i).card + h ∧
    4 * (Dm.filter fun d => s234b_patD r x d = i).card ≤ Dm.card + h) ∧
  ∀ j, E.card ≤ 2 * (E.filter fun e => x (e, r) = j).card + h ∧
    2 * (E.filter fun e => x (e, r) = j).card ≤ E.card + h

/-- (S2) for `K`. -/
def s234b_ConcK (h k : ℕ) (a : Fin n → Option (Bool × Bool)) : Prop :=
  ∀ l, 3 * k ≤ 5 * ((s234b_R Dm E r y).filter fun v => a v = some l).card + h ∧
    5 * ((s234b_R Dm E r y).filter fun v => a v = some l).card ≤ 3 * k + h

/-- Every point of `D⁻ ∪ E` has an arrow into every class `E_α`. -/
def s234b_N2a (x : s234_St n) : Prop :=
  ∀ u ∈ Dm ∪ E, ∀ j, ∃ e ∈ E, x (e, r) = j ∧ x (u, e) = true

/-- The coordinates of the key, and of the arrows from `D⁻ ∪ E` into `E`. -/
def s234b_K2 : Set (Fin n × Fin n) :=
  {c | (c.1 ∈ Dm ∪ E ∧ (c.2 ∈ E ∨ c.2 = r)) ∨ (c.1 = r ∧ c.2 ∈ Dm)}

variable {Dm E r y} {x : s234_St n} {a : Fin n → Option (Bool × Bool)}

lemma s234b_mem_K0 {v : Fin n} : v ∈ s234b_K0 Dm E r y a ↔
    v ∈ s234b_R Dm E r y ∧ (a v).isSome = true := by simp [s234b_K0]

lemma s234b_mem_Ba {v : Fin n} : v ∈ s234b_Ba Dm E r y a ↔
    v ∈ s234b_R Dm E r y ∧ a v = none := by simp [s234b_Ba]

lemma s234b_mem_Qa {u : Fin n} : u ∈ s234b_Qa Dm E r y a ↔
    u ∈ Dm ∨ u ∈ E ∨ u ∈ s234b_K0 Dm E r y a := by
  simp only [s234b_Qa, mem_union]; tauto

lemma s234b_pa_D {u : Fin n} (hu : u ∈ Dm) :
    s234b_pa Dm E r x a u = .inl (s234b_patD r x u) := by simp [s234b_pa, hu]

lemma s234b_pa_E (hc : s234b_Cf Dm E r y) {u : Fin n} (hu : u ∈ E) :
    s234b_pa Dm E r x a u = .inr (.inl (x (u, r))) := by
  have h3 : u ∉ Dm := fun h => Finset.disjoint_left.1 hc.hDE h hu
  simp [s234b_pa, hu, h3]

lemma s234b_pa_K {u : Fin n} (hu : u ∈ s234b_R Dm E r y) :
    s234b_pa Dm E r x a u = .inr (.inr ((a u).getD (false, false))) := by
  obtain ⟨h1, h2, -, -⟩ := s234b_mem_R.1 hu
  simp [s234b_pa, h1, h2]

/-- The fixed classes are well formed. -/
lemma s234b_qok (hc : s234b_Cf Dm E r y) :
    s234b_QOk (s234b_Qa Dm E r y a) Dm (s234b_Ba Dm E r y a) (s234b_pa Dm E r x a) r y := by
  have hRQ : ∀ {v}, v ∈ s234b_R Dm E r y → v ∉ Dm ∧ v ∉ E ∧ v ≠ r ∧ v ≠ y :=
    fun h => s234b_mem_R.1 h
  refine ⟨hc.hry, fun h => ?_, fun h => ?_, fun d hd => ⟨fun h => ⟨_, s234b_pa_D h⟩, ?_⟩,
    fun d hd => s234b_mem_Qa.2 (Or.inl hd), fun v hv => ?_⟩
  · rcases s234b_mem_Qa.1 h with h | h | h
    · exact hc.hrD h
    · exact hc.hrE h
    · exact (hRQ (s234b_mem_K0.1 h).1).2.2.1 rfl
  · rcases s234b_mem_Qa.1 h with h | h | h
    · exact hc.hyD h
    · exact hc.hyE h
    · exact (hRQ (s234b_mem_K0.1 h).1).2.2.2 rfl
  · rintro ⟨i, hi⟩
    rcases s234b_mem_Qa.1 hd with h | h | h
    · exact h
    · rw [s234b_pa_E hc h] at hi; cases hi
    · rw [s234b_pa_K (s234b_mem_K0.1 h).1] at hi; cases hi
  · obtain ⟨hR, hn⟩ := s234b_mem_Ba.1 hv
    obtain ⟨h1, h2, h3, h4⟩ := hRQ hR
    refine ⟨fun h => ?_, h3, h4⟩
    rcases s234b_mem_Qa.1 h with h | h | h
    · exact h1 h
    · exact h2 h
    · have := (s234b_mem_K0.1 h).2
      rw [hn] at this; exact Bool.false_ne_true this

/-! ## From the sizes to good classes -/

/-- `s(M)` as the sum over the three kinds of classes. -/
lemma s234b_sG_eq (hc : s234b_Cf Dm E r y) (M : s234b_X → Bool) :
    s234b_sG (s234b_Qa Dm E r y a) (s234b_pa Dm E r x a) M =
      (Dm.filter fun d => M (.inl (s234b_patD r x d)) = true).card +
      (E.filter fun e => M (.inr (.inl (x (e, r)))) = true).card +
      ((s234b_K0 Dm E r y a).filter fun v =>
        M (.inr (.inr ((a v).getD (false, false)))) = true).card := by
  have hK : ∀ {v}, v ∈ s234b_K0 Dm E r y a → v ∉ Dm ∧ v ∉ E := fun h =>
    ⟨(s234b_mem_R.1 (s234b_mem_K0.1 h).1).1, (s234b_mem_R.1 (s234b_mem_K0.1 h).1).2.1⟩
  have d1 : Disjoint (Dm ∪ E) (s234b_K0 Dm E r y a) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    rcases mem_union.1 h1 with h | h
    · exact (hK h2).1 h
    · exact (hK h2).2 h
  unfold s234b_sG s234b_Qa
  have e1 : (Dm.filter fun d => M (s234b_pa Dm E r x a d) = true) =
      Dm.filter fun d => M (.inl (s234b_patD r x d)) = true :=
    filter_congr fun d hd => by rw [s234b_pa_D hd]
  have e2 : (E.filter fun d => M (s234b_pa Dm E r x a d) = true) =
      E.filter fun e => M (.inr (.inl (x (e, r)))) = true :=
    filter_congr fun d hd => by rw [s234b_pa_E hc hd]
  have e3 : ((s234b_K0 Dm E r y a).filter fun d => M (s234b_pa Dm E r x a d) = true) =
      (s234b_K0 Dm E r y a).filter fun v =>
        M (.inr (.inr ((a v).getD (false, false)))) = true :=
    filter_congr fun d hd => by rw [s234b_pa_K (s234b_mem_K0.1 hd).1]
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter d1), filter_union,
    card_union_of_disjoint (disjoint_filter_filter hc.hDE), e1, e2, e3]

lemma s234b_K_class (l : Bool × Bool) :
    ((s234b_K0 Dm E r y a).filter fun v => (a v).getD (false, false) = l) =
      (s234b_R Dm E r y).filter fun v => a v = some l := by
  ext v
  simp only [mem_filter, s234b_mem_K0]
  constructor
  · rintro ⟨⟨hR, hs⟩, hg⟩
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hs
    rw [hw] at hg ⊢
    exact ⟨hR, by simpa using hg⟩
  · rintro ⟨hR, hs⟩
    rw [hs]; exact ⟨⟨hR, rfl⟩, rfl⟩

/-- **The margins**: with the sizes of (S2), `|D⁻| = k - 1` and `|E| = ⌈9k/8⌉` the classes are
good for the book's set of labels, with `s₀ = k - q` and `s₁ = k + q`. -/
theorem s234b_conc_KG (hc : s234b_Cf Dm E r y) {h q k : ℕ} (hC1 : s234b_Conc1 Dm E r h x)
    (hCK : s234b_ConcK Dm E r y h k a) (hD : Dm.card + 1 = k) (hE1 : 9 * k ≤ 8 * E.card)
    (hE2 : 8 * E.card ≤ 9 * k + 7) (hq : 80 * q + 204 * h + 70 ≤ 5 * k) :
    s234b_KG (s234b_Qa Dm E r y a) (s234b_pa Dm E r x a) s234b_S2 (k - q) (k + q) := by
  obtain ⟨hCD, hCE⟩ := hC1
  have hCK' : ∀ l, 3 * k ≤ 5 * ((s234b_K0 Dm E r y a).filter
      fun v => (a v).getD (false, false) = l).card + h ∧
      5 * ((s234b_K0 Dm E r y a).filter fun v => (a v).getD (false, false) = l).card ≤
        3 * k + h := fun l => by rw [s234b_K_class]; exact hCK l
  have c4 : Fintype.card (Bool × Bool) = 4 := by simp
  have c2 : Fintype.card Bool = 2 := by simp
  refine ⟨fun i => ?_, fun l hl => ?_, fun l hl hp => ?_⟩
  · rcases i with i | j | l
    · have h1 := (hCD i).1
      have : 0 < (Dm.filter fun d => s234b_patD r x d = i).card := by omega
      obtain ⟨d, hd⟩ := card_pos.1 this
      exact ⟨d, s234b_mem_Qa.2 (Or.inl (mem_filter.1 hd).1), by
        rw [s234b_pa_D (mem_filter.1 hd).1, (mem_filter.1 hd).2]⟩
    · have h1 := (hCE j).1
      have : 0 < (E.filter fun e => x (e, r) = j).card := by omega
      obtain ⟨d, hd⟩ := card_pos.1 this
      exact ⟨d, s234b_mem_Qa.2 (Or.inr (Or.inl (mem_filter.1 hd).1)), by
        rw [s234b_pa_E hc (mem_filter.1 hd).1, (mem_filter.1 hd).2]⟩
    · have h1 := (hCK' l).1
      have : 0 < ((s234b_K0 Dm E r y a).filter
          fun v => (a v).getD (false, false) = l).card := by omega
      obtain ⟨d, hd⟩ := card_pos.1 this
      exact ⟨d, s234b_mem_Qa.2 (Or.inr (Or.inr (mem_filter.1 hd).1)), by
        rw [s234b_pa_K (s234b_mem_K0.1 (mem_filter.1 hd).1).1, (mem_filter.1 hd).2]⟩
  · have hw := s234b_mem_S2.1 hl
    unfold s234b_w2 at hw
    have hA := s234_classes_le Dm (s234b_patD r x) (fun i => l.2.2 (.inl i))
      (fun i => (hCD i).2)
    have hB := s234_classes_le E (fun e => x (e, r)) (fun j => l.2.2 (.inr (.inl j)))
      (fun j => (hCE j).2)
    have hC := s234_classes_le (s234b_K0 Dm E r y a) (fun v => (a v).getD (false, false))
      (fun i => l.2.2 (.inr (.inr i))) (fun i => (hCK' i).2)
    rw [s234b_sG_eq hc]
    generalize (Dm.filter fun d => l.2.2 (.inl (s234b_patD r x d)) = true).card = A at hA ⊢
    generalize (E.filter fun e => l.2.2 (.inr (.inl (x (e, r)))) = true).card = B at hB ⊢
    generalize ((s234b_K0 Dm E r y a).filter fun v =>
      l.2.2 (.inr (.inr ((a v).getD (false, false)))) = true).card = C at hC ⊢
    generalize s234_cnt (fun i : Bool × Bool => l.2.2 (.inl i)) = ca at hw hA
    generalize s234_cnt (fun j : Bool => l.2.2 (.inr (.inl j))) = cb at hw hB
    generalize s234_cnt (fun i : Bool × Bool => l.2.2 (.inr (.inr i))) = cc at hw hC
    generalize Dm.card = kd at *
    generalize E.card = e at *
    have ha : ca ≤ 3 := by omega
    have hb : cb ≤ 1 := by omega
    have hcc : cc ≤ 1 := by omega
    interval_cases ca <;> interval_cases cb <;> interval_cases cc <;> omega
  · have hw : ¬ s234b_w2 l := fun h => hl (s234b_mem_S2.2 h)
    unfold s234b_w2 at hw
    have ha := s234_cnt_lt (M := fun i : Bool × Bool => l.2.2 (.inl i)) hp
    have hb := s234_cnt_le (fun j : Bool => l.2.2 (.inr (.inl j)))
    have hcc := s234_cnt_le (fun i : Bool × Bool => l.2.2 (.inr (.inr i)))
    rw [c4] at ha hcc
    rw [c2] at hb
    have hA := s234_classes_ge Dm (s234b_patD r x) (fun i => l.2.2 (.inl i))
      (fun i => (hCD i).1)
    have hB := s234_classes_ge E (fun e => x (e, r)) (fun j => l.2.2 (.inr (.inl j)))
      (fun j => (hCE j).1)
    have hC := s234_classes_ge (s234b_K0 Dm E r y a) (fun v => (a v).getD (false, false))
      (fun i => l.2.2 (.inr (.inr i))) (fun i => (hCK' i).1)
    rw [s234b_sG_eq hc]
    generalize (Dm.filter fun d => l.2.2 (.inl (s234b_patD r x d)) = true).card = A at hA ⊢
    generalize (E.filter fun e => l.2.2 (.inr (.inl (x (e, r)))) = true).card = B at hB ⊢
    generalize ((s234b_K0 Dm E r y a).filter fun v =>
      l.2.2 (.inr (.inr ((a v).getD (false, false)))) = true).card = C at hC ⊢
    generalize s234_cnt (fun i : Bool × Bool => l.2.2 (.inl i)) = ca at hw hA ha
    generalize s234_cnt (fun j : Bool => l.2.2 (.inr (.inl j))) = cb at hw hB hb
    generalize s234_cnt (fun i : Bool × Bool => l.2.2 (.inr (.inr i))) = cc at hw hC hcc
    generalize Dm.card = kd at *
    generalize E.card = e at *
    interval_cases ca <;> interval_cases cb <;> interval_cases cc <;> omega

/-! ## Dependence on the key -/

lemma s234b_conc1_congr {x x' : s234_St n} (h : ∀ c ∈ s234b_K2 Dm E r, x c = x' c) (hh : ℕ) :
    s234b_Conc1 Dm E r hh x ↔ s234b_Conc1 Dm E r hh x' := by
  have e1 : ∀ i, (Dm.filter fun d => s234b_patD r x d = i) =
      Dm.filter fun d => s234b_patD r x' d = i := fun i =>
    filter_congr fun d hd => by
      unfold s234b_patD
      rw [h (r, d) (Or.inr ⟨rfl, hd⟩), h (d, r) (Or.inl ⟨mem_union_left _ hd, Or.inr rfl⟩)]
  have e2 : ∀ j, (E.filter fun e => x (e, r) = j) = E.filter fun e => x' (e, r) = j := fun j =>
    filter_congr fun e he => by rw [h (e, r) (Or.inl ⟨mem_union_right _ he, Or.inr rfl⟩)]
  unfold s234b_Conc1
  simp only [e1, e2]

lemma s234b_dep_keyfail (hh : ℕ) :
    Dep (fun x : s234_St n => ¬ s234b_Conc1 Dm E r hh x ∨ ¬ s234b_N2a Dm E r x)
      (s234b_K2 Dm E r) := by
  have key : ∀ {x x' : s234_St n}, (∀ c ∈ s234b_K2 Dm E r, x c = x' c) →
      s234b_N2a Dm E r x → s234b_N2a Dm E r x' := by
    intro x x' h hN u hu j
    obtain ⟨e, he, hi, hx⟩ := hN u hu j
    refine ⟨e, he, ?_, ?_⟩
    · rw [← h (e, r) (Or.inl ⟨mem_union_right _ he, Or.inr rfl⟩), hi]
    · rw [← h (u, e) (Or.inl ⟨hu, Or.inl he⟩), hx]
  exact fun x x' h => or_congr (not_congr (s234b_conc1_congr h hh))
    (not_congr ⟨key h, key fun c hc => (h c hc).symm⟩)

/-! ## The sizes of the classes of `D⁻` and `E`: Chebyshev -/

/-- **(S2) for `D⁻` and `E` fails with small probability.** -/
theorem s234b_pr_notConc1 (hc : s234b_Cf Dm E r y) (h : ℕ) :
    pr (1 / 2) (fun x : s234_St n => ¬ s234b_Conc1 Dm E r h x) ≤
      (16 * Dm.card + 4 * E.card) / ((h : ℝ) + 1) ^ 2 := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hh : (0 : ℝ) < (h : ℝ) + 1 := by positivity
  have hne : ∀ d ∈ Dm, d ≠ r := fun d hd h => hc.hrD (h ▸ hd)
  -- one `D`-class
  have chebD : ∀ i : Bool × Bool, pr (1 / 2) (fun x : s234_St n => ((h : ℝ) + 1) / 4 ≤
      |((Dm.filter fun d => s234b_patD r x d = i).card : ℝ) - Dm.card * (1 / 4)|) ≤
      Dm.card * (1 / 4) / (((h : ℝ) + 1) / 4) ^ 2 := by
    intro i
    have hdep : ∀ d : Fin n, Dep (fun x : s234_St n => s234b_patD r x d = i)
        {c | c = (r, d) ∨ c = (d, r)} := fun d x x' h => by
      change s234b_patD r x d = i ↔ s234b_patD r x' d = i
      unfold s234b_patD
      rw [h (r, d) (Or.inl rfl), h (d, r) (Or.inr rfl)]
    have h1 : ∀ d ∈ Dm, pr (1 / 2) (fun x : s234_St n => s234b_patD r x d = i) = 1 / 4 := by
      intro d hd
      rw [pr_congr fun x => (Prod.ext_iff : s234b_patD r x d = i ↔ _)]
      exact s230_pr_eq2 (fun h => hne d hd (Prod.mk.inj h).2) _ _
    refine s055_cheb hp hp1 Dm (fun d x => s234b_patD r x d = i) (by norm_num) h1 ?_
      (by positivity)
    intro d hd d' hd' hdd'
    rw [pr_and (hdep d) (hdep d'), h1 d hd, h1 d' hd']
    · norm_num
    · rw [Set.disjoint_left]
      rintro c (rfl | rfl) (h | h)
      · exact hdd' (Prod.mk.inj h).2
      · exact hne d' hd' (Prod.mk.inj h).1.symm
      · exact hne d hd (Prod.mk.inj h).1
      · exact hdd' (Prod.mk.inj h).1
  -- one `E`-class
  have chebE : ∀ j : Bool, pr (1 / 2) (fun x : s234_St n => ((h : ℝ) + 1) / 2 ≤
      |((E.filter fun e => x (e, r) = j).card : ℝ) - E.card * (1 / 2)|) ≤
      E.card * (1 / 2) / (((h : ℝ) + 1) / 2) ^ 2 := by
    intro j
    refine s055_cheb hp hp1 E (fun e x => x (e, r) = j) (by norm_num)
      (fun e _ => s230_pr_eq _ _) ?_ (by positivity)
    intro e _ e' _ hee'
    rw [s230_pr_eq2 (fun h => hee' (Prod.mk.inj h).1)]
    norm_num
  have hsplit : ∀ x : s234_St n, ¬ s234b_Conc1 Dm E r h x →
      (∃ i ∈ (univ : Finset (Bool × Bool)), ((h : ℝ) + 1) / 4 ≤
        |((Dm.filter fun d => s234b_patD r x d = i).card : ℝ) - Dm.card * (1 / 4)|) ∨
      (∃ j ∈ (univ : Finset Bool), ((h : ℝ) + 1) / 2 ≤
        |((E.filter fun e => x (e, r) = j).card : ℝ) - E.card * (1 / 2)|) := by
    intro x hx
    unfold s234b_Conc1 at hx
    rw [not_and_or] at hx
    rcases hx with hx | hx
    · push Not at hx
      obtain ⟨i, hi⟩ := hx
      refine Or.inl ⟨i, mem_univ _, ?_⟩
      generalize (Dm.filter fun d => s234b_patD r x d = i).card = c at hi ⊢
      by_cases h1 : Dm.card ≤ 4 * c + h
      · have h2 := hi h1
        have h3 : (Dm.card : ℝ) + h + 1 ≤ 4 * c := by exact_mod_cast h2
        rw [le_abs]; left; linarith
      · have h3 : 4 * (c : ℝ) + h + 1 ≤ Dm.card := by
          push Not at h1; exact_mod_cast h1
        rw [le_abs]; right; linarith
    · push Not at hx
      obtain ⟨j, hj⟩ := hx
      refine Or.inr ⟨j, mem_univ _, ?_⟩
      generalize (E.filter fun e => x (e, r) = j).card = c at hj ⊢
      by_cases h1 : E.card ≤ 2 * c + h
      · have h2 := hj h1
        have h3 : (E.card : ℝ) + h + 1 ≤ 2 * c := by exact_mod_cast h2
        rw [le_abs]; left; linarith
      · have h3 : 2 * (c : ℝ) + h + 1 ≤ E.card := by
          push Not at h1; exact_mod_cast h1
        rw [le_abs]; right; linarith
  refine (pr_mono hp hp1 hsplit).trans ((pr_or_le hp hp1 _ _).trans ?_)
  have hD : pr (1 / 2) (fun x : s234_St n => ∃ i ∈ (univ : Finset (Bool × Bool)),
      ((h : ℝ) + 1) / 4 ≤
      |((Dm.filter fun d => s234b_patD r x d = i).card : ℝ) - Dm.card * (1 / 4)|) ≤
      16 * Dm.card / ((h : ℝ) + 1) ^ 2 := by
    refine (pr_exists_le hp hp1 _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => chebD i).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have : ((univ : Finset (Bool × Bool)).card : ℝ) = 4 := by simp [Finset.card_univ]
    rw [this]; field_simp; ring
  have hE : pr (1 / 2) (fun x : s234_St n => ∃ j ∈ (univ : Finset Bool), ((h : ℝ) + 1) / 2 ≤
      |((E.filter fun e => x (e, r) = j).card : ℝ) - E.card * (1 / 2)|) ≤
      4 * E.card / ((h : ℝ) + 1) ^ 2 := by
    refine (pr_exists_le hp hp1 _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => chebE j).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have : ((univ : Finset Bool).card : ℝ) = 2 := by simp
    rw [this]; field_simp; ring
  refine (add_le_add hD hE).trans (le_of_eq ?_)
  rw [add_div]

/-- Some point of `D⁻ ∪ E` misses some class `E_α`. -/
theorem s234b_pr_notN2a (hc : s234b_Cf Dm E r y) :
    pr (1 / 2) (fun x : s234_St n => ¬ s234b_N2a Dm E r x) ≤
      2 * ((Dm ∪ E).card : ℝ) * (3 / 4 : ℝ) ^ E.card := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hsplit : ∀ x : s234_St n, ¬ s234b_N2a Dm E r x →
      ∃ u ∈ Dm ∪ E, ∃ j ∈ (univ : Finset Bool), ∀ e ∈ E,
        ¬ (x (e, r) = j ∧ x (u, e) = true) := by
    intro x hx
    unfold s234b_N2a at hx
    push Not at hx
    obtain ⟨u, hu, j, hj⟩ := hx
    refine ⟨u, hu, j, mem_univ _, fun e he ⟨h1, h2⟩ => ?_⟩
    exact absurd h2 (by simpa using hj e he h1)
  refine (pr_mono hp hp1 hsplit).trans ((pr_exists_le hp hp1 _ _).trans ?_)
  have hone : ∀ u ∈ Dm ∪ E, ∀ j : Bool,
      pr (1 / 2) (fun x : s234_St n => ∀ e ∈ E, ¬ (x (e, r) = j ∧ x (u, e) = true)) =
        (3 / 4 : ℝ) ^ E.card := by
    intro u _ j
    rw [pr_forall_finset E _ (fun e => {c | c = (e, r) ∨ c = (u, e)})
      (fun e _ => (s230_dep_eq2 _ _ _ _).not)]
    · rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun e he => ?_
      have her : e ≠ r := fun h => hc.hrE (h ▸ he)
      have h1 := s230_pr_eq2 (a := ((e, r) : Fin n × Fin n)) (b := (u, e))
        (fun h => her (Prod.mk.inj h).2.symm) j true
      have h2 := pr_add_not (p := (1 / 2 : ℝ)) (fun x : s234_St n =>
        x (e, r) = j ∧ x (u, e) = true)
      linarith
    · intro e he e' he' hee'
      have her : e ≠ r := fun h => hc.hrE (h ▸ he)
      have her' : e' ≠ r := fun h => hc.hrE (h ▸ he')
      rw [Set.disjoint_left]
      rintro c (rfl | rfl) (h | h)
      · exact hee' (Prod.mk.inj h).1
      · exact her' (Prod.mk.inj h).2.symm
      · exact her (Prod.mk.inj h).2
      · exact hee' (Prod.mk.inj h).2
  have hu : ∀ u ∈ Dm ∪ E, pr (1 / 2) (fun x : s234_St n => ∃ j ∈ (univ : Finset Bool),
      ∀ e ∈ E, ¬ (x (e, r) = j ∧ x (u, e) = true)) ≤ 2 * (3 / 4 : ℝ) ^ E.card := by
    intro u hu
    refine (pr_exists_le hp hp1 _ _).trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl fun i _ => hone u hu i, Finset.sum_const]
    simp
  refine (Finset.sum_le_sum hu).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]; ring

end Modal.S234
