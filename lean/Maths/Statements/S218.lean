import Maths.Statements.S203
import Maths.Statements.S171.Defs

/-!
# S218 (monograph Proposition 12.3): the finite frame property, type by type

Fix `m` variables (here `Fin m`). The 0-type of a point under a valuation is the set of the
variables true at it; its `(d+1)`-type is the pair of its 0-type and the set of the `d`-types of
its successors (`s218Ty m d`, `s218tp`). `τ̂` (`s218hat`) has depth at most `d` and holds exactly
at the points of type `τ` (`s218_sat_hat`); the truth of a formula of depth at most `d` depends only
on the `d`-type (`s218_sat_of_tp`, across frames). `T_φ` (`s218TF`) is the set of the `d`-types at
whose points `φ` is false; `p_n(τ)` (`s218pn`) the probability that `𝒢_n` realises `τ`.
`𝒩` (`s218N`): realised by a frame of `𝒞_na`; `𝒵` (`s218Z`): realised by no frame of `𝒞`;
`𝒜` (`s218Aset`): realised by frames of `𝒞`, all absent.

**Statement and formal versions** (`0 < p ≤ 1`; frames of `𝒞` on `Fin k`):
* (a) `S218a`: for `φ` of depth `≤ d`, `φ ∈ ML^as` iff `p_n(τ) → 0` for every `τ ∈ T_φ`.
* (b) `S218b_Z`: `p_n(τ) → 0` for `τ ∈ 𝒵`; `S218b_N`: for `τ ∈ 𝒩`, `p_n(τ)` does **not** tend to
  `0` (the book: `limsup p_n(τ) > 0`, the same for a sequence in `[0,1]`).
* (c) `S218c`: `ML^as` and `Λ` contain the same formulae of depth `≤ d` in `m` variables iff
  `p_n(τ) → 0` for every `τ ∈ 𝒜_{d,m}`; `S218c_all`: `ML^as = Λ` (over every `Fin m`) iff this
  holds for all `d, m`.
* (d) `S218d_zero`, `S218d_pos`.

The `𝒵` part of (b) uses the finite frame property of `ML^r` and `ML^r ⊆ ML^as`, both proved in
S097 (`s097_ffp`, `s097_MLr_subset_MLas`), not assumed. The book's statement "`ML^as = Λ`" is read
as equality over the variables `Fin m` for every `m`.
-/

namespace Modal

open Modal.Random Finset Filter Topology Formula

/-! ## Types -/

/-- The `d`-types in `m` variables. -/
def s218Ty (m : ℕ) : ℕ → Type
  | 0 => Finset (Fin m)
  | d + 1 => Finset (Fin m) × Finset (s218Ty m d)

/-- Finiteness of the types. -/
@[instance_reducible] noncomputable def s218Fin (m : ℕ) : (d : ℕ) → Fintype (s218Ty m d)
  | 0 => inferInstanceAs (Fintype (Finset (Fin m)))
  | d + 1 => letI := s218Fin m d; inferInstanceAs (Fintype (Finset (Fin m) × Finset (s218Ty m d)))

noncomputable instance (m d : ℕ) : Fintype (s218Ty m d) := s218Fin m d

/-- The 0-type part of a type. -/
def s218c0 {m : ℕ} : (d : ℕ) → s218Ty m d → Finset (Fin m)
  | 0, c => c
  | _ + 1, τ => τ.1

/-- The two parts of a `(d+1)`-type. -/
def s218fst {m d : ℕ} (τ : s218Ty m (d + 1)) : Finset (Fin m) :=
  Prod.fst (β := Finset (s218Ty m d)) τ

def s218snd {m d : ℕ} (τ : s218Ty m (d + 1)) : Finset (s218Ty m d) :=
  Prod.snd (α := Finset (Fin m)) τ

lemma s218_ext {m d : ℕ} {τ σ : s218Ty m (d + 1)} :
    τ = σ ↔ s218fst τ = s218fst σ ∧ s218snd τ = s218snd σ := Prod.ext_iff

section types

variable {m : ℕ} {W : Type*} (R : W → W → Prop) (V : Fin m → Set W)

open Classical in
/-- The 0-type of a point. -/
noncomputable def s218t0 (u : W) : Finset (Fin m) := univ.filter fun i => u ∈ V i

open Classical in
/-- The `d`-type of a point. -/
noncomputable def s218tp : (d : ℕ) → W → s218Ty m d
  | 0, u => s218t0 V u
  | d + 1, u => ((s218t0 V u : Finset (Fin m)),
      (univ.filter fun τ => ∃ v, R u v ∧ s218tp d v = τ : Finset (s218Ty m d)))

variable {R V}

lemma s218_c0_tp (d : ℕ) (u : W) : s218c0 d (s218tp R V d u) = s218t0 V u := by
  cases d <;> rfl

lemma s218_mem_t0 {u : W} {i : Fin m} : i ∈ s218t0 V u ↔ u ∈ V i := by
  classical
  simp [s218t0]

lemma s218_fst_tp (d : ℕ) (u : W) : s218fst (s218tp R V (d + 1) u) = s218t0 V u := rfl

open Classical in
lemma s218_snd_tp (d : ℕ) (u : W) :
    s218snd (s218tp R V (d + 1) u) = univ.filter fun τ => ∃ v, R u v ∧ s218tp R V d v = τ := rfl

end types

/-! ## The formulae `τ̂` -/

section hat

variable {m : ℕ}

/-- `ĉ = ⋀_{i ∈ c} p_i ∧ ⋀_{i ∉ c} ¬p_i`. -/
noncomputable def s218hat0 (c : Finset (Fin m)) : Formula (Fin m) :=
  fAnd fun i => if i ∈ c then var i else neg (var i)

/-- `τ̂ = ĉ ∧ ⋀_{σ ∈ S} ◇σ̂ ∧ □⋁_{σ ∈ S} σ̂` for `τ = (c, S)`. -/
noncomputable def s218hat : (d : ℕ) → s218Ty m d → Formula (Fin m)
  | 0, c => s218hat0 c
  | d + 1, τ => bigAnd ([s218hat0 (s218fst τ)] ++
      (s218snd τ).toList.map (fun σ => dia (s218hat d σ)) ++
      [box (bigOr ((s218snd τ).toList.map (s218hat d)))])

variable {W : Type*} {R : W → W → Prop} {V : Fin m → Set W}

lemma s218_sat_hat0 (c : Finset (Fin m)) (u : W) :
    Sat R V (s218hat0 c) u ↔ s218t0 V u = c := by
  classical
  simp only [s218hat0, sat_fAnd]
  constructor
  · intro h
    ext i
    have := h i
    rw [s218_mem_t0]
    by_cases hi : i ∈ c
    · simp only [hi, ↓reduceIte, sat_var] at this; simp [hi, this]
    · simp only [hi, ↓reduceIte, sat_neg, sat_var] at this; simp [hi, this]
  · rintro rfl i
    by_cases hi : u ∈ V i
    · simp [s218_mem_t0, hi]
    · simp [s218_mem_t0, hi]

/-- **`τ̂` holds exactly at the points of type `τ`.** -/
lemma s218_sat_hat (d : ℕ) (τ : s218Ty m d) (u : W) :
    Sat R V (s218hat d τ) u ↔ s218tp R V d u = τ := by
  classical
  induction d generalizing u with
  | zero => exact s218_sat_hat0 τ u
  | succ d ih =>
    rw [s218_ext, s218_fst_tp, s218_snd_tp]
    simp only [s218hat, sat_bigAnd, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
      List.mem_map, Finset.mem_toList]
    constructor
    · intro H
      have h0 := H _ (Or.inl (Or.inl rfl))
      rw [s218_sat_hat0] at h0
      refine ⟨h0, ?_⟩
      ext σ
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨w, huw, rfl⟩
        have hb := H _ (Or.inr rfl)
        simp only [sat_box, sat_bigOr, List.mem_map, Finset.mem_toList] at hb
        obtain ⟨φ, ⟨b, hb', rfl⟩, hφ⟩ := hb w huw
        rw [ih] at hφ
        rwa [hφ]
      · intro hσ
        obtain ⟨w, huw, hw⟩ := H _ (Or.inl (Or.inr ⟨σ, hσ, rfl⟩))
        exact ⟨w, huw, (ih σ w).1 hw⟩
    · rintro ⟨hc, hS⟩ φ hφ
      rcases hφ with (rfl | ⟨σ, hσ, rfl⟩) | rfl
      · exact (s218_sat_hat0 _ u).2 hc
      · rw [← hS] at hσ
        simp only [mem_filter, mem_univ, true_and] at hσ
        obtain ⟨w, huw, hw⟩ := hσ
        exact ⟨w, huw, (ih σ w).2 hw⟩
      · simp only [sat_box, sat_bigOr, List.mem_map, Finset.mem_toList]
        intro w huw
        refine ⟨s218hat d (s218tp R V d w), ⟨s218tp R V d w, ?_, rfl⟩, (ih _ w).2 rfl⟩
        rw [← hS]
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨w, huw, rfl⟩

lemma s218_depth_bigAnd {α : Type*} {l : List (Formula α)} {k : ℕ}
    (h : ∀ φ ∈ l, φ.depth ≤ k) : (bigAnd l).depth ≤ k := by
  induction l with
  | nil => simp [Formula.bigAnd, Formula.top, Formula.depth]
  | cons a l ih =>
    simp only [Formula.bigAnd, Formula.depth, max_le_iff]
    exact ⟨h a List.mem_cons_self, ih fun φ hφ => h φ (List.mem_cons_of_mem _ hφ)⟩

lemma s218_depth_bigOr {α : Type*} {l : List (Formula α)} {k : ℕ}
    (h : ∀ φ ∈ l, φ.depth ≤ k) : (bigOr l).depth ≤ k := by
  induction l with
  | nil => simp [Formula.bigOr, Formula.depth]
  | cons a l ih =>
    simp only [Formula.bigOr, Formula.depth, max_le_iff]
    exact ⟨h a List.mem_cons_self, ih fun φ hφ => h φ (List.mem_cons_of_mem _ hφ)⟩

lemma s218_depth_hat0 (c : Finset (Fin m)) : (s218hat0 c).depth = 0 := by
  refine Nat.le_zero.1 (s218_depth_bigAnd fun φ hφ => ?_)
  simp only [List.mem_map, Finset.mem_toList, mem_univ, true_and] at hφ
  obtain ⟨i, rfl⟩ := hφ
  split_ifs <;> simp [Formula.depth]

/-- `τ̂` has depth at most `d`. -/
lemma s218_depth_hat (d : ℕ) (τ : s218Ty m d) : (s218hat d τ).depth ≤ d := by
  induction d with
  | zero => exact (s218_depth_hat0 τ).le
  | succ d ih =>
    refine s218_depth_bigAnd fun φ hφ => ?_
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, List.mem_map,
      Finset.mem_toList] at hφ
    rcases hφ with (rfl | ⟨σ, -, rfl⟩) | rfl
    · rw [s218_depth_hat0]; omega
    · simp only [Formula.depth]; have := ih σ; omega
    · simp only [Formula.depth]
      have : (bigOr ((s218snd τ).toList.map (s218hat d))).depth ≤ d :=
        s218_depth_bigOr fun φ hφ => by
          simp only [List.mem_map, Finset.mem_toList] at hφ
          obtain ⟨σ, -, rfl⟩ := hφ
          exact ih σ
      omega

/-- **The truth of a formula of depth `≤ d` depends only on the `d`-type** (in any two models). -/
lemma s218_sat_of_tp {W' : Type*} {R' : W' → W' → Prop} {V' : Fin m → Set W'}
    (φ : Formula (Fin m)) {d : ℕ} (hd : φ.depth ≤ d) {u : W} {u' : W'}
    (h : s218tp R V d u = s218tp R' V' d u') : Sat R V φ u ↔ Sat R' V' φ u' := by
  classical
  induction φ generalizing d u u' with
  | var i =>
    have := congrArg (s218c0 d) h
    rw [s218_c0_tp, s218_c0_tp] at this
    simp only [sat_var]
    rw [← s218_mem_t0, ← s218_mem_t0, this]
  | falsum => simp
  | neg θ ih => simp only [sat_neg, ih hd h]
  | conj θ χ ih1 ih2 | disj θ χ ih1 ih2 | imp θ χ ih1 ih2 =>
    simp only [Formula.depth, max_le_iff] at hd
    simp only [sat_conj, sat_disj, sat_imp, ih1 hd.1 h, ih2 hd.2 h]
  | box θ ih | dia θ ih =>
    simp only [Formula.depth] at hd
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rw [s218_ext, s218_snd_tp, s218_snd_tp] at h
    have hS := h.2
    have fwd : ∀ v, R u v → ∃ v', R' u' v' ∧ s218tp R V d' v = s218tp R' V' d' v' := by
      intro v huv
      have : s218tp R V d' v ∈ (univ.filter fun τ => ∃ v, R u v ∧ s218tp R V d' v = τ) := by
        simp only [mem_filter, mem_univ, true_and]; exact ⟨v, huv, rfl⟩
      rw [hS] at this
      simp only [mem_filter, mem_univ, true_and] at this
      obtain ⟨v', h1, h2⟩ := this
      exact ⟨v', h1, h2.symm⟩
    have bwd : ∀ v', R' u' v' → ∃ v, R u v ∧ s218tp R V d' v = s218tp R' V' d' v' := by
      intro v' huv
      have : s218tp R' V' d' v' ∈
          (univ.filter fun τ => ∃ v', R' u' v' ∧ s218tp R' V' d' v' = τ) := by
        simp only [mem_filter, mem_univ, true_and]; exact ⟨v', huv, rfl⟩
      rw [← hS] at this
      simp only [mem_filter, mem_univ, true_and] at this
      exact this
    have hd' : θ.depth ≤ d' := by omega
    first
    | (simp only [sat_box]
       constructor
       · intro H v' hv'
         obtain ⟨v, hv, he⟩ := bwd v' hv'
         exact (ih hd' he).1 (H v hv)
       · intro H v hv
         obtain ⟨v', hv', he⟩ := fwd v hv
         exact (ih hd' he).2 (H v' hv'))
    | (simp only [sat_dia]
       constructor
       · rintro ⟨v, hv, H⟩
         obtain ⟨v', hv', he⟩ := fwd v hv
         exact ⟨v', hv', (ih hd' he).1 H⟩
       · rintro ⟨v', hv', H⟩
         obtain ⟨v, hv, he⟩ := bwd v' hv'
         exact ⟨v, hv, (ih hd' he).2 H⟩)

end hat

/-! ## Realisation and the proposition -/

section prop

variable {m : ℕ} {p : ℝ}

/-- A frame realises `τ` if some point has the type `τ` under some valuation. -/
def s218Realises {W : Type*} (R : W → W → Prop) {d : ℕ} (τ : s218Ty m d) : Prop :=
  ∃ (V : Fin m → Set W) (u : W), s218tp R V d u = τ

/-- `p_n(τ)`. -/
noncomputable def s218pn (p : ℝ) {d : ℕ} (τ : s218Ty m d) (n : ℕ) : ℝ :=
  prob p (fun E : Config n => s218Realises (rel E) τ)

/-- `T_φ`: the `d`-types at whose points `φ` is false. -/
def s218TF (d : ℕ) (φ : Formula (Fin m)) : Set (s218Ty m d) :=
  {τ | ∃ (W : Type) (R : W → W → Prop) (V : Fin m → Set W) (u : W),
    s218tp R V d u = τ ∧ ¬ Sat R V φ u}

/-- Realised by a frame of `𝒞` (on some `Fin k`). -/
def s218InC (d : ℕ) (τ : s218Ty m d) : Prop :=
  ∃ (k : ℕ) (RF : Fin k → Fin k → Prop), (∃ x, IsCentral RF x) ∧ s218Realises RF τ

/-- `𝒩_{d,m}`: realised by a frame of `𝒞_na`. -/
def s218N (p : ℝ) (d : ℕ) : Set (s218Ty m d) :=
  {τ | ∃ (k : ℕ) (RF : Fin k → Fin k → Prop), (∃ x, IsCentral RF x) ∧ ¬ Absent p RF ∧
    s218Realises RF τ}

/-- `𝒵_{d,m}`: realised by no frame of `𝒞`. -/
def s218Z (d : ℕ) : Set (s218Ty m d) := {τ | ¬ s218InC d τ}

/-- `𝒜_{d,m}`: realised by frames of `𝒞`, all of them absent. -/
def s218Aset (p : ℝ) (d : ℕ) : Set (s218Ty m d) := {τ | s218InC d τ ∧ τ ∉ s218N p d}

/-- Where `τ` is realised, `φ` is refuted, for `τ ∈ T_φ`. -/
lemma s218_refutes_of_TF {d : ℕ} {φ : Formula (Fin m)} (hd : φ.depth ≤ d) {τ : s218Ty m d}
    (hτ : τ ∈ s218TF d φ) {W : Type*} {R : W → W → Prop} (h : s218Realises R τ) :
    ¬ ValidOn R φ := by
  obtain ⟨W', R', V', u', h1, h2⟩ := hτ
  obtain ⟨V, u, hu⟩ := h
  exact fun hv => h2 ((s218_sat_of_tp φ hd (hu.trans h1.symm)).1 (hv V u))

/-- A refuted formula has a type of `T_φ` realised. -/
lemma s218_TF_of_refutes {d : ℕ} {φ : Formula (Fin m)} {W : Type} {R : W → W → Prop}
    (h : ¬ ValidOn R φ) : ∃ τ ∈ s218TF d φ, s218Realises R τ := by
  simp only [ValidOn, not_forall] at h
  obtain ⟨V, u, hu⟩ := h
  exact ⟨s218tp R V d u, ⟨W, R, V, u, rfl, hu⟩, V, u, rfl⟩

lemma s218_pn_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {d : ℕ} (τ : s218Ty m d) (n : ℕ) :
    0 ≤ s218pn p τ n ∧ s218pn p τ n ≤ 1 := ⟨prob_nonneg hp0 hp1 _, prob_le_one hp0 hp1 _⟩

lemma s218_one_sub_Pn {α : Type*} (φ : Formula α) (n : ℕ) :
    1 - Pn p n φ = prob p (fun E : Config n => ¬ ValidOn (rel E) φ) := by
  have := prob_add_not (p := p) (fun E : Config n => ValidOn (rel E) φ)
  unfold Pn; linarith

lemma s218_mem_MLas_iff {α : Type*} (φ : Formula α) :
    φ ∈ MLas p α ↔ Tendsto (fun n => prob p (fun E : Config n => ¬ ValidOn (rel E) φ)) atTop
      (𝓝 0) := by
  have h1 : (fun n => prob p (fun E : Config n => ¬ ValidOn (rel E) φ)) =
      fun n => 1 - Pn p n φ := funext fun n => (s218_one_sub_Pn φ n).symm
  rw [h1]
  constructor
  · intro h
    have h' : Tendsto (fun n => Pn p n φ) atTop (𝓝 1) := h
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h'
  · intro h
    show Tendsto (fun n => Pn p n φ) atTop (𝓝 1)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h

/-- **S218(a)**: for `φ` of depth at most `d`, `φ ∈ ML^as` iff `p_n(τ) → 0` for every `τ ∈ T_φ`. -/
theorem S218a (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {d : ℕ} (φ : Formula (Fin m)) (hd : φ.depth ≤ d) :
    φ ∈ MLas p (Fin m) ↔ ∀ τ ∈ s218TF d φ, Tendsto (s218pn p τ) atTop (𝓝 0) := by
  classical
  rw [s218_mem_MLas_iff]
  constructor
  · intro h τ hτ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun n => prob_nonneg hp0 hp1 _) fun n => prob_mono hp0 hp1 fun E hE => ?_
    exact s218_refutes_of_TF hd hτ hE
  · intro h
    set T : Finset (s218Ty m d) := univ.filter (· ∈ s218TF d φ)
    have hsum : Tendsto (fun n => ∑ τ ∈ T, s218pn p τ n) atTop (𝓝 0) := by
      have := tendsto_finsetSum T fun τ hτ => h τ (by simpa [T] using hτ)
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun n => prob_nonneg hp0 hp1 _) fun n => ?_
    refine (prob_mono hp0 hp1 fun E hE => ?_).trans (prob_exists_le hp0 hp1 T _)
    obtain ⟨τ, hτ, hr⟩ := s218_TF_of_refutes (d := d) hE
    exact ⟨τ, by simpa [T] using hτ, hr⟩

/-- `p_n(τ) = Pr(𝒢_n ⊭ ¬τ̂)`. -/
lemma s218_pn_eq {d : ℕ} (τ : s218Ty m d) (n : ℕ) :
    s218pn p τ n = prob p (fun E : Config n => ¬ ValidOn (rel E) (neg (s218hat d τ))) := by
  unfold s218pn
  congr 1
  funext E
  simp only [s218Realises, ValidOn, sat_neg, not_forall, not_not, s218_sat_hat]

/-- A frame realises `τ` iff it refutes `¬τ̂`. -/
lemma s218_realises_iff {W : Type*} {R : W → W → Prop} {d : ℕ} (τ : s218Ty m d) :
    s218Realises R τ ↔ ¬ ValidOn R (neg (s218hat d τ)) := by
  simp only [s218Realises, ValidOn, sat_neg, not_forall, not_not, s218_sat_hat]

/-- `p_n(τ) → 0` iff `¬τ̂ ∈ ML^as`. -/
lemma s218_tendsto_iff {d : ℕ} (τ : s218Ty m d) :
    Tendsto (s218pn p τ) atTop (𝓝 0) ↔ neg (s218hat d τ) ∈ MLas p (Fin m) := by
  rw [s218_mem_MLas_iff]
  have : s218pn p τ = fun n => prob p (fun E : Config n =>
      ¬ ValidOn (rel E) (neg (s218hat d τ))) := funext (s218_pn_eq τ)
  rw [this]

/-- **S218(b)**, first part: `p_n(τ) → 0` for `τ ∈ 𝒵` (`0 < p ≤ 1`). -/
theorem S218b_Z (hp0 : 0 < p) (hp1 : p ≤ 1) {d : ℕ} {τ : s218Ty m d} (hτ : τ ∈ s218Z d) :
    Tendsto (s218pn p τ) atTop (𝓝 0) := by
  rw [s218_tendsto_iff]
  refine s097_MLr_subset_MLas hp0 hp1 (s097_ffp.2 fun k RF hc => ?_)
  by_contra hnv
  exact hτ ⟨k, RF, hc, (s218_realises_iff τ).2 hnv⟩

/-- A frame that maps onto a frame realising `τ` realises `τ`. -/
lemma s218_realises_of_mapsOnto {W F : Type*} {R : W → W → Prop} {RF : F → F → Prop}
    (h : MapsOnto R RF) {d : ℕ} {τ : s218Ty m d} (hτ : s218Realises RF τ) : s218Realises R τ := by
  rw [s218_realises_iff] at hτ ⊢
  exact fun hv => hτ (ValidOn.of_mapsOnto h hv)

/-- **S218(b)**, second part: for `τ ∈ 𝒩`, `p_n(τ)` does not tend to `0`. -/
theorem S218b_N (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {d : ℕ} {τ : s218Ty m d} (hτ : τ ∈ s218N p d) :
    ¬ Tendsto (s218pn p τ) atTop (𝓝 0) := by
  obtain ⟨k, RF, -, hna, hr⟩ := hτ
  intro h
  refine hna (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => prob_nonneg hp0 hp1 _) fun n => prob_mono hp0 hp1 fun E hE => ?_)
  exact s218_realises_of_mapsOnto hE hr

/-- `¬τ̂ ∈ Λ` when `τ ∉ 𝒩`. -/
lemma s218_neg_hat_mem_Lam {d : ℕ} {τ : s218Ty m d} (hτ : τ ∉ s218N p d) :
    neg (s218hat d τ) ∈ s203Lam p (Fin m) := by
  intro k RF hc hna
  by_contra hnv
  exact hτ ⟨k, RF, hc, hna, (s218_realises_iff τ).2 hnv⟩

/-- **S218(c)**: `ML^as` and `Λ` agree on the formulae of depth at most `d` in `m` variables iff
`p_n(τ) → 0` for every `τ ∈ 𝒜_{d,m}` (`0 < p ≤ 1`). -/
theorem S218c (hp0 : 0 < p) (hp1 : p ≤ 1) (d : ℕ) :
    (∀ φ : Formula (Fin m), φ.depth ≤ d → (φ ∈ MLas p (Fin m) ↔ φ ∈ s203Lam p (Fin m))) ↔
      ∀ τ ∈ s218Aset (m := m) p d, Tendsto (s218pn p τ) atTop (𝓝 0) := by
  constructor
  · intro h τ hτ
    by_contra hnot
    have hΛ := s218_neg_hat_mem_Lam hτ.2
    have hd : (neg (s218hat d τ)).depth ≤ d := by
      simp only [Formula.depth]; exact s218_depth_hat d τ
    exact hnot ((s218_tendsto_iff τ).2 ((h _ hd).2 hΛ))
  · intro h φ hd
    refine ⟨fun hφ k RF hc hna => validOn_of_not_absent hp0.le hp1 hna hφ, fun hφ => ?_⟩
    refine (S218a hp0.le hp1 φ hd).2 fun τ hτ => ?_
    by_cases hC : s218InC d τ
    · by_cases hN : τ ∈ s218N p d
      · exfalso
        obtain ⟨k, RF, hc, hna, hr⟩ := hN
        exact s218_refutes_of_TF hd hτ hr (hφ k RF hc hna)
      · exact h τ ⟨hC, hN⟩
    · exact S218b_Z hp0 hp1 hC

/-- **S218(c)**, last sentence: `ML^as = Λ` (over the variables `Fin m`, for every `m`) iff
`p_n(τ) → 0` for every `τ ∈ 𝒜_{d,m}`, for all `d` and `m`. -/
theorem S218c_all (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∀ m, MLas p (Fin m) = s203Lam p (Fin m)) ↔
      ∀ (m d : ℕ), ∀ τ ∈ s218Aset (m := m) p d, Tendsto (s218pn p τ) atTop (𝓝 0) := by
  constructor
  · intro h m d
    exact (S218c hp0 hp1 d).1 fun φ _ => by rw [h m]
  · intro h m
    ext φ
    exact (S218c hp0 hp1 φ.depth).2 (h m φ.depth) φ le_rfl

/-- **S218(d)**, first part: for `τ ∈ 𝒜` with `p_n(τ) → 0`, `¬τ̂ ∈ ML^as`, `¬τ̂ ∈ Λ`, and
`¬τ̂ ∉ ML^r`. -/
theorem S218d_zero {d : ℕ} {τ : s218Ty m d} (hτ : τ ∈ s218Aset p d)
    (h : Tendsto (s218pn p τ) atTop (𝓝 0)) :
    neg (s218hat d τ) ∈ MLas p (Fin m) ∧ neg (s218hat d τ) ∈ s203Lam p (Fin m) ∧
      neg (s218hat d τ) ∉ MLr (Fin m) := by
  refine ⟨(s218_tendsto_iff τ).1 h, s218_neg_hat_mem_Lam hτ.2, fun hr => ?_⟩
  obtain ⟨k, RF, ⟨x, hx⟩, hrl⟩ := hτ.1
  exact (s218_realises_iff τ).1 hrl (validOn_MLr hx hr)

/-- **S218(d)**, second part: for `τ ∈ 𝒜` with `p_n(τ) ↛ 0`, `¬τ̂ ∈ Λ \ ML^as`. -/
theorem S218d_pos {d : ℕ} {τ : s218Ty m d} (hτ : τ ∈ s218Aset p d)
    (h : ¬ Tendsto (s218pn p τ) atTop (𝓝 0)) :
    neg (s218hat d τ) ∈ s203Lam p (Fin m) ∧ neg (s218hat d τ) ∉ MLas p (Fin m) :=
  ⟨s218_neg_hat_mem_Lam hτ.2, fun hm => h ((s218_tendsto_iff τ).2 hm)⟩

end prop

end Modal
