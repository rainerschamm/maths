import Maths.Random.S212Frame
import Maths.Random.Model

/-!
# S212, Lemma 2: the clusters of a configuration are an `ℱ_x`-partition

States `x : Fin n × Fin n → Bool` (`x (u, v)`: the arrow `u → v`). A configuration is a set `S`
and two points `x₀ ≠ r` outside `S` (the book's triple `σ = (S, x₀, r)`). With
`S₁ = {s ∈ S : s → x₀}`, `S₀ = S \ S₁`, and for a point `v` outside `S ∪ {x₀, r}` (`Out`):
`c(v)`: `x₀ → v`; `a(v)`: `v → x₀`; `b(v)`: `v → r`; `h₁(v)`, `h₀(v)`: an arrow into `S₁`,
`S₀`; `e(v)`: an arrow from `S` to `v`. The book's small sets (`smallIdx`):

* `Q_{ab}`: `c = 0`, no arrow into `S`, `a(v) = a`, `b(v) = b`;
* `U_{ab}`: `c = 0`, `e = 0`, an arrow into `S`, `a(v) = a`, `b(v) = b`.

`miss v j`: `v` has no arrow into the small set `j`. A point outside that is in no small set is
*big*, with index `(a(v), b(v), β(v), m(v))` (`clu`).

* `Dev`: the book's `D_σ` (`A_S`, `R`, `X`, `B`);
* `Hev`: the book's `H_σ`: (p), (s), (h0), (h1) (three parts), (h2), (h3).

**Lemma 2** (`lemma2`): on `D_σ ∩ H_σ` the cluster map `clu` is a surjective p-morphism onto
`ℱ_x`, so `𝒢 ↠ ℱ_x`.
-/

namespace Modal.S212

open Finset Pt

variable {n : ℕ}

/-- States. -/
abbrev St (n : ℕ) := Fin n × Fin n → Bool

section defs

variable (S : Finset (Fin n)) (x0 r : Fin n) (x : St n)

/-- The points outside `S ∪ {x₀, r}`. -/
def Out (v : Fin n) : Prop := v ∉ S ∧ v ≠ x0 ∧ v ≠ r

/-- An arrow into `S₁`. -/
def H1 (v : Fin n) : Prop := ∃ s ∈ S, x (s, x0) = true ∧ x (v, s) = true

/-- An arrow into `S₀`. -/
def H0 (v : Fin n) : Prop := ∃ s ∈ S, x (s, x0) = false ∧ x (v, s) = true

/-- An arrow from `S`. -/
def Ein (v : Fin n) : Prop := ∃ s ∈ S, x (s, v) = true

open Classical in
/-- The small set of a point, if any. -/
noncomputable def smallIdx (v : Fin n) : Option Sm :=
  if Out S x0 r v ∧ x (x0, v) = false then
    (if ¬ H1 S x0 x v ∧ ¬ H0 S x0 x v then some (false, x (v, x0), x (v, r))
    else if ¬ Ein S x v then some (true, x (v, x0), x (v, r)) else none)
  else none

/-- `w` has no arrow into the small set `j`. -/
def miss (w : Fin n) (j : Sm) : Prop := ∀ v, smallIdx S x0 r x v = some j → x (w, v) = false

open Classical in
/-- `m(v)`. -/
noncomputable def mOpt (v : Fin n) : Option Sm :=
  if h : ∃ j, miss S x0 r x v j then some h.choose else none

open Classical in
/-- The big index `β, m` of a point. -/
noncomputable def kind (v : Fin n) : Kd :=
  if H1 S x0 x v ∧ H0 S x0 x v then Kd.b11 (mOpt S x0 r x v)
  else if H1 S x0 x v then Kd.b10 else Kd.b01

open Classical in
/-- The cluster map. -/
noncomputable def clu (v : Fin n) : Pt :=
  if v = x0 then Pt.x0 else if v = r then Pt.r
  else if v ∈ S then (if x (v, x0) = true then Pt.s1 else Pt.s0)
  else match smallIdx S x0 r x v with
    | some j => Pt.sm j
    | none => Pt.bg (x (v, x0)) (x (v, r)) (kind S x0 r x v)

/-- The book's `D_σ`. -/
def Dev : Prop :=
  (∀ s ∈ S, ∀ s' ∈ S, x (s, s') = false) ∧
  (∀ s ∈ S, x (r, s) = false ∧ x (s, r) = false) ∧
  x (x0, r) = true ∧
  (∀ v, v ∉ S → v ≠ r → x (x0, v) = true → ∃ s ∈ S, x (v, s) = true)

/-- The book's `H_σ`. -/
def Hev : Prop :=
  -- (p)
  (x (x0, x0) = false ∧ x (r, r) = false ∧ x (r, x0) = false) ∧
  -- (s)
  ((∃ s ∈ S, x (s, x0) = true ∧ x (x0, s) = true) ∧
    ∃ s ∈ S, x (s, x0) = false ∧ x (x0, s) = true) ∧
  -- (h0)
  (∀ v a b, smallIdx S x0 r x v = some (true, a, b) → H1 S x0 x v ∧ H0 S x0 x v) ∧
  -- (h1)
  (∀ v, Out S x0 r v → smallIdx S x0 r x v = none →
    ∀ j j', miss S x0 r x v j → miss S x0 r x v j' → j = j') ∧
  (∀ v, Out S x0 r v → smallIdx S x0 r x v = none →
    ¬ (H1 S x0 x v ∧ H0 S x0 x v) → ∀ j, ¬ miss S x0 r x v j) ∧
  (∀ w, (w = r ∨ smallIdx S x0 r x w ≠ none) → ∀ j, ¬ miss S x0 r x w j) ∧
  -- (h2)
  (∀ w a b κ, ∃ v, clu S x0 r x v = Pt.bg a b κ ∧ x (w, v) = true) ∧
  -- (h3)
  (∀ s ∈ S, ∀ a b, ¬ miss S x0 r x s (false, a, b))

end defs

variable {S : Finset (Fin n)} {x0 r : Fin n} {x : St n}

lemma smallIdx_out {v : Fin n} {j : Sm} (h : smallIdx S x0 r x v = some j) :
    Out S x0 r v ∧ x (x0, v) = false := by
  unfold smallIdx at h
  split_ifs at h with h1 <;> first | exact h1 | exact absurd h (by simp)

lemma smallIdx_spec {v : Fin n} {j : Sm} (h : smallIdx S x0 r x v = some j) :
    j.2.1 = x (v, x0) ∧ j.2.2 = x (v, r) ∧
      (j.1 = false → ¬ H1 S x0 x v ∧ ¬ H0 S x0 x v) ∧ (j.1 = true → ¬ Ein S x v) := by
  unfold smallIdx at h
  split_ifs at h with h1 h2 h3
  · cases h; exact ⟨rfl, rfl, fun _ => h2, fun h => by simp at h⟩
  · cases h; exact ⟨rfl, rfl, fun h => by simp at h, fun _ => h3⟩

lemma smallIdx_none {v : Fin n} (hO : Out S x0 r v) (h : smallIdx S x0 r x v = none) :
    x (x0, v) = true ∨ ((H1 S x0 x v ∨ H0 S x0 x v) ∧ Ein S x v) := by
  unfold smallIdx at h
  by_cases hc : x (x0, v) = true
  · exact Or.inl hc
  · have hc' : x (x0, v) = false := by simpa using hc
    rw [if_pos ⟨hO, hc'⟩] at h
    split_ifs at h with h1 h2
    right
    refine ⟨?_, by simpa using h2⟩
    by_contra h3; push Not at h3; exact h1 ⟨h3.1, h3.2⟩

/-- An arrow from a point of `S` splits by `S₁`/`S₀`. -/
lemma arrow_S {v s : Fin n} (hs : s ∈ S) (h : x (v, s) = true) :
    H1 S x0 x v ∨ H0 S x0 x v := by
  cases hx : x (s, x0)
  · exact Or.inr ⟨s, hs, hx, h⟩
  · exact Or.inl ⟨s, hs, hx, h⟩

section lemma2

/-- The hypotheses of Lemma 2. -/
structure Good (S : Finset (Fin n)) (x0 r : Fin n) (x : St n) : Prop where
  hS0 : x0 ∉ S
  hSr : r ∉ S
  hxr : x0 ≠ r
  hD : Dev S x0 r x
  hH : Hev S x0 r x

variable (G : Good S x0 r x)
include G

omit G in
lemma clu_x0 : clu S x0 r x x0 = Pt.x0 := by simp [clu]

lemma clu_r : clu S x0 r x r = Pt.r := by simp [clu, Ne.symm G.hxr]

lemma clu_S {s : Fin n} (hs : s ∈ S) :
    clu S x0 r x s = if x (s, x0) = true then Pt.s1 else Pt.s0 := by
  have h1 : s ≠ x0 := fun h => G.hS0 (h ▸ hs)
  have h2 : s ≠ r := fun h => G.hSr (h ▸ hs)
  simp [clu, h1, h2, hs]

omit G in
lemma clu_out {v : Fin n} (hv : Out S x0 r v) :
    clu S x0 r x v = match smallIdx S x0 r x v with
      | some j => Pt.sm j
      | none => Pt.bg (x (v, x0)) (x (v, r)) (kind S x0 r x v) := by
  obtain ⟨h1, h2, h3⟩ := hv
  simp [clu, h1, h2, h3]

omit G in
lemma out_cases (v : Fin n) : v = x0 ∨ v = r ∨ v ∈ S ∨ Out S x0 r v := by
  by_cases h1 : v = x0
  · exact Or.inl h1
  by_cases h2 : v = r
  · exact Or.inr (Or.inl h2)
  by_cases h3 : v ∈ S
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr ⟨h3, h1, h2⟩))

/-- A big point has an arrow into `S`. -/
lemma big_h {v : Fin n} (hv : Out S x0 r v) (h : smallIdx S x0 r x v = none) :
    H1 S x0 x v ∨ H0 S x0 x v := by
  rcases smallIdx_none hv h with hc | ⟨h', -⟩
  · obtain ⟨s, hs, hvs⟩ := G.hD.2.2.2 v hv.1 hv.2.2 hc
    exact arrow_S hs hvs
  · exact h'

lemma kind_h1 {v : Fin n} (hv : Out S x0 r v) (h : smallIdx S x0 r x v = none) :
    (kind S x0 r x v).h1 = true ↔ H1 S x0 x v := by
  have hb := big_h G hv h
  unfold kind
  split_ifs with h1 h2 <;> simp_all [Kd.h1]

lemma kind_h0 {v : Fin n} (hv : Out S x0 r v) (h : smallIdx S x0 r x v = none) :
    (kind S x0 r x v).h0 = true ↔ H0 S x0 x v := by
  have hb := big_h G hv h
  unfold kind
  split_ifs with h1 h2 <;> simp_all [Kd.h0]

omit G in
lemma mOpt_some {v : Fin n} {j : Sm} (h : mOpt S x0 r x v = some j) : miss S x0 r x v j := by
  unfold mOpt at h
  split_ifs at h with h1
  cases h
  exact h1.choose_spec

/-- The missed set of a big point: `v` misses `j` iff `κ.miss = some j`. -/
lemma kind_miss {v : Fin n} (hv : Out S x0 r v) (h : smallIdx S x0 r x v = none) (j : Sm) :
    miss S x0 r x v j ↔ (kind S x0 r x v).miss = some j := by
  obtain ⟨-, -, -, hh1a, hh1b, -⟩ := G.hH
  unfold kind
  split_ifs with h1 h2
  · simp only [Kd.miss]
    constructor
    · intro hm
      have hex : ∃ j, miss S x0 r x v j := ⟨j, hm⟩
      have : mOpt S x0 r x v = some hex.choose := by simp [mOpt, hex]
      rw [this, hh1a v hv h _ _ hex.choose_spec hm]
    · exact mOpt_some
  · simp only [Kd.miss, reduceCtorEq, iff_false]
    exact hh1b v hv h h1 j
  · simp only [Kd.miss, reduceCtorEq, iff_false]
    exact hh1b v hv h h1 j

omit G in
lemma not_miss_iff (w : Fin n) (j : Sm) :
    ¬ miss S x0 r x w j ↔ ∃ v, smallIdx S x0 r x v = some j ∧ x (w, v) = true := by
  simp [miss]

lemma clu_view (u : Fin n) :
    (u = x0 ∧ clu S x0 r x u = Pt.x0) ∨ (u = r ∧ clu S x0 r x u = Pt.r) ∨
    (u ∈ S ∧ x (u, x0) = true ∧ clu S x0 r x u = Pt.s1) ∨
    (u ∈ S ∧ x (u, x0) = false ∧ clu S x0 r x u = Pt.s0) ∨
    (∃ j, Out S x0 r u ∧ smallIdx S x0 r x u = some j ∧ clu S x0 r x u = Pt.sm j) ∨
    (Out S x0 r u ∧ smallIdx S x0 r x u = none ∧
      clu S x0 r x u = Pt.bg (x (u, x0)) (x (u, r)) (kind S x0 r x u)) := by
  rcases out_cases (S := S) (x0 := x0) (r := r) u with rfl | rfl | hu | hu
  · exact Or.inl ⟨rfl, clu_x0⟩
  · exact Or.inr (Or.inl ⟨rfl, clu_r G⟩)
  · have := clu_S G hu
    cases h : x (u, x0)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hu, rfl, by simpa [h] using this⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨hu, rfl, by simpa [h] using this⟩))
  · have := clu_out (x := x) hu
    rcases Option.eq_none_or_eq_some (smallIdx S x0 r x u) with h | ⟨j, h⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hu, h, by simpa [h] using this⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hu, h, by simpa [h] using this⟩))))

/-- **Forth.** -/
lemma forth (u v : Fin n) (huv : x (u, v) = true) : Fx (clu S x0 r x u) (clu S x0 r x v) := by
  have V := clu_view G
  obtain ⟨hA, hR, hX, hB⟩ := G.hD
  obtain ⟨⟨hp1, hp2, hp3⟩, -⟩ := G.hH
  rcases V u with ⟨hu0, hu⟩ | ⟨hu0, hu⟩ | ⟨huS, hu1, hu⟩ | ⟨huS, hu1, hu⟩ | ⟨j, huO, hj, hu⟩ |
    ⟨huO, hj, hu⟩ <;>
  rcases V v with ⟨hv0, hv⟩ | ⟨hv0, hv⟩ | ⟨hvS, hv1, hv⟩ | ⟨hvS, hv1, hv⟩ | ⟨j', hvO, hj', hv⟩ |
    ⟨hvO, hj', hv⟩ <;>
  rw [hu, hv] <;> simp only [Fx, arr] <;> try subst hu0 <;> try subst hv0
  all_goals first
    | (simp_all; done)
    | (have := (smallIdx_out hj').2; simp_all; done)
    | (rw [Bool.not_eq_true']; by_contra h; simp only [Bool.not_eq_false] at h
       exact (smallIdx_spec hj').2.2.2 h ⟨u, huS, huv⟩)
    | (rw [(smallIdx_spec hj).1]; exact huv)
    | (rw [(smallIdx_spec hj).2.1]; exact huv)
    | (by_contra h; simp only [Bool.not_eq_true] at h
       obtain ⟨h1, h2⟩ := (smallIdx_spec hj).2.2.1 h
       exact (arrow_S hvS huv).elim h1 h2)
    | exact (kind_h1 G huO hj).2 ⟨v, hvS, hv1, huv⟩
    | exact (kind_h0 G huO hj).2 ⟨v, hvS, hv1, huv⟩
    | (simp only [ne_eq, decide_eq_true_eq]; intro h
       have := ((kind_miss G huO hj j').2 h) v hj'; simp_all)
    | (rw [(smallIdx_spec hj).1, ← hv0]; exact huv)
    | (rw [(smallIdx_spec hj).2.1, ← hv0]; exact huv)

/-- **Back.** -/
lemma back (u : Fin n) (t : Pt) (ht : Fx (clu S x0 r x u) t) :
    ∃ v, x (u, v) = true ∧ clu S x0 r x v = t := by
  have V := clu_view G
  have cx0 : clu S x0 r x x0 = Pt.x0 := clu_x0
  have cr : clu S x0 r x r = Pt.r := clu_r G
  have cS := fun s (hs : s ∈ S) => clu_S G hs
  obtain ⟨hA, hR, hX, hB⟩ := G.hD
  obtain ⟨-, ⟨⟨s1', hs1, hs1x, hxs1⟩, ⟨s0', hs0, hs0x, hxs0⟩⟩, hh0, -, -, hh1c, hh2, hh3⟩ := G.hH
  have hsm : ∀ w j, (w = r ∨ smallIdx S x0 r x w ≠ none) →
      ∃ v, x (w, v) = true ∧ clu S x0 r x v = Pt.sm j := by
    intro w j hw
    obtain ⟨v, hv, hwv⟩ := (not_miss_iff w j).1 (hh1c w hw j)
    refine ⟨v, hwv, ?_⟩
    rw [clu_out (smallIdx_out hv).1, hv]
  have h1s : ∀ w, H1 S x0 x w → ∃ v, x (w, v) = true ∧ clu S x0 r x v = Pt.s1 := by
    rintro w ⟨s, hs, hsx, hws⟩
    exact ⟨s, hws, by rw [cS s hs, if_pos hsx]⟩
  have h0s : ∀ w, H0 S x0 x w → ∃ v, x (w, v) = true ∧ clu S x0 r x v = Pt.s0 := by
    rintro w ⟨s, hs, hsx, hws⟩
    exact ⟨s, hws, by rw [cS s hs, hsx]; rfl⟩
  rcases t with _ | _ | _ | _ | j | ⟨a, b, κ⟩
  · refine ⟨x0, ?_, cx0⟩
    rcases V u with ⟨hu0, hu⟩ | ⟨hu0, hu⟩ | ⟨huS, hu1, hu⟩ | ⟨huS, hu1, hu⟩ | ⟨j, huO, hj, hu⟩ |
      ⟨huO, hj, hu⟩ <;> rw [hu] at ht <;> simp [Fx, arr] at ht
    · exact hu1
    · rw [← (smallIdx_spec hj).1]; exact ht
    · exact ht
  · refine ⟨r, ?_, cr⟩
    rcases V u with ⟨hu0, hu⟩ | ⟨hu0, hu⟩ | ⟨huS, hu1, hu⟩ | ⟨huS, hu1, hu⟩ | ⟨j, huO, hj, hu⟩ |
      ⟨huO, hj, hu⟩ <;> rw [hu] at ht <;> simp [Fx, arr] at ht
    · rw [hu0]; exact hX
    · rw [← (smallIdx_spec hj).2.1]; exact ht
    · exact ht
  · rcases V u with ⟨hu0, hu⟩ | ⟨hu0, hu⟩ | ⟨huS, hu1, hu⟩ | ⟨huS, hu1, hu⟩ | ⟨j, huO, hj, hu⟩ |
      ⟨huO, hj, hu⟩ <;> rw [hu] at ht <;> simp [Fx, arr] at ht
    · rw [hu0]; exact ⟨s1', hxs1, by rw [cS s1' hs1, if_pos hs1x]⟩
    · obtain ⟨a, b, c⟩ := j
      simp only at ht; subst ht
      exact h1s u (hh0 u b c hj).1
    · exact h1s u ((kind_h1 G huO hj).1 ht)
  · rcases V u with ⟨hu0, hu⟩ | ⟨hu0, hu⟩ | ⟨huS, hu1, hu⟩ | ⟨huS, hu1, hu⟩ | ⟨j, huO, hj, hu⟩ |
      ⟨huO, hj, hu⟩ <;> rw [hu] at ht <;> simp [Fx, arr] at ht
    · rw [hu0]; exact ⟨s0', hxs0, by rw [cS s0' hs0, hs0x]; rfl⟩
    · obtain ⟨a, b, c⟩ := j
      simp only at ht; subst ht
      exact h0s u (hh0 u b c hj).2
    · exact h0s u ((kind_h0 G huO hj).1 ht)
  · rcases V u with ⟨hu0, hu⟩ | ⟨hu0, hu⟩ | ⟨huS, hu1, hu⟩ | ⟨huS, hu1, hu⟩ | ⟨j', huO, hj', hu⟩ |
      ⟨huO, hj', hu⟩ <;> rw [hu] at ht <;> simp [Fx, arr] at ht
    · exact hsm u j (Or.inl hu0)
    · obtain ⟨c, a, b⟩ := j
      simp only at ht; subst ht
      obtain ⟨v, hv, hwv⟩ := (not_miss_iff u _).1 (hh3 u huS a b)
      exact ⟨v, hwv, by rw [clu_out (smallIdx_out hv).1, hv]⟩
    · obtain ⟨c, a, b⟩ := j
      simp only at ht; subst ht
      obtain ⟨v, hv, hwv⟩ := (not_miss_iff u _).1 (hh3 u huS a b)
      exact ⟨v, hwv, by rw [clu_out (smallIdx_out hv).1, hv]⟩
    · exact hsm u j (Or.inr (by rw [hj']; simp))
    · obtain ⟨v, hv, hwv⟩ := (not_miss_iff u j).1 (fun h => ht ((kind_miss G huO hj' j).1 h))
      exact ⟨v, hwv, by rw [clu_out (smallIdx_out hv).1, hv]⟩
  · obtain ⟨v, hv, huv⟩ := hh2 u a b κ
    exact ⟨v, huv, hv⟩

/-- Surjectivity. -/
lemma clu_surj : Function.Surjective (clu S x0 r x) := by
  intro t
  obtain ⟨-, ⟨⟨s1', hs1, hs1x, -⟩, ⟨s0', hs0, hs0x, -⟩⟩, -, -, -, hh1c, hh2, -⟩ := G.hH
  rcases t with _ | _ | _ | _ | j | ⟨a, b, κ⟩
  · exact ⟨x0, clu_x0⟩
  · exact ⟨r, clu_r G⟩
  · exact ⟨s1', by rw [clu_S G hs1, if_pos hs1x]⟩
  · exact ⟨s0', by rw [clu_S G hs0, hs0x]; rfl⟩
  · obtain ⟨v, hv, -⟩ := (not_miss_iff r j).1 (hh1c r (Or.inl rfl) j)
    exact ⟨v, by rw [clu_out (smallIdx_out hv).1, hv]⟩
  · obtain ⟨v, hv, -⟩ := hh2 x0 a b κ
    exact ⟨v, hv⟩

/-- **Lemma 2**: on `D_σ ∩ H_σ`, the random frame maps onto `ℱ_x`. -/
theorem lemma2 : MapsOnto (fun u v => x (u, v) = true) Fx :=
  ⟨clu S x0 r x, clu_surj G, ⟨fun u v h => forth G u v h, fun u t h => back G u t h⟩⟩

end lemma2

end Modal.S212
