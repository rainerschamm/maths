import Maths.Random.S123First
import Maths.Statements.S137

/-!
# S138, part 1: configurations of a core, a set `T` and its leaf `V`

The setting of Theorem 138 (book: appendix A1). A configuration is a tuple
`ω : Fin 5 → Finset (Fin n)` of pairwise disjoint sets (`s062Cfg`): the three *core* sets
`ω 0, ω 1, ω 2`, the set `T = ω 3` and the leaf `V = ω 4`. A list of five *forbidden pairs*
`P : Fin 5 → Fin 5 × Fin 5` gives the forbidden arrows `s120Forb P ω`; `N_j` (`s138N`) is the
union of the sets with a forbidden pair into `ω j`. The event `G_ω` (`s138Good`) is the book's:

* (f) no forbidden arrow is present;
* (d) for each of the five sets `j`, every point outside `N_j` sends an arrow into `ω j`;
* (m) every point outside the configuration receives an arrow from `T`.

It is an instance of the requirements of `S062Req`: six requirements (`s138rq`), five of
direction "into `ω j`" and one of direction "from `T`", the last asked only of the outside points.

* `s138D`: the data as an `S062Data n 5 6`; `s138_valid`: the properties `S079Valid` used by the
  generic far-pair bound.
* `s138_pr_ge`: `Pr(G_ω) ≥ 2^{-|A|} (1 - ε)^{6u} e₀^{n-u}` (`s062_pr_good_ge`).
-/

namespace Modal.Random

open Finset Modal.S045

variable {n : ℕ}

/-- The requirements: hit `ω 0, …, ω 4`, and receive an arrow from `ω 3`. -/
def s138rq : Fin 6 → Fin 5 × Bool :=
  ![(0, true), (1, true), (2, true), (3, true), (4, true), (3, false)]

lemma s138_rq_inj : Function.Injective s138rq := by decide

lemma s138_rq_cs : ∀ j : Fin 5, s138rq j.castSucc = (j, true) := by decide

lemma s138_rq_last : s138rq 5 = (3, false) := rfl

/-- The union of the sets with a forbidden pair into `j`. -/
def s138N (P : Fin 5 → Fin 5 × Fin 5) (ω : Fin 5 → Finset (Fin n)) (j : Fin 5) :
    Finset (Fin n) :=
  (univ.filter fun e => (P e).2 = j).biUnion fun e => ω (P e).1

/-- The requirement slots: `(u, j)` with `u ∉ N_j` for the five sets, `(u, 5)` for `u` outside. -/
def s138J (P : Fin 5 → Fin 5 × Fin 5) (ω : Fin 5 → Finset (Fin n)) : Finset (Fin n × Fin 6) :=
  univ.filter fun ur => if (s138rq ur.2).2 then ur.1 ∉ s138N P ω (s138rq ur.2).1
    else ur.1 ∉ s062U ω

/-- The event `G_ω`: (f), (d) and (m). -/
def s138Good (P : Fin 5 → Fin 5 × Fin 5) (ω : Fin 5 → Finset (Fin n))
    (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ s120Forb P ω, x i = false) ∧
    ∀ ur ∈ s138J P ω, ∃ i ∈ s062H s138rq ω ur.1 ur.2, x i = true

/-- The data. -/
def s138D (P : Fin 5 → Fin 5 × Fin 5) (n : ℕ) (s : Fin 5 → ℕ) : S062Data n 5 6 where
  s := s
  a0 := 0
  rq := s138rq
  A := s120Forb P
  Good := s138Good P

/-! ## Membership -/

section Mem

variable {P : Fin 5 → Fin 5 × Fin 5} {ω : Fin 5 → Finset (Fin n)} {x : Fin n × Fin n → Bool}

lemma s138_mem_N {j : Fin 5} {u : Fin n} :
    u ∈ s138N P ω j ↔ ∃ e, (P e).2 = j ∧ u ∈ ω (P e).1 := by
  simp [s138N]

lemma s138_mem_forb {u v : Fin n} :
    (u, v) ∈ s120Forb P ω ↔ ∃ e, u ∈ ω (P e).1 ∧ v ∈ ω (P e).2 := by
  simp [s120Forb]

lemma s138_N_sub (j : Fin 5) : s138N P ω j ⊆ s062U ω := fun u hu => by
  obtain ⟨e, -, he⟩ := s138_mem_N.1 hu
  exact s062_mem_U.2 ⟨_, he⟩

lemma s138_forb_sub (ω : Fin 5 → Finset (Fin n)) :
    s120Forb P ω ⊆ s062U ω ×ˢ s062U ω := by
  rintro ⟨u, v⟩ h
  obtain ⟨e, h1, h2⟩ := s138_mem_forb.1 h
  exact mem_product.2 ⟨s062_mem_U.2 ⟨_, h1⟩, s062_mem_U.2 ⟨_, h2⟩⟩

lemma s138_mem_J {ur : Fin n × Fin 6} :
    ur ∈ s138J P ω ↔ if (s138rq ur.2).2 then ur.1 ∉ s138N P ω (s138rq ur.2).1
      else ur.1 ∉ s062U ω := by
  simp [s138J]

/-- A forbidden arrow is absent. -/
lemma s138_forb (hG : s138Good P ω x) {u v : Fin n} (h : (u, v) ∈ s120Forb P ω) :
    x (u, v) = false :=
  hG.1 _ h

/-- (d): a point outside `N_j` hits `ω j`. -/
lemma s138_hit (hG : s138Good P ω x) {u : Fin n} (j : Fin 5)
    (hu : u ∉ s138N P ω j) : ∃ v ∈ ω j, x (u, v) = true := by
  have hJ : (u, j.castSucc) ∈ s138J P ω := by
    rw [s138_mem_J]; simp only [s138_rq_cs, ite_true]; exact hu
  obtain ⟨⟨a, b⟩, hi, hx⟩ := hG.2 _ hJ
  simp only [s062H, s138_rq_cs, ite_true, mem_product, mem_singleton] at hi
  obtain ⟨rfl, hb⟩ := hi
  exact ⟨b, hb, hx⟩

/-- (m): a point outside the configuration receives an arrow from `T`. -/
lemma s138_recv (hG : s138Good P ω x) {u : Fin n} (hu : u ∉ s062U ω) :
    ∃ w ∈ ω 3, x (w, u) = true := by
  have hJ : (u, (5 : Fin 6)) ∈ s138J P ω := by
    rw [s138_mem_J]; simp only [s138_rq_last]; exact hu
  obtain ⟨⟨a, b⟩, hi, hx⟩ := hG.2 _ hJ
  simp only [s062H, s138_rq_last, Bool.false_eq_true, ite_false, mem_product,
    mem_singleton] at hi
  obtain ⟨ha, rfl⟩ := hi
  exact ⟨a, ha, hx⟩

/-- The outside requirements. -/
lemma s138_good_E (hG : s138Good P ω x) {u : Fin n} (hu : u ∉ s062U ω) :
    s062E s138rq ω u x := fun r => by
  refine hG.2 (u, r) (s138_mem_J.2 ?_)
  split_ifs
  · exact fun h => hu (s138_N_sub _ h)
  · exact hu

end Mem

/-- **The properties used for the far pairs.** -/
lemma s138_valid (P : Fin 5 → Fin 5 × Fin 5) (n : ℕ) (s : Fin 5 → ℕ) :
    S079Valid (s138D P n s) where
  rq_inj := s138_rq_inj
  A_sub := s138_forb_sub
  good_A := fun _ _ _ hG i hi => hG.1 i hi
  good_E := fun _ _ _ hG _ hv => s138_good_E hG hv

/-- **`Pr(G_ω)` from below.** -/
theorem s138_pr_ge {P : Fin 5 → Fin 5 × Fin 5} {s : Fin 5 → ℕ} {ω : Fin 5 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n s) {ε : ℝ}
    (hε : ∀ r : Fin 6, (1 - 1 / 2 : ℝ) ^ s (s138rq r).1 ≤ ε) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (1 - 1 / 2 : ℝ) ^ (s120Forb P ω).card * (1 - ε) ^ (6 * ∑ a, s a) *
      s062e0 (1 - 1 / 2) s s138rq ^ (n - ∑ a, s a) ≤ pr (1 / 2) (s138Good P ω) := by
  have hd := (s062_mem_cfg.1 hω).2
  refine s062_pr_good_ge (p := 1 / 2) (by norm_num) (by norm_num) (s138D P n s)
    s138_rq_inj hω (s138J P ω) ?_ ?_ ?_ (fun x => Iff.rfl) (ε := ε) hε hε0 hε1
  · intro u hu r
    rw [s138_mem_J]
    split_ifs
    · exact fun h => hu (s138_N_sub _ h)
    · exact hu
  · intro ur hur h
    have := s138_mem_J.1 hur
    change (s138rq ur.2).2 = false at h
    simp only [h, Bool.false_eq_true, ite_false] at this
    exact this
  · rintro ⟨u, r⟩ hur
    have hJ := s138_mem_J.1 hur
    rw [Finset.disjoint_left]
    rintro ⟨u', v'⟩ h1 h2
    change (u', v') ∈ s120Forb P ω at h1
    change (u', v') ∈ s062H s138rq ω u r at h2
    obtain ⟨e, he1, he2⟩ := s138_mem_forb.1 h1
    simp only at hJ
    unfold s062H at h2
    split_ifs at h2 hJ with hb
    · simp only [mem_product, mem_singleton] at h2
      obtain ⟨rfl, hv⟩ := h2
      have hj : (P e).2 = (s138rq r).1 := by
        by_contra hne
        exact Finset.disjoint_left.1 (hd _ _ hne) he2 hv
      exact hJ (s138_mem_N.2 ⟨e, hj, he1⟩)
    · simp only [mem_product, mem_singleton] at h2
      obtain ⟨-, rfl⟩ := h2
      exact hJ (s062_mem_U.2 ⟨_, he2⟩)

end Modal.Random
