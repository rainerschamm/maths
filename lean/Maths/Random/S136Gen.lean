import Maths.Random.S136Lemma
import Maths.Random.S123SM
import Maths.Random.S062Req
import Maths.Random.S064Part

/-!
# S136, part 2: configurations, the event, its probability and the partition

The setting of Theorem 136 (book: Theorem A.73, appendix A1). A configuration is a tuple
`ω = (P₁, …, P₅) : Fin 5 → Finset (Fin n)` of disjoint sets (`s062Cfg`), here all of the same size
`k`. For a set `j` let `N_j` (`s136N`) be the union of the sets with a forbidden pair (`s136P`) into
`j`. The event `G_ω` (`s136Good`) is the book's:

* (f) no forbidden arrow is present;
* (d) for each `j`, every point outside `N_j` sends an arrow into `P_j`.

* `s136D`: the data as an `S062Data` (requirements: hit each `P_j`); `s136_valid`: the properties
  `S079Valid` used by the generic far-pair bound.
* `s136_card_A`: `|A| = 4k²`.
* `s136_pr_ge`: `Pr(G_ω) ≥ 2^{-4k²} (1 - ε)^{25k} e₀^{n-5k}` (from `s062_pr_good_ge`).
* `s136_map`: if `G_ω` holds and every point has more than `|⋃ω|` successors (implied by
  `s064Ev M` with `M > |⋃ω|`), the sets `P_1, …, P_5` and the rest `A` form a partition onto
  frame 20971231 (Lemma 38). This is the book's step 3, with the arrows into `A` provided by the
  event `Ev` (every point has many successors) in place of the book's conditioning.
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-- The union of the sets with a forbidden pair into `j`. -/
def s136N (ω : Fin 5 → Finset (Fin n)) (j : Fin 5) : Finset (Fin n) :=
  (univ.filter fun e => (s136P e).2 = j).biUnion fun e => ω (s136P e).1

/-- The requirements: hit each `P_j`. -/
def s136rq : Fin 5 → Fin 5 × Bool := fun r => (r, true)

/-- The requirement slots `(u, j)` with `u ∉ N_j`. -/
def s136J (ω : Fin 5 → Finset (Fin n)) : Finset (Fin n × Fin 5) :=
  univ.filter fun ur => ur.1 ∉ s136N ω ur.2

/-- The event `G_ω`: (f) and (d). -/
def s136Good (ω : Fin 5 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ s120Forb s136P ω, x i = false) ∧
    ∀ ur ∈ s136J ω, ∃ i ∈ s062H s136rq ω ur.1 ur.2, x i = true

/-- The sizes: all five sets of `k` points. -/
def s136s (k : ℕ) : Fin 5 → ℕ := fun _ => k

/-- The data. -/
def s136D (n k : ℕ) : S062Data n 5 5 where
  s := s136s k
  a0 := 0
  rq := s136rq
  A := s120Forb s136P
  Good := s136Good

lemma s136_rq_inj : Function.Injective s136rq := by
  intro a b h
  simp only [s136rq, Prod.mk.injEq, and_true] at h
  exact h

section Mem

variable {ω : Fin 5 → Finset (Fin n)} {x : Fin n × Fin n → Bool}

lemma s136_mem_N {j : Fin 5} {u : Fin n} :
    u ∈ s136N ω j ↔ ∃ e, (s136P e).2 = j ∧ u ∈ ω (s136P e).1 := by
  simp [s136N]

lemma s136_mem_forb {u v : Fin n} :
    (u, v) ∈ s120Forb s136P ω ↔ ∃ e, u ∈ ω (s136P e).1 ∧ v ∈ ω (s136P e).2 := by
  simp [s120Forb]

lemma s136_N_sub (j : Fin 5) : s136N ω j ⊆ s062U ω := fun u hu => by
  obtain ⟨e, -, he⟩ := s136_mem_N.1 hu
  exact s062_mem_U.2 ⟨_, he⟩

lemma s136_forb_sub (ω : Fin 5 → Finset (Fin n)) :
    s120Forb s136P ω ⊆ s062U ω ×ˢ s062U ω := by
  rintro ⟨u, v⟩ h
  obtain ⟨e, h1, h2⟩ := s136_mem_forb.1 h
  exact mem_product.2 ⟨s062_mem_U.2 ⟨_, h1⟩, s062_mem_U.2 ⟨_, h2⟩⟩

lemma s136_mem_J {ur : Fin n × Fin 5} : ur ∈ s136J ω ↔ ur.1 ∉ s136N ω ur.2 := by
  simp [s136J]

lemma s136_mem_H {u : Fin n} {r : Fin 5} {i : Fin n × Fin n} :
    i ∈ s062H s136rq ω u r ↔ i.1 = u ∧ i.2 ∈ ω r := by
  rcases i with ⟨a, b⟩
  simp only [s062H, s136rq, ite_true, mem_product, mem_singleton]

lemma s136_good_E (hG : s136Good ω x) {u : Fin n} (hu : u ∉ s062U ω) :
    s062E s136rq ω u x := fun r =>
  hG.2 (u, r) (s136_mem_J.2 fun h => hu (s136_N_sub _ h))

end Mem

/-- **The properties used for the far pairs.** -/
lemma s136_valid (n k : ℕ) : S079Valid (s136D n k) where
  rq_inj := s136_rq_inj
  A_sub := s136_forb_sub
  good_A := fun _ _ _ hG i hi => hG.1 i hi
  good_E := fun _ _ _ hG _ hv => s136_good_E hG hv

/-- `|A| = 4k²`. -/
lemma s136_card_A {k : ℕ} {ω : Fin 5 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s136s k)) :
    (s120Forb s136P ω).card = 4 * k ^ 2 := by
  have hc := (s062_mem_cfg.1 hω).1
  have hd := (s062_mem_cfg.1 hω).2
  have h := s120_card_forb_inter s136P_inj (ω := ω) (ω' := ω) hd hd
  rw [inter_self] at h
  rw [h]
  have hcell : ∀ i j, s120Cell ω ω i j = if i = j then k else 0 := by
    intro i j
    unfold s120Cell
    split_ifs with hij
    · subst hij; rw [inter_self]; exact hc i
    · rw [Finset.disjoint_iff_inter_eq_empty.1 (hd i j hij)]; rfl
  simp only [s120Lam, hcell, Fin.sum_univ_four, s136P, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  simp
  ring

/-- **`Pr(G_ω)` from below.** -/
theorem s136_pr_ge {k : ℕ} {ω : Fin 5 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s136s k)) {ε : ℝ}
    (hε : (1 - 1 / 2 : ℝ) ^ k ≤ ε) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (1 - 1 / 2 : ℝ) ^ (4 * k ^ 2) * (1 - ε) ^ (5 * ∑ a, s136s k a) *
      s062e0 (1 - 1 / 2) (s136s k) s136rq ^ (n - ∑ a, s136s k a) ≤
        pr (1 / 2) ((s136D n k).Good ω) := by
  have hd := (s062_mem_cfg.1 hω).2
  have h0 := s062_pr_good_ge (p := 1 / 2) (by norm_num) (by norm_num) (s136D n k)
    s136_rq_inj hω (s136J ω) ?_ ?_ ?_ (fun x => Iff.rfl) (ε := ε) (fun _ => hε) hε0 hε1
  · rw [show (s136D n k).A ω = s120Forb s136P ω from rfl, s136_card_A hω] at h0
    exact h0
  · intro u hu r
    exact s136_mem_J.2 fun h => hu (s136_N_sub _ h)
  · intro ur _ h; simp [s136D, s136rq] at h
  · rintro ⟨u, r⟩ hur
    rw [Finset.disjoint_left]
    rintro ⟨u', v'⟩ h1 h2
    obtain ⟨e, he1, he2⟩ := s136_mem_forb.1 (show (u', v') ∈ s120Forb s136P ω from h1)
    obtain ⟨rfl, hv⟩ := s136_mem_H.1 (show (u', v') ∈ s062H s136rq ω u r from h2)
    have hj : (s136P e).2 = r := by
      by_contra hne
      exact Finset.disjoint_left.1 (hd _ _ hne) he2 hv
    exact (s136_mem_J.1 hur) (s136_mem_N.2 ⟨e, hj, he1⟩)

/-- **A good configuration and many successors give a partition** (Lemma 38). -/
theorem s136_map {k M : ℕ} {ω : Fin 5 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s136s k))
    (hk : 1 ≤ k) (hM : 5 * k < M) {x : Fin n × Fin n → Bool} (hG : s136Good ω x)
    (hE : s064Ev M x) :
    Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) (s017codeFrame 5 20971231) := by
  classical
  have hc := (s062_mem_cfg.1 hω).1
  have hX : ∀ i j, i ≠ j → Disjoint (ω i) (ω j) := (s062_mem_cfg.1 hω).2
  have hU : (s062U ω).card < M := by
    rw [s062_card_U hω]; simp [s136s]; omega
  -- every point has a successor outside the configuration
  have hout : ∀ u, ∃ z, z ∉ s062U ω ∧ x (u, z) = true := by
    intro u
    obtain ⟨z, hz, hzU⟩ := s064_exists_out (hE u u).1 hU
    simp only [mem_filter, mem_univ, true_and] at hz
    exact ⟨z, hzU, hz.2.1⟩
  have hne : ∀ i, (ω i).Nonempty := fun i => Finset.card_pos.1 (by rw [hc i]; simp [s136s]; omega)
  have hpt : Nonempty (Fin n) := ⟨(hne 0).choose⟩
  have hA : ∃ v, ∀ i, v ∉ ω i := by
    obtain ⟨z, hz, -⟩ := hout hpt.some
    exact ⟨z, fun i hi => hz (s062_mem_U.2 ⟨i, hi⟩)⟩
  have e : ∀ v i, s059toF ω v = some i ↔ v ∈ ω i := s059toF_eq_some hX
  have en : ∀ v, s059toF ω v = none ↔ ∀ i, v ∉ ω i := s059toF_eq_none hX
  refine s059_mapsOnto_toF _ x ω hX hne hA ?_ ?_
  · intro u v h
    obtain ⟨e', h1, h2⟩ := (s136_frame_P _ _).1 h
    rw [e] at h1 h2
    exact hG.1 _ (s136_mem_forb.2 ⟨e', h1, h2⟩)
  · intro u t ht
    rcases t with _ | i
    · obtain ⟨z, hz, hx⟩ := hout u
      exact ⟨z, (en z).2 fun i hi => hz (s062_mem_U.2 ⟨i, hi⟩), hx⟩
    · have huN : u ∉ s136N ω i := by
        intro h
        obtain ⟨e', he, hu⟩ := s136_mem_N.1 h
        have h1 : s059toF ω u = some (s136P e').1 := (e u _).2 hu
        rw [h1, ← he] at ht
        exact ((s136_frame_P _ _).2 ⟨e', rfl, rfl⟩) ht
      obtain ⟨⟨a, b⟩, hi, hx⟩ := hG.2 (u, i) (s136_mem_J.2 huN)
      obtain ⟨rfl, hb⟩ := s136_mem_H.1 hi
      exact ⟨b, (e b i).2 hb, hx⟩

end Modal.Random
