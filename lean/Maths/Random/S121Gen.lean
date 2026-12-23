import Maths.Random.S079Main
import Maths.Random.S120Forb

/-!
# S121/S123, part 1: configurations of three core sets and a pendant set

The common setting of Theorems 121 and 123 (book: appendix A1). A configuration is a tuple
`ω : Fin 4 → Finset (Fin n)` of pairwise disjoint sets (`s062Cfg`): the three *core* sets
`ω 0, ω 1, ω 2` and the pendant set `T = ω 3`. A list of four *forbidden pairs*
`P : Fin 4 → Fin 4 × Fin 4` (no pair into `T`) gives the forbidden arrows `s120Forb P ω`.
For a core set `j` let `N_j` (`s121N`) be the union of the sets with a forbidden pair into `j`.
The event `G_ω` (`s121Good`) is:

* (f) no forbidden arrow is present;
* (d) for each core set `j`, every point outside `N_j` sends an arrow into `ω j`;
* every point of the configuration sends an arrow into `T`.

(The book asks the last item in its step 3, after conditioning on (f) and (d); here it is part
of the event, which changes nothing in the second moment, since the far pairs only use (f) and
the requirements of the outside points.)

* `s121D`: the data as an `S062Data` (requirements: hit `ω 0`, `ω 1`, `ω 2`), and
  `s121_valid`: the properties `S079Valid` used by the generic far-pair bound.
* `s121_pr_ge`: `Pr(G_ω) ≥ 2^{-|A|} (1 - ε)^{3u} (1 - 2^{-|T|})^u e₀^{n-u}` (`u = |⋃ω|`), from
  `s062_pr_good_ge` for (f), (d) and independence for the arrows into `T`.
-/

namespace Modal.Random

open Finset Modal.S045

variable {n : ℕ}

/-- The union of the sets with a forbidden pair into `j`. -/
def s121N (P : Fin 4 → Fin 4 × Fin 4) (ω : Fin 4 → Finset (Fin n)) (j : Fin 4) :
    Finset (Fin n) :=
  (univ.filter fun e => (P e).2 = j).biUnion fun e => ω (P e).1

/-- The requirements: hit `ω 0`, `ω 1`, `ω 2`. -/
def s121rq : Fin 3 → Fin 4 × Bool := fun r => (r.castSucc, true)

/-- The requirement slots `(u, j)` with `u ∉ N_j`. -/
def s121J (P : Fin 4 → Fin 4 × Fin 4) (ω : Fin 4 → Finset (Fin n)) : Finset (Fin n × Fin 3) :=
  univ.filter fun ur => ur.1 ∉ s121N P ω ur.2.castSucc

/-- (f) and (d). -/
def s121Good0 (P : Fin 4 → Fin 4 × Fin 4) (ω : Fin 4 → Finset (Fin n))
    (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ s120Forb P ω, x i = false) ∧
    ∀ ur ∈ s121J P ω, ∃ i ∈ s062H s121rq ω ur.1 ur.2, x i = true

/-- The event `G_ω`: (f), (d), and every point of the configuration hits `T`. -/
def s121Good (P : Fin 4 → Fin 4 × Fin 4) (ω : Fin 4 → Finset (Fin n))
    (x : Fin n × Fin n → Bool) : Prop :=
  s121Good0 P ω x ∧ ∀ u ∈ s062U ω, ∃ v ∈ ω 3, x (u, v) = true

/-- The data. -/
def s121D (P : Fin 4 → Fin 4 × Fin 4) (n : ℕ) (s : Fin 4 → ℕ) : S062Data n 4 3 where
  s := s
  a0 := 0
  rq := s121rq
  A := s120Forb P
  Good := s121Good P

/-- The data with the event (f), (d) only. -/
def s121D0 (P : Fin 4 → Fin 4 × Fin 4) (n : ℕ) (s : Fin 4 → ℕ) : S062Data n 4 3 where
  s := s
  a0 := 0
  rq := s121rq
  A := s120Forb P
  Good := s121Good0 P

lemma s121_rq_inj : Function.Injective s121rq := by
  intro a b h
  simp only [s121rq, Prod.mk.injEq, and_true] at h
  exact Fin.castSucc_injective _ h

/-! ## Membership -/

section Mem

variable {P : Fin 4 → Fin 4 × Fin 4} {ω : Fin 4 → Finset (Fin n)} {x : Fin n × Fin n → Bool}

lemma s121_mem_N {j : Fin 4} {u : Fin n} :
    u ∈ s121N P ω j ↔ ∃ e, (P e).2 = j ∧ u ∈ ω (P e).1 := by
  simp [s121N]

lemma s121_mem_forb {u v : Fin n} :
    (u, v) ∈ s120Forb P ω ↔ ∃ e, u ∈ ω (P e).1 ∧ v ∈ ω (P e).2 := by
  simp [s120Forb]

lemma s121_N_sub (j : Fin 4) : s121N P ω j ⊆ s062U ω := fun u hu => by
  obtain ⟨e, -, he⟩ := s121_mem_N.1 hu
  exact s062_mem_U.2 ⟨_, he⟩

lemma s121_forb_sub (ω : Fin 4 → Finset (Fin n)) :
    s120Forb P ω ⊆ s062U ω ×ˢ s062U ω := by
  rintro ⟨u, v⟩ h
  obtain ⟨e, h1, h2⟩ := s121_mem_forb.1 h
  exact mem_product.2 ⟨s062_mem_U.2 ⟨_, h1⟩, s062_mem_U.2 ⟨_, h2⟩⟩

lemma s121_mem_J {ur : Fin n × Fin 3} :
    ur ∈ s121J P ω ↔ ur.1 ∉ s121N P ω ur.2.castSucc := by
  simp [s121J]

lemma s121_mem_H {u : Fin n} {r : Fin 3} {i : Fin n × Fin n} :
    i ∈ s062H s121rq ω u r ↔ i.1 = u ∧ i.2 ∈ ω r.castSucc := by
  rcases i with ⟨a, b⟩
  simp only [s062H, s121rq, ite_true, mem_product, mem_singleton]

/-- A forbidden arrow is absent. -/
lemma s121_forb (hG : s121Good P ω x) {u v : Fin n} (h : (u, v) ∈ s120Forb P ω) :
    x (u, v) = false :=
  hG.1.1 _ h

/-- (d): a point outside `N_j` hits `ω j`. -/
lemma s121_hit (hG : s121Good P ω x) {u : Fin n} (j : Fin 3)
    (hu : u ∉ s121N P ω j.castSucc) : ∃ v ∈ ω j.castSucc, x (u, v) = true := by
  obtain ⟨⟨a, b⟩, hi, hx⟩ := hG.1.2 (u, j) (s121_mem_J.2 hu)
  obtain ⟨rfl, hb⟩ := s121_mem_H.1 hi
  exact ⟨b, hb, hx⟩

/-- The outside requirements. -/
lemma s121_good_E (hG : s121Good P ω x) {u : Fin n} (hu : u ∉ s062U ω) :
    s062E s121rq ω u x := fun r =>
  hG.1.2 (u, r) (s121_mem_J.2 fun h => hu (s121_N_sub _ h))

end Mem

/-- **The properties used for the far pairs.** -/
lemma s121_valid (P : Fin 4 → Fin 4 × Fin 4) (n : ℕ) (s : Fin 4 → ℕ) :
    S079Valid (s121D P n s) where
  rq_inj := s121_rq_inj
  A_sub := s121_forb_sub
  good_A := fun _ _ _ hG i hi => hG.1.1 i hi
  good_E := fun _ _ _ hG _ hv => s121_good_E hG hv

/-! ## The probability of one configuration -/

section Prob

variable {P : Fin 4 → Fin 4 × Fin 4} {s : Fin 4 → ℕ} {ω : Fin 4 → Finset (Fin n)}

/-- (f) and (d) concern only arrows that do not end in `T`. -/
lemma s121_dep0 (hP : ∀ e, (P e).2 ≠ 3) (hω : ω ∈ s062Cfg n s) :
    DependsOn (s121Good0 P ω) {i | i.2 ∉ ω 3} := by
  have hd := (s062_mem_cfg.1 hω).2
  have hT : ∀ (j : Fin 4) (v : Fin n), j ≠ 3 → v ∈ ω j → v ∉ ω 3 := fun j v hj hv h =>
    Finset.disjoint_left.1 (hd j 3 hj) hv h
  intro x y hxy
  have hA : ∀ i ∈ s120Forb P ω, x i = y i := fun i hi => by
    rcases i with ⟨u, v⟩
    obtain ⟨e, -, hv⟩ := s121_mem_forb.1 hi
    exact hxy _ (hT _ _ (hP e) hv)
  have hH : ∀ ur ∈ s121J P ω, ∀ i ∈ s062H s121rq ω ur.1 ur.2, x i = y i := fun ur _ i hi => by
    obtain ⟨-, hb⟩ := s121_mem_H.1 hi
    exact hxy _ (hT _ _ (by
      intro h
      have := congrArg Fin.val h
      simp at this
      omega) hb)
  unfold s121Good0
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => (hA i hi) ▸ h1 i hi, fun ur hur => ?_⟩
    obtain ⟨i, hi, hx⟩ := h2 ur hur
    exact ⟨i, hi, (hH ur hur i hi) ▸ hx⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => (hA i hi).symm ▸ h1 i hi, fun ur hur => ?_⟩
    obtain ⟨i, hi, hx⟩ := h2 ur hur
    exact ⟨i, hi, (hH ur hur i hi).symm ▸ hx⟩

/-- The arrows into `T`. -/
lemma s121_depT (ω : Fin 4 → Finset (Fin n)) :
    DependsOn (fun x : Fin n × Fin n → Bool => ∀ u ∈ s062U ω, ∃ v ∈ ω 3, x (u, v) = true)
      {i | i.2 ∈ ω 3} := by
  intro x y hxy
  refine forall₂_congr fun u _ => exists_congr fun v => and_congr_right fun hv => ?_
  rw [hxy (u, v) hv]

/-- `Pr(every point of the configuration hits T) = (1 - q^{|T|})^u`. -/
lemma s121_pr_T (ω : Fin 4 → Finset (Fin n)) :
    pr p (fun x : Fin n × Fin n → Bool => ∀ u ∈ s062U ω, ∃ v ∈ ω 3, x (u, v) = true) =
      (1 - (1 - p) ^ (ω 3).card) ^ (s062U ω).card := by
  have h := pr_forall_finset (p := p) (s062U ω)
    (fun u x => ∃ i ∈ ({u} : Finset (Fin n)) ×ˢ ω 3, x i = true)
    (fun u => (({u} : Finset (Fin n)) ×ˢ ω 3 : Finset (Fin n × Fin n)))
    (fun u _ x y hxy => by
      refine exists_congr fun i => and_congr_right fun hi => ?_
      rw [hxy i (by simpa using hi)])
    (fun u _ u' _ hne => by
      rw [Set.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [coe_product, coe_singleton, Set.mem_prod, Set.mem_singleton_iff] at h1 h2
      exact hne (h1.1.symm.trans h2.1))
  have e1 : ∀ x : Fin n × Fin n → Bool, (∀ u ∈ s062U ω, ∃ v ∈ ω 3, x (u, v) = true) ↔
      ∀ u ∈ s062U ω, ∃ i ∈ ({u} : Finset (Fin n)) ×ˢ ω 3, x i = true := fun x => by
    refine forall₂_congr fun u _ => ?_
    constructor
    · rintro ⟨v, hv, hx⟩; exact ⟨(u, v), by simp [hv], hx⟩
    · rintro ⟨⟨a, b⟩, hi, hx⟩
      simp only [mem_product, mem_singleton] at hi
      obtain ⟨rfl, hb⟩ := hi
      exact ⟨b, hb, hx⟩
  rw [pr_congr e1, h]
  simp_rw [pr_someTrue, card_product, card_singleton, one_mul]
  rw [Finset.prod_const]

/-- **`Pr(G_ω)` from below.** -/
theorem s121_pr_ge (hP : ∀ e, (P e).2 ≠ 3) (hω : ω ∈ s062Cfg n s) {ε : ℝ}
    (hε : ∀ r : Fin 3, (1 - 1 / 2 : ℝ) ^ s r.castSucc ≤ ε) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (1 - 1 / 2 : ℝ) ^ (s120Forb P ω).card *
      ((1 - ε) ^ (3 * ∑ a, s a) * (1 - (1 - 1 / 2 : ℝ) ^ s 3) ^ (∑ a, s a)) *
      s062e0 (1 - 1 / 2) s s121rq ^ (n - ∑ a, s a) ≤ pr (1 / 2) (s121Good P ω) := by
  have hd := (s062_mem_cfg.1 hω).2
  have hc := (s062_mem_cfg.1 hω).1
  -- (f), (d)
  have h0 := s062_pr_good_ge (p := 1 / 2) (by norm_num) (by norm_num) (s121D0 P n s)
    s121_rq_inj hω (s121J P ω) ?_ ?_ ?_ (fun x => Iff.rfl) (ε := ε) hε hε0 hε1
  rotate_left
  · intro u hu r
    exact s121_mem_J.2 fun h => hu (s121_N_sub _ h)
  · intro ur _ h; simp [s121D0, s121rq] at h
  · rintro ⟨u, r⟩ hur
    rw [Finset.disjoint_left]
    rintro ⟨u', v'⟩ h1 h2
    obtain ⟨e, he1, he2⟩ := s121_mem_forb.1 (show (u', v') ∈ s120Forb P ω from h1)
    obtain ⟨rfl, hv⟩ := s121_mem_H.1 (show (u', v') ∈ s062H s121rq ω u r from h2)
    have hj : (P e).2 = r.castSucc := by
      by_contra hne
      exact Finset.disjoint_left.1 (hd _ _ hne) he2 hv
    exact (s121_mem_J.1 hur) (s121_mem_N.2 ⟨e, hj, he1⟩)
  -- independence
  have hind : pr (1 / 2) (s121Good P ω) = pr (1 / 2) (s121Good0 P ω) *
      pr (1 / 2) (fun x : Fin n × Fin n → Bool => ∀ u ∈ s062U ω, ∃ v ∈ ω 3, x (u, v) = true) :=
    pr_and (s121_dep0 hP hω) (s121_depT ω) (by
      rw [Set.disjoint_left]; intro i h1 h2; exact h1 h2)
  rw [hind, s121_pr_T, hc 3, s062_card_U hω]
  have hT0 : 0 ≤ 1 - (1 - 1 / 2 : ℝ) ^ s 3 := by
    have : (1 - 1 / 2 : ℝ) ^ s 3 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hTp : 0 ≤ (1 - (1 - 1 / 2 : ℝ) ^ s 3) ^ (∑ a, s a) := pow_nonneg hT0 _
  have h0' : (1 - 1 / 2 : ℝ) ^ (s120Forb P ω).card * (1 - ε) ^ (3 * ∑ a, s a) *
      s062e0 (1 - 1 / 2) s s121rq ^ (n - ∑ a, s a) ≤ pr (1 / 2) (s121Good0 P ω) := h0
  calc (1 - 1 / 2 : ℝ) ^ (s120Forb P ω).card *
        ((1 - ε) ^ (3 * ∑ a, s a) * (1 - (1 - 1 / 2 : ℝ) ^ s 3) ^ (∑ a, s a)) *
        s062e0 (1 - 1 / 2) s s121rq ^ (n - ∑ a, s a)
      = ((1 - 1 / 2 : ℝ) ^ (s120Forb P ω).card * (1 - ε) ^ (3 * ∑ a, s a) *
        s062e0 (1 - 1 / 2) s s121rq ^ (n - ∑ a, s a)) *
          (1 - (1 - 1 / 2 : ℝ) ^ s 3) ^ (∑ a, s a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h0' hTp

end Prob

end Modal.Random
