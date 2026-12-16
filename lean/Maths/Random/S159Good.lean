import Maths.Random.S159Cfg
import Maths.Random.S090Defs

/-!
# S159, part 3: a good configuration of `S₀` gives `H_ω` or the event of case (C)

Theorem 159, section 2 (and case (C) of section 1): for a frame with (P1)–(P3) of Theorem 93
(`S093Hyp`) and `S₀ = {y, r, q', t}`, let `P` be clusters of `S₀` (a member of
`s088Configs`) with (N1)–(N3) (`s088Ev`) and (N4). With `ω = (P_y, P_r, P_{q'}, P_t)` and `β`
the arrows `y → y`, `r → y`, `q' → y`, `t → y` of `ℱ`:

* if `|P_y| = 1`, `H_ω` holds (`s159_good_H`): the book's "by Lemma 38, `Z(R) = Q`, …";
* if `|P_y| ≥ 2`, the event `s159C β ω` holds (`s159_good_C`).
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-- The configuration of the clusters. -/
def s159ω {X : Type*} (P : X → Finset (Fin n)) (cy cr cq ct : X) : Fin 4 → Finset (Fin n) :=
  ![P cy, P cr, P cq, P ct]

/-- The arrows into `y`. -/
def s159β {X : Type*} (RF : X → X → Prop) [DecidableRel RF] (cy cr cq ct : X) : Fin 4 → Bool :=
  ![decide (RF cy cy), decide (RF cr cy), decide (RF cq cy), decide (RF ct cy)]

section Good

variable {X : Type*} [Fintype X] [DecidableEq X] {RF : X → X → Prop} [DecidableRel RF]
  {cx ch cy cr cq ct : X}

lemma s159ω_0 (P : X → Finset (Fin n)) : s159ω P cy cr cq ct 0 = P cy := rfl
lemma s159ω_1 (P : X → Finset (Fin n)) : s159ω P cy cr cq ct 1 = P cr := rfl
lemma s159ω_2 (P : X → Finset (Fin n)) : s159ω P cy cr cq ct 2 = P cq := rfl
lemma s159ω_3 (P : X → Finset (Fin n)) : s159ω P cy cr cq ct 3 = P ct := rfl

/-- The arrows among `h, r, q', t` other than the three absent ones. -/
lemma s159_rf (H : S093Hyp RF cx ch cy cr cq ct) {c d : X}
    (hc : c = ch ∨ c = cr ∨ c = cq ∨ c = ct) (hd : d = ch ∨ d = cr ∨ d = cq ∨ d = ct)
    (h1 : ¬ (c = cr ∧ d = cq)) (h2 : ¬ (c = cq ∧ d = cr)) (h3 : ¬ (c = ct ∧ d = cq)) :
    RF c d := by
  by_contra h
  rcases (H.p2 c d hc hd).1 h with h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h

/-- The arrows among `r, q', t` used below. -/
lemma s159_rfs (H : S093Hyp RF cx ch cy cr cq ct) :
    RF cr cr ∧ RF ct cr ∧ RF cq cq ∧ RF cr ct ∧ RF cq ct ∧ RF ct ct := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, drq, drt, dqt⟩ := H.distinct
  have hr : cr = ch ∨ cr = cr ∨ cr = cq ∨ cr = ct := Or.inr (Or.inl rfl)
  have hq : cq = ch ∨ cq = cr ∨ cq = cq ∨ cq = ct := Or.inr (Or.inr (Or.inl rfl))
  have ht : ct = ch ∨ ct = cr ∨ ct = cq ∨ ct = ct := Or.inr (Or.inr (Or.inr rfl))
  have k := fun {c d : X} (hc : c = ch ∨ c = cr ∨ c = cq ∨ c = ct)
    (hd : d = ch ∨ d = cr ∨ d = cq ∨ d = ct) (h1 : ¬ (c = cr ∧ d = cq)) (h2 : ¬ (c = cq ∧ d = cr))
    (h3 : ¬ (c = ct ∧ d = cq)) => s159_rf H hc hd h1 h2 h3
  refine ⟨k hr hr ?_ ?_ ?_, k ht hr ?_ ?_ ?_, k hq hq ?_ ?_ ?_, k hr ht ?_ ?_ ?_, k hq ht ?_ ?_ ?_,
    k ht ht ?_ ?_ ?_⟩
  all_goals (rintro ⟨h1, h2⟩; first
    | exact drq h1 | exact drq h2 | exact drq h1.symm | exact drq h2.symm
    | exact drt h1 | exact drt h2 | exact drt h1.symm | exact drt h2.symm
    | exact dqt h1 | exact dqt h2 | exact dqt h1.symm | exact dqt h2.symm)

/-- The large points see `r`, `q'`, `t`. -/
lemma s159_out_rf (H : S093Hyp RF cx ch cy cr cq ct) {a d : X}
    (ha : a ∉ ({cy, cr, cq, ct} : Finset X)) (hd : d = cr ∨ d = cq ∨ d = ct) : RF a d := by
  obtain ⟨dxh, dxy, dxr, dxq, dxt, dhy, dhr, dhq, dht, dyr, dyq, dyt, drq, drt, dqt⟩ :=
    H.distinct
  simp only [mem_insert, mem_singleton, not_or] at ha
  rcases H.points a with h | h | h | h | h | h
  · subst h; exact (H.central.2 d).1
  · subst h
    refine s159_rf H (Or.inl rfl) (by tauto) ?_ ?_ ?_ <;> rintro ⟨h1, -⟩
    · exact dhr h1
    · exact dhq h1
    · exact dht h1
  all_goals (subst h; tauto)

variable (H : S093Hyp RF cx ch cy cr cq ct) {b B' : ℕ} {P : X → Finset (Fin n)}
  (hP : P ∈ s088Configs n b {cy, cr, cq, ct}) {E : Config n}
  (hEv : s088Ev RF {cy, cr, cq, ct} P B' E) (hN4 : s090N4 RF {cy, cr, cq, ct} P E)
include H hP hEv hN4

/-- Every point that is not forbidden to see `d ∈ {r, q', t}` sends an arrow into `P_d`. -/
lemma s159_hit {d : X} (hd : d = cr ∨ d = cq ∨ d = ct) (u : Fin n)
    (h : ∀ c ∈ ({cy, cr, cq, ct} : Finset X), u ∈ P c → RF c d) :
    ∃ v ∈ P d, E u v = true := by
  have hdS : d ∈ ({cy, cr, cq, ct} : Finset X) := by
    simp only [mem_insert, mem_singleton]; tauto
  by_cases hu : u ∈ ({cy, cr, cq, ct} : Finset X).biUnion P
  · obtain ⟨c, hc, huc⟩ := mem_biUnion.1 hu
    exact hN4 c hc d hdS (h c hc huc) u huc
  · obtain ⟨a, haS, hiff, -⟩ := hEv.2.1 u hu
    exact (hiff d hdS).2 (s159_out_rf H haS hd)

lemma s159_cfg : s159ω P cy cr cq ct ∈
    s062Cfg n (s159sz (P cy).card (P cr).card (P cq).card (P ct).card) := by
  obtain ⟨dxh, dxy, dxr, dxq, dxt, dhy, dhr, dhq, dht, dyr, dyq, dyt, drq, drt, dqt⟩ :=
    H.distinct
  classical
  have hdisj : s088Disj {cy, cr, cq, ct} P := (Finset.mem_filter.1 hP).2
  rw [s062_mem_cfg]
  refine ⟨fun a => by fin_cases a <;> rfl, fun a b hab => ?_⟩
  have m : ∀ c, (c = cy ∨ c = cr ∨ c = cq ∨ c = ct) → c ∈ ({cy, cr, cq, ct} : Finset X) :=
    fun c hc => by simp only [mem_insert, mem_singleton]; tauto
  fin_cases a <;> fin_cases b <;> simp at hab <;>
    first
    | exact hdisj _ (m _ (by tauto)) _ (m _ (by tauto)) dyr
    | exact hdisj _ (m _ (by tauto)) _ (m _ (by tauto)) dyq
    | exact hdisj _ (m _ (by tauto)) _ (m _ (by tauto)) dyt
    | exact hdisj _ (m _ (by tauto)) _ (m _ (by tauto)) drq
    | exact hdisj _ (m _ (by tauto)) _ (m _ (by tauto)) drt
    | exact hdisj _ (m _ (by tauto)) _ (m _ (by tauto)) dqt
    | exact hdisj _ (m _ (by tauto)) _ (m _ (by tauto)) dyr.symm
    | exact hdisj _ (m _ (by tauto)) _ (m _ (by tauto)) dyq.symm
    | exact hdisj _ (m _ (by tauto)) _ (m _ (by tauto)) dyt.symm
    | exact hdisj _ (m _ (by tauto)) _ (m _ (by tauto)) drq.symm
    | exact hdisj _ (m _ (by tauto)) _ (m _ (by tauto)) drt.symm
    | exact hdisj _ (m _ (by tauto)) _ (m _ (by tauto)) dqt.symm

/-- The forbidden arrows (f) are absent. -/
lemma s159_forb (u : Fin n) : ∀ a ∈ s093F (s159ω P cy cr cq ct) u, E u a = false := by
  obtain ⟨dxh, dxy, dxr, dxq, dxt, dhy, dhr, dhq, dht, dyr, dyq, dyt, drq, drt, dqt⟩ :=
    H.distinct
  have hn : ∀ c d, (c = cr ∧ d = cq) ∨ (c = cq ∧ d = cr) ∨ (c = ct ∧ d = cq) → ¬ RF c d :=
    fun c d h => (H.p2 c d (by tauto) (by tauto)).2 h
  have m : ∀ c, (c = cy ∨ c = cr ∨ c = cq ∨ c = ct) → c ∈ ({cy, cr, cq, ct} : Finset X) :=
    fun c hc => by simp only [mem_insert, mem_singleton]; tauto
  intro a ha
  unfold s093F at ha
  simp only [s159ω_1, s159ω_2, s159ω_3] at ha
  by_cases h1 : u ∈ P cr
  · simp only [h1, ↓reduceIte] at ha
    exact hEv.1 cr (m _ (by tauto)) cq (m _ (by tauto)) (hn _ _ (by tauto)) u h1 a ha
  simp only [h1, ↓reduceIte] at ha
  by_cases h2 : u ∈ P cq
  · simp only [h2, ↓reduceIte] at ha
    exact hEv.1 cq (m _ (by tauto)) cr (m _ (by tauto)) (hn _ _ (by tauto)) u h2 a ha
  simp only [h2, ↓reduceIte] at ha
  by_cases h3 : u ∈ P ct
  · simp only [h3, ↓reduceIte] at ha
    exact hEv.1 ct (m _ (by tauto)) cq (m _ (by tauto)) (hn _ _ (by tauto)) u h3 a ha
  simp [h3] at ha

/-- The arrows into `P_y` from the points of `S` that are not allowed to see `y`. -/
lemma s159_noV {c : X} (hc : c = cy ∨ c = cr ∨ c = cq ∨ c = ct) (h : ¬ RF c cy) {u : Fin n}
    (hu : u ∈ P c) : ∀ a ∈ P cy, E u a = false := fun a ha =>
  hEv.1 c (by simp only [mem_insert, mem_singleton]; tauto) cy (by simp) h u hu a ha

lemma s159_yesV {c : X} (hc : c = cy ∨ c = cr ∨ c = cq ∨ c = ct) (h : RF c cy) {u : Fin n}
    (hu : u ∈ P c) : ∃ a ∈ P cy, E u a = true :=
  hN4 c (by simp only [mem_insert, mem_singleton]; tauto) cy (by simp) h u hu

/-- **Case (D)**: `|P_y| = 1` gives `H_ω`. -/
theorem s159_good_H (h1 : (P cy).card = 1) :
    s093H (s159β RF cy cr cq ct) (s159ω P cy cr cq ct) (fun e => E e.1 e.2) := by
  classical
  obtain ⟨dxh, dxy, dxr, dxq, dxt, dhy, dhr, dhq, dht, dyr, dyq, dyt, drq, drt, dqt⟩ :=
    H.distinct
  have hω := s159_cfg H hP hEv hN4
  obtain ⟨v, hv⟩ := card_eq_one.1 h1
  set ω := s159ω P cy cr cq ct with hωd
  have d := fun {i j : Fin 4} (h : i ≠ j) {u : Fin n} (hu : u ∈ ω i) => s093_not_mem hω h hu
  -- the value of the arrow into `v` from a point of a cluster
  have hval : ∀ c, (c = cy ∨ c = cr ∨ c = cq ∨ c = ct) → ∀ u ∈ P c, E u v = decide (RF c cy) := by
    intro c hc u hu
    by_cases hR : RF c cy
    · obtain ⟨a, ha, he⟩ := s159_yesV H hP hEv hN4 hc hR hu
      rw [hv, mem_singleton] at ha; subst ha; simp [he, hR]
    · simp only [hR, decide_false]
      exact s159_noV H hP hEv hN4 hc hR hu v (by rw [hv]; simp)
  intro u
  refine ⟨fun a ha => ?_, fun i hi => ?_⟩
  · -- the pattern
    unfold s093C at ha
    rcases mem_union.1 ha with ha | ha
    · have hF := s159_forb H hP hEv hN4 u a ha
      have ha0 : a ∉ ω 0 := fun h => Finset.disjoint_left.1 (s093_F_disj_V hω u) ha h
      simp only [s093val, ha0, ↓reduceIte]; exact hF
    · split_ifs at ha with hS
      · have hav : a = v := by
          have : a ∈ P cy := ha
          rw [hv, mem_singleton] at this; exact this
        subst hav
        simp only [s093val, ha, ↓reduceIte]
        by_cases h0 : u ∈ ω 0
        · simp only [h0, ↓reduceIte]; exact hval cy (Or.inl rfl) u h0
        by_cases h1' : u ∈ ω 1
        · simp only [h0, h1', ↓reduceIte]; exact hval cr (by tauto) u h1'
        by_cases h2 : u ∈ ω 2
        · simp only [h0, h1', h2, ↓reduceIte]; exact hval cq (by tauto) u h2
        · have h3 : u ∈ ω 3 := by
            obtain ⟨i, hi⟩ := s062_mem_U.1 hS
            fin_cases i
            · exact absurd hi h0
            · exact absurd hi h1'
            · exact absurd hi h2
            · exact hi
          simp only [h0, h1', h2, ↓reduceIte]; exact hval ct (by tauto) u h3
      · simp at ha
  · -- the requirements
    simp only [s093I, mem_filter, mem_univ, true_and] at hi
    intro hN
    have hfin : ∀ {d : X}, (d = cr ∨ d = cq ∨ d = ct) →
        (∀ c ∈ ({cy, cr, cq, ct} : Finset X), u ∈ P c → RF c d) →
        (∀ w ∈ P d, E u w = false) → False := by
      intro d hd h hno
      obtain ⟨w, hw, he⟩ := s159_hit H hP hEv hN4 hd u h
      rw [hno w hw] at he; exact Bool.false_ne_true he
    have hS : ∀ c ∈ ({cy, cr, cq, ct} : Finset X), c = cy ∨ c = cr ∨ c = cq ∨ c = ct :=
      fun c hc => by simpa using hc
    obtain ⟨rrr, rtr, rqq, rrt, rqt, rtt⟩ := s159_rfs H
    fin_cases i
    · refine hfin (d := cr) (Or.inl rfl) (fun c hc huc => ?_) hN
      rcases hS c hc with h | h | h | h <;> rw [h] at huc ⊢
      · exact H.p3.1
      · exact rrr
      · exact absurd huc (hi.1 rfl)
      · exact rtr
    · refine hfin (d := cq) (Or.inr (Or.inl rfl)) (fun c hc huc => ?_) hN
      rcases hS c hc with h | h | h | h <;> rw [h] at huc ⊢
      · exact H.p3.2.1
      · exact absurd huc (hi.2 rfl).1
      · exact rqq
      · exact absurd huc (hi.2 rfl).2
    · refine hfin (d := ct) (Or.inr (Or.inr rfl)) (fun c hc huc => ?_) hN
      rcases hS c hc with h | h | h | h <;> rw [h] at huc ⊢
      · exact H.p3.2.2
      · exact rrt
      · exact rqt
      · exact rtt

/-- **Case (C)**: the event `s159C` (for any size of `P_y`). -/
theorem s159_good_C :
    s159C (s159β RF cy cr cq ct) (s159ω P cy cr cq ct) (fun e => E e.1 e.2) := by
  classical
  obtain ⟨dxh, dxy, dxr, dxq, dxt, dhy, dhr, dhq, dht, dyr, dyq, dyt, drq, drt, dqt⟩ :=
    H.distinct
  have hω := s159_cfg H hP hEv hN4
  set ω := s159ω P cy cr cq ct with hωd
  have d := fun {i j : Fin 4} (h : i ≠ j) {u : Fin n} (hu : u ∈ ω i) => s093_not_mem hω h hu
  -- the slot of a point of `R ∪ Q ∪ T`
  have hslot : ∀ u, s159In ω u → ∃ c, (c = cr ∨ c = cq ∨ c = ct) ∧ u ∈ P c ∧
      s159b (s159β RF cy cr cq ct) ω u = decide (RF c cy) := by
    intro u hu
    rcases hu with h1 | h2 | h3
    · exact ⟨cr, Or.inl rfl, h1, by simp [s159b, h1, s159β]⟩
    · have h1 := d (by decide : (2 : Fin 4) ≠ 1) h2
      exact ⟨cq, by tauto, h2, by simp [s159b, h1, h2, s159β]⟩
    · have h1 := d (by decide : (3 : Fin 4) ≠ 1) h3
      have h2 := d (by decide : (3 : Fin 4) ≠ 2) h3
      exact ⟨ct, by tauto, h3, by simp [s159b, h1, h2, s159β]⟩
  intro u
  refine ⟨fun a ha => ?_, fun i hi => ?_⟩
  · unfold s159J at ha
    by_cases hin : s159In ω u
    · simp only [hin, ↓reduceIte] at ha
      rcases mem_union.1 ha with ha | ha
      · exact s159_forb H hP hEv hN4 u a ha
      · obtain ⟨c, hc, huc, hb⟩ := hslot u hin
        by_cases hb' : s159b (s159β RF cy cr cq ct) ω u = true
        · simp only [hb', ↓reduceIte] at ha; simp at ha
        · simp only [hb', ↓reduceIte] at ha
          rw [hb] at hb'
          have hR : ¬ RF c cy := by simpa using hb'
          exact s159_noV H hP hEv hN4 (by tauto) hR huc a ha
    · simp only [hin, ↓reduceIte] at ha; simp at ha
  · unfold s159I at hi
    intro hN
    by_cases hin : s159In ω u
    · simp only [hin, ↓reduceIte] at hi
      by_cases hb : s159b (s159β RF cy cr cq ct) ω u = true
      · simp only [hb, ↓reduceIte, mem_singleton] at hi; subst hi
        obtain ⟨c, hc, huc, hb'⟩ := hslot u hin
        rw [hb'] at hb
        have hR : RF c cy := by simpa using hb
        obtain ⟨a, ha, he⟩ := s159_yesV H hP hEv hN4 (by tauto) hR huc
        have h' : E u a = false := hN a ha
        rw [h'] at he; exact Bool.false_ne_true he
      · simp only [hb, ↓reduceIte] at hi; simp at hi
    simp only [hin, ↓reduceIte] at hi
    by_cases h0 : u ∈ ω 0
    · simp only [h0, ↓reduceIte] at hi; simp at hi
    simp only [h0, ↓reduceIte] at hi
    -- `u` lies outside `V ∪ R ∪ Q ∪ T`
    have hnot : ∀ c ∈ ({cy, cr, cq, ct} : Finset X), u ∉ P c := by
      intro c hc huc
      simp only [mem_insert, mem_singleton] at hc
      rcases hc with h | h | h | h <;> rw [h] at huc
      · exact h0 huc
      · exact hin (Or.inl huc)
      · exact hin (Or.inr (Or.inl huc))
      · exact hin (Or.inr (Or.inr huc))
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · obtain ⟨w, hw, he⟩ := s159_hit H hP hEv hN4 (d := cr) (Or.inl rfl) u
        (fun c hc huc => absurd huc (hnot c hc))
      have h' : E u w = false := hN w hw
      rw [h'] at he; exact Bool.false_ne_true he
    · obtain ⟨w, hw, he⟩ := s159_hit H hP hEv hN4 (d := cq) (Or.inr (Or.inl rfl)) u
        (fun c hc huc => absurd huc (hnot c hc))
      have h' : E u w = false := hN w hw
      rw [h'] at he; exact Bool.false_ne_true he

end Good

end Modal.Random
