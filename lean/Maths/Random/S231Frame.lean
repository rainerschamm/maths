import Maths.Random.S238Cls
import Maths.Random.S231Defs

/-!
# S231, part 3 (Theorem 231(b)): the frames for the siblings `τ₂'`, `τ₂''`, and Lemma 1

Source: `thesis/statements/231-the-siblings-of-the-bounded-type.md`, "The frames" and "Proof of
(b)"; monograph chapter 14 (`\stno{231}`).

The frames are built with the classes, labels and frame construction of Theorem 238 in Lean
(`Maths/Random/S238Frame.lean`): the classes `s238_C` are three single points `r̂`, `ĉ`, `b̂` and
four `D`-, `E`- and `K`-classes each; a label is the set of the classes that a bulk point has no
arrow into; `s238_RF A S` is the frame with the table `A` and the labels `S`.

Here `ĉ` is the point `p` of the configuration (in `D`) and `b̂` the point `q`: for `τ₂''`
(`f = true`) `ĉ = r̂_τ` (the point of the type) and `b̂ = ŷ ∈ E`; for `τ₂'` (`f = false`)
`ĉ = ŷ ∈ D` and `b̂ = r̂_τ`. The class `r̂` is an **auxiliary marked point** (not in the book): a
point outside `D ∪ E` that sees `ĉ`, `b̂`, no `D`-class and every `E`-class. The `D`-, `E`- and
`K`-classes are split by the arrows to the marked point and to `b̂`.

* `s231_A f fC fB fr`: the table `s238_A true false fC fB fr` of Theorem 238 (for `υ₂`) with one
  more arrow: `ĉ → b̂` for `τ₂''`, `b̂ → ĉ` for `τ₂'`; `s231_H f fC fB fr S` the frame.
* `s231_central`, `s231_type''`, `s231_type'`: for an admissible set `S` of labels (`s238_Adm`),
  `T̂_∅` is central, and under the valuation true exactly at `ĉ` and the `D`-classes the point
  `ĉ` has the type `τ₂''` (`f = true`), the point `b̂` has the type `τ₂'` (`f = false`).
* `s231_good_maps` (**Lemma 1**): `s238_good_maps` for the configurations of Theorem 231: on
  the prescribed arrows (`s231_Base`), the rows of the points of `T` and the shape conditions of
  Theorem 238 (`s238_ConcF`, `s238_GoodF`), the frame maps onto `s231_H f f_C f_B f_r S` for
  the admissible set `S` of the labels that occur.
-/

namespace Modal.S231

open Modal.S236 Modal.S228 Modal.S232 Modal.S229 Modal.S233 Modal.S235 Modal.S234 Modal.S238
  Modal.S230 Finset

/-- The arrows among the classes: the table of Theorem 238 for `υ₂` with the arrow `ĉ → b̂`
(`τ₂''`) or `b̂ → ĉ` (`τ₂'`). -/
def s231_A (f fC fB fr : Bool) : s238_C → s238_C → Bool
  | .c, .b => f
  | .b, .c => !f
  | i, j => s238_A true false fC fB fr i j

/-- **The frames of Theorem 231 in Lean.** -/
abbrev s231_H (f fC fB fr : Bool) (S : Finset s238_Lab) := s238_RF (s231_A f fC fB fr) S

section a

variable {S : Finset s238_Lab} {f fC fB fr : Bool}

/-- **Theorem 231(b)**: the central point. -/
theorem s231_central (hS : s238_Adm S) :
    IsCentral (s231_H f fC fB fr S) (.inr ⟨s238_ctr, hS.1⟩) := by
  refine ⟨trivial, fun p => ⟨?_, ?_⟩⟩
  · rcases p with j | l
    · rfl
    · trivial
  · rcases p with j | l <;> trivial

/-- The common part of the two type lemmas. -/
lemma s231_type_aux (hS : s238_Adm S) :
    (∀ u ∈ s238_DS S, ∀ v ∈ s238_DS S, ¬ s231_H f fC fB fr S u v) ∧
    (∀ v : s238_Pt S, ∃ w, s231_H f fC fB fr S v w ∧ (w ∉ s238_DS S ∧
      ¬ (w ∉ s238_DS S ∧ ∀ d ∈ s238_DS S, ¬ s231_H f fC fB fr S w d))) ∧
    (∀ i, (.inl (.e i) : s238_Pt S) ∉ s238_DS S ∧
      ∀ q ∈ s238_DS S, ¬ s231_H f fC fB fr S (.inl (.e i)) q) ∧
    (∀ l : {l : s238_Lab // l ∈ S},
      ((.inr l : s238_Pt S) ∉ s238_DS S ∧ ¬ ((.inr l : s238_Pt S) ∉ s238_DS S ∧
        ∀ d ∈ s238_DS S, ¬ s231_H f fC fB fr S (.inr l) d)) ∧
      ∃ i, s231_H f fC fB fr S (.inr l) (.inl (.e i))) ∧
    (∀ i, ((.inl (.k i) : s238_Pt S) ∉ s238_DS S ∧ ¬ ((.inl (.k i) : s238_Pt S) ∉ s238_DS S ∧
        ∀ d ∈ s238_DS S, ¬ s231_H f fC fB fr S (.inl (.k i)) d))) ∧
    ((.inl .r : s238_Pt S) ∉ s238_DS S ∧ ¬ ((.inl .r : s238_Pt S) ∉ s238_DS S ∧
        ∀ d ∈ s238_DS S, ¬ s231_H f fC fB fr S (.inl .r) d)) := by
  have hcD : (.inl .c : s238_Pt S) ∈ s238_DS S := Or.inl rfl
  have hdD : ∀ i, (.inl (.d i) : s238_Pt S) ∈ s238_DS S := fun i => Or.inr ⟨i, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro u (rfl | ⟨i, rfl⟩) v (rfl | ⟨j, rfl⟩) h <;> cases h
  · intro v
    refine ⟨.inr ⟨s238_ctr, hS.1⟩, ((s231_central hS).2 v).2, ?_, fun hE => ?_⟩
    · rintro (h | ⟨i, h⟩) <;> cases h
    · exact hE.2 _ (hdD (true, true)) rfl
  · intro i
    refine ⟨?_, ?_⟩
    · rintro (h | ⟨j, h⟩) <;> cases h
    · rintro q (rfl | ⟨j, rfl⟩) h <;> cases h
  · intro l
    obtain ⟨i, hi⟩ := (hS.2 l.1 l.2).1
    obtain ⟨i', hi'⟩ := (hS.2 l.1 l.2).2
    refine ⟨⟨?_, fun hE => hE.2 _ (hdD i) hi⟩, i', hi'⟩
    rintro (h | ⟨j, h⟩) <;> cases h
  · intro i
    refine ⟨?_, fun hE => hE.2 _ hcD rfl⟩
    rintro (h | ⟨j, h⟩) <;> cases h
  · refine ⟨?_, fun hE => hE.2 _ hcD rfl⟩
    rintro (h | ⟨j, h⟩) <;> cases h

/-- **Theorem 231(b)** for `τ₂''`: `ĉ` has the type `τ₂''`. -/
theorem s231_type'' (hS : s238_Adm S) :
    tp3 (s231_H true fC fB fr S) (s238_VF S) (.inl .c) = tau2'' := by
  classical
  set R := s231_H true fC fB fr S with hR
  obtain ⟨C1, G, heE, hlab, hkT, hrT⟩ := s231_type_aux (f := true) (fC := fC) (fB := fB)
    (fr := fr) hS
  have hcD : (.inl .c : s238_Pt S) ∈ s238_DS S := Or.inl rfl
  obtain ⟨hB0, hA, -, -⟩ := s233_types (R := R) (s238_DS S) C1 G
  have hcol : ∀ v, col (s238_VF S) v = true ↔ v ∈ s238_DS S := fun v => by
    simp only [col, s238_VF]; exact decide_eq_true_iff
  have hbE : (.inl .b : s238_Pt S) ∉ s238_DS S ∧ ∀ q ∈ s238_DS S, ¬ R (.inl .b) q := by
    refine ⟨?_, ?_⟩
    · rintro (h | ⟨i, h⟩) <;> cases h
    · rintro q (rfl | ⟨i, rfl⟩) h <;> cases h
  -- the points of `E`
  have hEmem : ∀ p : s238_Pt S, (p ∉ s238_DS S ∧ ∀ q ∈ s238_DS S, ¬ R p q) →
      p = .inl .b ∨ ∃ i, p = .inl (.e i) := by
    rintro p hp
    rcases p with (_ | _ | _ | i | i | i) | l
    · exact absurd hp hrT.2
    · exact absurd hcD hp.1
    · exact Or.inl rfl
    · exact absurd (Or.inr ⟨i, rfl⟩) hp.1
    · exact Or.inr ⟨i, rfl⟩
    · exact absurd hp (hkT i).2
    · exact absurd hp (hlab l).1.2
  have hbno : ∀ w, R (.inl .b) w → ¬ (w ∉ s238_DS S ∧ ∀ d ∈ s238_DS S, ¬ R w d) := by
    intro w hw hwE
    rcases hEmem w hwE with rfl | ⟨i, rfl⟩ <;> cases hw
  have hTb : tp2 R (s238_VF S) (.inl .b) = tB0 := hB0 _ hbE hbno
  refine tp3_eq ((hcol _).2 hcD) fun t => ?_
  simp only [tau2'', Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨.inr ⟨s238_ctr, hS.1⟩, trivial, hA _ (hlab _).1
        (by obtain ⟨i, hi⟩ := (hlab ⟨s238_ctr, hS.1⟩).2; exact ⟨_, hi, heE i⟩)⟩
    · exact ⟨.inl .b, rfl, hTb⟩
  · rintro ⟨w, hw, rfl⟩
    rcases w with (_ | _ | _ | i | i | i) | l
    · exact Or.inl (hA _ hrT ⟨.inl .b, rfl, hbE⟩)
    · cases hw
    · exact Or.inr hTb
    · cases hw
    · cases hw
    · exact Or.inl (hA _ (hkT i) ⟨.inl (.e (true, true)), rfl, heE _⟩)
    · exact Or.inl (hA _ (hlab l).1
        (by obtain ⟨i, hi⟩ := (hlab l).2; exact ⟨_, hi, heE i⟩))

/-- **Theorem 231(b)** for `τ₂'`: `b̂` has the type `τ₂'`. -/
theorem s231_type' (hS : s238_Adm S) :
    tp3 (s231_H false fC fB fr S) (s238_VF S) (.inl .b) = tau2' := by
  classical
  set R := s231_H false fC fB fr S with hR
  obtain ⟨C1, G, heE, hlab, hkT, hrT⟩ := s231_type_aux (f := false) (fC := fC) (fB := fB)
    (fr := fr) hS
  have hcD : (.inl .c : s238_Pt S) ∈ s238_DS S := Or.inl rfl
  obtain ⟨-, hA, -, hB1⟩ := s233_types (R := R) (s238_DS S) C1 G
  have hcol : ∀ v, col (s238_VF S) v = true ↔ v ∈ s238_DS S := fun v => by
    simp only [col, s238_VF]; exact decide_eq_true_iff
  have hbD : (.inl .b : s238_Pt S) ∉ s238_DS S := by
    rintro (h | ⟨i, h⟩) <;> cases h
  have hbc : R (.inl .b) (.inl .c) := rfl
  -- the points of `E`
  have hEmem : ∀ p : s238_Pt S, (p ∉ s238_DS S ∧ ∀ q ∈ s238_DS S, ¬ R p q) →
      ∃ i, p = .inl (.e i) := by
    rintro p hp
    rcases p with (_ | _ | _ | i | i | i) | l
    · exact absurd hp hrT.2
    · exact absurd hcD hp.1
    · exact absurd hbc (hp.2 _ hcD)
    · exact absurd (Or.inr ⟨i, rfl⟩) hp.1
    · exact ⟨i, rfl⟩
    · exact absurd hp (hkT i).2
    · exact absurd hp (hlab l).1.2
  have hcno : ∀ w, R (.inl .c) w → ¬ (w ∉ s238_DS S ∧ ∀ d ∈ s238_DS S, ¬ R w d) := by
    intro w hw hwE
    obtain ⟨i, rfl⟩ := hEmem w hwE
    cases hw
  have hTc : tp2 R (s238_VF S) (.inl .c) = tB1 := hB1 _ hcD hcno
  refine tp3_eq (by
    rw [show tau2'.1 = false from rfl, ← Bool.not_eq_true]
    exact fun h => hbD ((hcol _).1 h)) fun t => ?_
  simp only [tau2', Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨.inr ⟨s238_ctr, hS.1⟩, trivial, hA _ (hlab _).1
        (by obtain ⟨i, hi⟩ := (hlab ⟨s238_ctr, hS.1⟩).2; exact ⟨_, hi, heE i⟩)⟩
    · exact ⟨.inl .c, hbc, hTc⟩
  · rintro ⟨w, hw, rfl⟩
    rcases w with (_ | _ | _ | i | i | i) | l
    · exact Or.inl (hA _ hrT ⟨.inl (.e (true, true)), rfl, heE _⟩)
    · exact Or.inr hTc
    · cases hw
    · cases hw
    · cases hw
    · exact Or.inl (hA _ (hkT i) ⟨.inl (.e (true, true)), rfl, heE _⟩)
    · exact Or.inl (hA _ (hlab l).1
        (by obtain ⟨i, hi⟩ := (hlab l).2; exact ⟨_, hi, heE i⟩))

end a

/-! ## Lemma 1 -/

section lemma1

variable {n : ℕ} {D0 E0 Em XE XD : Finset (Fin n)} {r c b : Fin n} {x : s234_St n}

/-- The arrows that the configuration with the marked point `r` prescribes. -/
structure s231_Base (f : Bool) (D0 E0 XE : Finset (Fin n)) (r c b : Fin n) (x : s234_St n) :
    Prop where
  noD : ∀ u ∈ D0 ∪ E0 ∪ {c, b}, ∀ d ∈ insert c D0, (u = b → d = c → False) → x (u, d) = false
  bc : x (b, c) = !f
  cbE : ∀ u ∈ ({c, b} : Finset (Fin n)), ∀ e ∈ insert b E0, (u = c → e = b → False) →
    x (u, e) = false
  cb : x (c, b) = f
  rc : x (r, c) = true
  rb : x (r, b) = true
  rD : ∀ d ∈ D0, x (r, d) = false
  rE : r ∈ XE

/-- **Lemma 1**: on the good event the frame maps onto `s231_H f f_C f_B f_r S` for an
admissible `S`. -/
theorem s231_good_maps (hc : s238_Cf D0 E0 r c b) (hXE : D0 ∪ E0 ⊆ XE) {f : Bool}
    {smin h1 s0 s1 : ℕ} (hB : s231_Base f D0 E0 XE r c b x)
    (hrow : ∀ v ∈ s238_T D0 E0 r c b, s238_RowOK D0 E0 c v x)
    (hC : s238_ConcF D0 E0 Em r c b smin h1 s0 s1 (s238_KS D0 E0 r c b x) x)
    (hG : s238_GoodF D0 E0 Em XE XD r c b s0 (s238_KS D0 E0 r c b x) x) :
    ∃ S : Finset s238_Lab, s238_Adm S ∧
      MapsOnto (fun u v : Fin n => x (u, v) = true)
        (s231_H f (x (c, r)) (x (b, r)) (x (r, r)) S) := by
  set Ks := s238_KS D0 E0 r c b x with hKs
  set Q := s238_Q D0 E0 r c b Ks with hQ
  set π := s238_cls D0 E0 r c b Ks x with hπ
  have hsub : Ks ⊆ s238_T D0 E0 r c b := s238_KS_sub
  obtain ⟨-, -, -, -, hne, -⟩ := hC
  obtain ⟨⟨hNE, -, hNK⟩, hN3, hN4⟩ := hG
  have hQr : r ∈ Q := s238_mem_Q.2 (by simp)
  have hQc : c ∈ Q := s238_mem_Q.2 (by simp)
  have hQb : b ∈ Q := s238_mem_Q.2 (by simp)
  -- the labels of the bulk points are admissible
  have hadm : ∀ v, v ∉ Q → s238_admL (s234_miss Q π x v) := by
    intro v hv
    obtain ⟨hT, hK⟩ := s238_mem_B.1 (s238_notMem_Q hv)
    refine (s238_Gd_iff hc hsub v).2 ?_
    rcases hrow v hT with h | h
    · exact absurd (s238_mem_KS.2 ⟨hT, h⟩) hK
    · exact h
  have h3 : ∀ v, v ∉ Q → ∀ u, ∃ v', v' ∉ Q ∧
      s234_miss Q π x v' = s234_miss Q π x v ∧ x (u, v') = true := by
    intro v hv u
    obtain ⟨v', hv', hl, hx⟩ := hN4 _ (hadm v hv) (hN3 v (s238_notMem_Q hv)) u
    exact ⟨v', Finset.disjoint_left.1 s238_B_disj hv', hl, hx⟩
  have hctr : s238_ctr ∈ s238_SL Q π x := by
    have h0 : s238_sG Q π s238_ctr ≤ s0 := by
      have : s238_sG Q π s238_ctr = 0 := by
        unfold s238_sG
        rw [card_eq_zero]
        exact filter_false_of_mem fun d _ => by simp [s238_ctr]
      omega
    obtain ⟨v, hv, hl, -⟩ := hN4 s238_ctr ⟨⟨(true, true), rfl⟩, ⟨(true, true), rfl⟩⟩ h0 r
    rw [← hl]
    exact mem_image_of_mem _ (mem_compl.2 (Finset.disjoint_left.1 s238_B_disj hv))
  refine ⟨s238_SL Q π x, ⟨hctr, fun l hl => ?_⟩, s238_partition _ hne ?_ h3⟩
  · obtain ⟨v, hv, rfl⟩ := mem_image.1 hl
    exact hadm v (mem_compl.1 hv)
  -- the arrows among the classes
  have hsing : ∀ (j : s238_C) (w0 : Fin n), w0 ∈ Q → π w0 = j → (∀ w ∈ Q, π w = j → w = w0) →
      ∀ u, s231_A f (x (c, r)) (x (b, r)) (x (r, r)) (π u) j = x (u, w0) →
      (s231_A f (x (c, r)) (x (b, r)) (x (r, r)) (π u) j = true →
        ∃ w ∈ Q, π w = j ∧ x (u, w) = true) ∧
      (s231_A f (x (c, r)) (x (b, r)) (x (r, r)) (π u) j = false →
        ∀ w ∈ Q, π w = j → x (u, w) = false) := by
    intro j w0 hw0 hj huniq u hA
    refine ⟨fun h => ⟨w0, hw0, hj, by rw [← hA, h]⟩, fun h w hw hjw => ?_⟩
    rw [huniq w hw hjw, ← hA, h]
  have htrue : ∀ {P : Prop} {j : s238_C} {u : Fin n} {i : s238_C}, π u = i →
      s231_A f (x (c, r)) (x (b, r)) (x (r, r)) i j = true → P →
      (s231_A f (x (c, r)) (x (b, r)) (x (r, r)) (π u) j = true → P) ∧
      (s231_A f (x (c, r)) (x (b, r)) (x (r, r)) (π u) j = false →
        ∀ w ∈ Q, π w = j → x (u, w) = false) := by
    intro P j u i hi hA hP
    rw [hi]
    exact ⟨fun _ => hP, fun h => (by rw [hA] at h; cases h)⟩
  have hfalse : ∀ {P : Prop} {j : s238_C} {u : Fin n} {i : s238_C}, π u = i →
      s231_A f (x (c, r)) (x (b, r)) (x (r, r)) i j = false →
      (∀ w ∈ Q, π w = j → x (u, w) = false) →
      (s231_A f (x (c, r)) (x (b, r)) (x (r, r)) (π u) j = true → P) ∧
      (s231_A f (x (c, r)) (x (b, r)) (x (r, r)) (π u) j = false →
        ∀ w ∈ Q, π w = j → x (u, w) = false) := by
    intro P j u i hi hA hP
    rw [hi]
    exact ⟨fun h => (by rw [hA] at h; cases h), fun _ => hP⟩
  have hD0 : ∀ {u}, u ∈ D0 → u ∈ D0 ∪ E0 ∪ {c, b} := fun h => by simp [h]
  have hE0 : ∀ {u}, u ∈ E0 → u ∈ D0 ∪ E0 ∪ {c, b} := fun h => by simp [h]
  have hcc : c ∈ D0 ∪ E0 ∪ {c, b} := by simp
  have hbb : b ∈ D0 ∪ E0 ∪ {c, b} := by simp
  have hcr : π r = .r := s238_cls_r
  have hcc' : π c = .c := s238_cls_c hc
  have hcb' : π b = .b := s238_cls_b hc
  intro u hu j
  rcases j with _ | _ | _ | i | i | i
  · -- into `r`
    refine hsing .r r hQr hcr (fun w hw h => (s238_of_cls_single hc hsub hw).1 h) u ?_
    rcases s238_mem_Q.1 hu with h1 | h1 | h1 | h1 | h1 | h1
    · rw [hπ, s238_cls_D hc h1]; rfl
    · rw [hπ, s238_cls_E hc h1]; rfl
    · rw [h1, hcr]; rfl
    · rw [h1, hcc']; rfl
    · rw [h1, hcb']; rfl
    · rw [hπ, s238_cls_K hsub h1]; rfl
  · -- into `c`
    refine hsing .c c hQc hcc'
      (fun w hw h => (s238_of_cls_single hc hsub hw).2.1 h) u ?_
    rcases s238_mem_Q.1 hu with h1 | h1 | h1 | h1 | h1 | h1
    · rw [hπ, s238_cls_D hc h1, hB.noD u (hD0 h1) c (mem_insert_self _ _)
        (fun e _ => hc.hbD (e ▸ h1))]; rfl
    · rw [hπ, s238_cls_E hc h1, hB.noD u (hE0 h1) c (mem_insert_self _ _)
        (fun e _ => hc.hbE (e ▸ h1))]; rfl
    · rw [h1, hcr, hB.rc]; rfl
    · rw [h1, hcc', hB.noD c hcc c (mem_insert_self _ _) (fun e _ => hc.hcb e)]; rfl
    · rw [h1, hcb', hB.bc]; rfl
    · rw [hπ, s238_cls_K hsub h1, (s238_mem_KS.1 h1).2.1]; rfl
  · -- into `b`
    refine hsing .b b hQb hcb'
      (fun w hw h => (s238_of_cls_single hc hsub hw).2.2 h) u ?_
    rcases s238_mem_Q.1 hu with h1 | h1 | h1 | h1 | h1 | h1
    · rw [hπ, s238_cls_D hc h1]; rfl
    · rw [hπ, s238_cls_E hc h1]; rfl
    · rw [h1, hcr, hB.rb]; rfl
    · rw [h1, hcc', hB.cb]; rfl
    · rw [h1, hcb', hB.cbE b (by simp) b (mem_insert_self _ _) (fun e _ => hc.hcb e.symm)]; rfl
    · rw [hπ, s238_cls_K hsub h1]; rfl
  · -- into a `D`-class
    have hin : ∀ w ∈ Q, π w = .d i → w ∈ D0 := fun w hw h => (s238_of_cls_D hc hsub hw h).1
    rcases s238_mem_Q.1 hu with h1 | h1 | h1 | h1 | h1 | h1
    · exact hfalse (s238_cls_D hc h1) rfl fun w hw h =>
        hB.noD u (hD0 h1) w (mem_insert_of_mem (hin w hw h)) (fun e _ => hc.hbD (e ▸ h1))
    · exact hfalse (s238_cls_E hc h1) rfl fun w hw h =>
        hB.noD u (hE0 h1) w (mem_insert_of_mem (hin w hw h)) (fun e _ => hc.hbE (e ▸ h1))
    · rw [h1]
      exact hfalse hcr rfl fun w hw h => hB.rD w (hin w hw h)
    · rw [h1]
      exact hfalse hcc' rfl fun w hw h =>
        hB.noD c hcc w (mem_insert_of_mem (hin w hw h)) (fun e _ => hc.hcb e)
    · rw [h1]
      exact hfalse hcb' rfl fun w hw h =>
        hB.noD b hbb w (mem_insert_of_mem (hin w hw h)) (fun _ e => hc.hcD (e ▸ hin w hw h))
    · exact hfalse (s238_cls_K hsub h1) rfl fun w hw h =>
        (s238_mem_KS.1 h1).2.2 w (hin w hw h)
  · -- into an `E`-class
    have hin : ∀ w ∈ Q, π w = .e i → w ∈ E0 := fun w hw h => (s238_of_cls_E hc hsub hw h).1
    have hget : ∀ u ∈ XE ∪ Ks, ∃ w ∈ Q, π w = .e i ∧ x (u, w) = true := fun u hu => by
      obtain ⟨e, he, hcl, hx⟩ := hNE u hu i
      exact ⟨e, s238_mem_Q.2 (Or.inr (Or.inl (mem_sdiff.1 he).1)), hcl, hx⟩
    rcases s238_mem_Q.1 hu with h1 | h1 | h1 | h1 | h1 | h1
    · exact htrue (s238_cls_D hc h1) rfl
        (hget u (mem_union_left _ (hXE (mem_union_left _ h1))))
    · exact htrue (s238_cls_E hc h1) rfl
        (hget u (mem_union_left _ (hXE (mem_union_right _ h1))))
    · rw [h1]
      exact htrue hcr rfl (hget r (mem_union_left _ hB.rE))
    · rw [h1]
      exact hfalse hcc' rfl fun w hw h =>
        hB.cbE c (by simp) w (mem_insert_of_mem (hin w hw h))
          (fun _ e => hc.hbE (e ▸ hin w hw h))
    · rw [h1]
      exact hfalse hcb' rfl fun w hw h =>
        hB.cbE b (by simp) w (mem_insert_of_mem (hin w hw h)) (fun e _ => hc.hcb e.symm)
    · exact htrue (s238_cls_K hsub h1) rfl (hget u (mem_union_right _ h1))
  · -- into a `K`-class
    have hget : ∃ w ∈ Q, π w = .k i ∧ x (u, w) = true := by
      obtain ⟨v, hv, hcl, hx⟩ := hNK u hu i
      exact ⟨v, mem_union_right _ hv, hcl, hx⟩
    rcases s238_mem_Q.1 hu with h1 | h1 | h1 | h1 | h1 | h1
    · exact htrue (s238_cls_D hc h1) rfl hget
    · exact htrue (s238_cls_E hc h1) rfl hget
    · rw [h1] at hget ⊢
      exact htrue hcr rfl hget
    · rw [h1] at hget ⊢
      exact htrue hcc' rfl hget
    · rw [h1] at hget ⊢
      exact htrue hcb' rfl hget
    · exact htrue (s238_cls_K hsub h1) rfl hget

end lemma1

end Modal.S231
