import Maths.Random.S238SigmaCond

/-!
# S238σ, part 3: on a strengthened good event the labels are those of a sign pattern, and such
an event occurs with probability at least `e^{-36}/32768`

Source: the monograph, chapter 14, proof of Theorem 14.65(b), (c) (`\stno{238}`). This file
repeats `Maths/Random/S238Moment.lean` and `S238Lim.lean` with the strengthened conditions of
`Maths/Random/S238SigmaCond.lean`: (Bal) with `t = k/48`, and the window
`⌊17k/10⌋ ≤ |K| ≤ ⌊23k/10⌋` for the number of `K`-points (instead of `k + ⌊k/2⌋ ≤ |K| ≤ 3k`).

* `s238sg_good_maps`: `s238_good_maps` with the set of labels named (`s238_SL Q π x`);
* `s238sg_labs_eq`: on the rows (`RowOK`), `ConcF`, `GoodF`, (Bal) and `h₀ ≤ |K|`, with
  `|D₀| = k - 1`, `|E₀| = k + l`, `s₀ = k - 18`, `s₁ = k + l + 30`, `60 l + 1000 ≤ k`, **the
  labels that occur are exactly `s238_bookS σ_x`** (`s238sg_SL_eq` with `lo = ⌊k/5⌋`,
  `hi = ⌊3k/10⌋`);
* `s238sg_Good_maps`: **on the strengthened good event the frame maps onto the book's
  `𝓗^τ_{σ,f}` for some `σ` and `f`**;
* `s238sg_pr_good`, `s238sg_pz`, `s238sg_ex_W_ge`: as `s238_pr_good`, `s238_pz`, `s238_ex_W_ge`,
  with the term `(|D₀| + |E₀| + h₁)/t²` of (Bal) in the error;
* `s238sg_good_ge`: `P(Good ω) ≥ π e^{-16}/32` for every core `ω` (the Chebyshev term for `|K|`
  and the (Bal) term are each at most `1/32` for `k ≥ 442368`);
* `s238sg_W_pos`: `P(W ≠ 0) ≥ e^{-36}/32768`, as `s238_W_pos`.
-/

namespace Modal.S238

open Finset Modal.Random Modal.S045 Modal.GenSM Modal.S229B Modal.S235 Modal.S230 Modal.S234

local notation "Dep" => Modal.Random.DependsOn

variable {n : ℕ}

/-! ## The labels that occur -/

section maps

variable {D0 E0 Em XE XD : Finset (Fin n)} {r c b : Fin n} {x : s234_St n}
  {Ks : Finset (Fin n)}

/-- **Lemma 1** (`s238_good_maps` with the set `S` named): on the good event the frame maps onto
`𝓗^τ_{S,f}` for the admissible set `S = s238_SL Q π x` of the labels that occur. -/
theorem s238sg_good_maps (hc : s238_Cf D0 E0 r c b) (hXE : D0 ∪ E0 ⊆ XE) {fD fE : Bool}
    {smin h1 s0 s1 : ℕ} (hB : s238_Base D0 E0 XE XD r c b fD fE x)
    (hrow : ∀ v ∈ s238_T D0 E0 r c b, s238_RowOK D0 E0 c v x)
    (hC : s238_ConcF D0 E0 Em r c b smin h1 s0 s1 (s238_KS D0 E0 r c b x) x)
    (hG : s238_GoodF D0 E0 Em XE XD r c b s0 (s238_KS D0 E0 r c b x) x) :
    s238_Adm (s238_SL (s238_Q D0 E0 r c b (s238_KS D0 E0 r c b x))
        (s238_cls D0 E0 r c b (s238_KS D0 E0 r c b x) x) x) ∧
      MapsOnto (fun u v : Fin n => x (u, v) = true)
        (s238_H fD fE (x (c, r)) (x (b, r)) (x (r, r))
          (s238_SL (s238_Q D0 E0 r c b (s238_KS D0 E0 r c b x))
            (s238_cls D0 E0 r c b (s238_KS D0 E0 r c b x) x) x)) := by
  set Ks := s238_KS D0 E0 r c b x with hKs
  set Q := s238_Q D0 E0 r c b Ks with hQ
  set π := s238_cls D0 E0 r c b Ks x with hπ
  have hsub : Ks ⊆ s238_T D0 E0 r c b := s238_KS_sub
  obtain ⟨-, -, -, -, hne, -⟩ := hC
  obtain ⟨⟨hNE, hND, hNK⟩, hN3, hN4⟩ := hG
  have hno : ∀ {a a' : Fin n}, x (a, a') = false → x (a, a') = true → False := fun h1 h2 => by
    rw [h1] at h2; exact Bool.false_ne_true h2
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
  refine ⟨⟨hctr, fun l hl => ?_⟩, s238_partition _ hne ?_ h3⟩
  · obtain ⟨v, hv, rfl⟩ := mem_image.1 hl
    exact hadm v (mem_compl.1 hv)
  -- the arrows among the classes
  have hsing : ∀ (j : s238_C) (w0 : Fin n), w0 ∈ Q → π w0 = j → (∀ w ∈ Q, π w = j → w = w0) →
      ∀ u, s238_A fD fE (x (c, r)) (x (b, r)) (x (r, r)) (π u) j = x (u, w0) →
      (s238_A fD fE (x (c, r)) (x (b, r)) (x (r, r)) (π u) j = true →
        ∃ w ∈ Q, π w = j ∧ x (u, w) = true) ∧
      (s238_A fD fE (x (c, r)) (x (b, r)) (x (r, r)) (π u) j = false →
        ∀ w ∈ Q, π w = j → x (u, w) = false) := by
    intro j w0 hw0 hj huniq u hA
    refine ⟨fun h => ⟨w0, hw0, hj, by rw [← hA, h]⟩, fun h w hw hjw => ?_⟩
    rw [huniq w hw hjw, ← hA, h]
  have htrue : ∀ {P : Prop} {j : s238_C} {u : Fin n} {i : s238_C}, π u = i →
      s238_A fD fE (x (c, r)) (x (b, r)) (x (r, r)) i j = true → P →
      (s238_A fD fE (x (c, r)) (x (b, r)) (x (r, r)) (π u) j = true → P) ∧
      (s238_A fD fE (x (c, r)) (x (b, r)) (x (r, r)) (π u) j = false →
        ∀ w ∈ Q, π w = j → x (u, w) = false) := by
    intro P j u i hi hA hP
    rw [hi]
    exact ⟨fun _ => hP, fun h => (by rw [hA] at h; cases h)⟩
  have hfalse : ∀ {P : Prop} {j : s238_C} {u : Fin n} {i : s238_C}, π u = i →
      s238_A fD fE (x (c, r)) (x (b, r)) (x (r, r)) i j = false →
      (∀ w ∈ Q, π w = j → x (u, w) = false) →
      (s238_A fD fE (x (c, r)) (x (b, r)) (x (r, r)) (π u) j = true → P) ∧
      (s238_A fD fE (x (c, r)) (x (b, r)) (x (r, r)) (π u) j = false →
        ∀ w ∈ Q, π w = j → x (u, w) = false) := by
    intro P j u i hi hA hP
    rw [hi]
    exact ⟨fun h => (by rw [hA] at h; cases h), fun _ => hP⟩
  have hD0 : ∀ {u}, u ∈ D0 → u ∈ D0 ∪ E0 ∪ {c, b} := fun h => by simp [h]
  have hE0 : ∀ {u}, u ∈ E0 → u ∈ D0 ∪ E0 ∪ {c, b} := fun h => by simp [h]
  have hcc : c ∈ D0 ∪ E0 ∪ {c, b} := by simp
  have hbb : b ∈ D0 ∪ E0 ∪ {c, b} := by simp
  intro u hu j
  rcases j with _ | _ | _ | i | i | i
  · -- into `r`
    refine hsing .r r hQr s238_cls_r (fun w hw h => (s238_of_cls_single hc hsub hw).1 h) u ?_
    rcases s238_mem_Q.1 hu with h1 | h1 | rfl | rfl | rfl | h1
    · rw [hπ, s238_cls_D hc h1]; rfl
    · rw [hπ, s238_cls_E hc h1]; rfl
    · rw [hπ, s238_cls_r]; rfl
    · rw [hπ, s238_cls_c hc]; rfl
    · rw [hπ, s238_cls_b hc]; rfl
    · rw [hπ, s238_cls_K hsub h1]; rfl
  · -- into `c`
    refine hsing .c c hQc (s238_cls_c hc)
      (fun w hw h => (s238_of_cls_single hc hsub hw).2.1 h) u ?_
    rcases s238_mem_Q.1 hu with h1 | h1 | rfl | rfl | rfl | h1
    · rw [hπ, s238_cls_D hc h1, hB.noD u (hD0 h1) c (mem_insert_self _ _)]; rfl
    · rw [hπ, s238_cls_E hc h1, hB.noD u (hE0 h1) c (mem_insert_self _ _)]; rfl
    · rw [hπ, s238_cls_r, hB.rc]; rfl
    · rw [hπ, s238_cls_c hc, hB.noD u hcc u (mem_insert_self _ _)]; rfl
    · rw [hπ, s238_cls_b hc, hB.noD u hbb c (mem_insert_self _ _)]; rfl
    · rw [hπ, s238_cls_K hsub h1, (s238_mem_KS.1 h1).2.1]; rfl
  · -- into `b`
    refine hsing .b b hQb (s238_cls_b hc)
      (fun w hw h => (s238_of_cls_single hc hsub hw).2.2 h) u ?_
    rcases s238_mem_Q.1 hu with h1 | h1 | rfl | rfl | rfl | h1
    · rw [hπ, s238_cls_D hc h1]; rfl
    · rw [hπ, s238_cls_E hc h1]; rfl
    · rw [hπ, s238_cls_r, hB.rb]; rfl
    · rw [hπ, s238_cls_c hc, hB.cbE u (by simp) b (mem_insert_self _ _)]; rfl
    · rw [hπ, s238_cls_b hc, hB.cbE u (by simp) u (mem_insert_self _ _)]; rfl
    · rw [hπ, s238_cls_K hsub h1]; rfl
  · -- into a `D`-class
    have hin : ∀ w ∈ Q, π w = .d i → w ∈ D0 := fun w hw h => (s238_of_cls_D hc hsub hw h).1
    rcases s238_mem_Q.1 hu with h1 | h1 | rfl | rfl | rfl | h1
    · exact hfalse (s238_cls_D hc h1) rfl fun w hw h =>
        hB.noD u (hD0 h1) w (mem_insert_of_mem (hin w hw h))
    · exact hfalse (s238_cls_E hc h1) rfl fun w hw h =>
        hB.noD u (hE0 h1) w (mem_insert_of_mem (hin w hw h))
    · rcases Bool.eq_false_or_eq_true fD with hfD | hfD
      · exact hfalse s238_cls_r (by rw [hfD]; rfl) fun w hw h => hB.rD1 hfD w (hin w hw h)
      · refine htrue s238_cls_r (by rw [hfD]; rfl) ?_
        rcases hB.rD0 hfD with h | h
        · obtain ⟨d, hd, hcl, hx⟩ := hND u h i
          exact ⟨d, s238_mem_Q.2 (Or.inl hd), hcl, hx⟩
        · obtain ⟨d, hd, hcl⟩ := hne (.d i)
          exact ⟨d, hd, hcl, h d (hin d hd hcl)⟩
    · exact hfalse (s238_cls_c hc) rfl fun w hw h =>
        hB.noD u hcc w (mem_insert_of_mem (hin w hw h))
    · exact hfalse (s238_cls_b hc) rfl fun w hw h =>
        hB.noD u hbb w (mem_insert_of_mem (hin w hw h))
    · exact hfalse (s238_cls_K hsub h1) rfl fun w hw h =>
        (s238_mem_KS.1 h1).2.2 w (hin w hw h)
  · -- into an `E`-class
    have hin : ∀ w ∈ Q, π w = .e i → w ∈ E0 := fun w hw h => (s238_of_cls_E hc hsub hw h).1
    have hget : ∀ u ∈ XE ∪ Ks, ∃ w ∈ Q, π w = .e i ∧ x (u, w) = true := fun u hu => by
      obtain ⟨e, he, hcl, hx⟩ := hNE u hu i
      exact ⟨e, s238_mem_Q.2 (Or.inr (Or.inl (mem_sdiff.1 he).1)), hcl, hx⟩
    rcases s238_mem_Q.1 hu with h1 | h1 | rfl | rfl | rfl | h1
    · exact htrue (s238_cls_D hc h1) rfl
        (hget u (mem_union_left _ (hXE (mem_union_left _ h1))))
    · exact htrue (s238_cls_E hc h1) rfl
        (hget u (mem_union_left _ (hXE (mem_union_right _ h1))))
    · rcases Bool.eq_false_or_eq_true fE with hfE | hfE
      · exact hfalse s238_cls_r (by rw [hfE]; rfl) fun w hw h => hB.rE1 hfE w (hin w hw h)
      · exact htrue s238_cls_r (by rw [hfE]; rfl) (hget u (mem_union_left _ (hB.rE0 hfE)))
    · exact hfalse (s238_cls_c hc) rfl fun w hw h =>
        hB.cbE u (by simp) w (mem_insert_of_mem (hin w hw h))
    · exact hfalse (s238_cls_b hc) rfl fun w hw h =>
        hB.cbE u (by simp) w (mem_insert_of_mem (hin w hw h))
    · exact htrue (s238_cls_K hsub h1) rfl (hget u (mem_union_right _ h1))
  · -- into a `K`-class
    have hget : ∃ w ∈ Q, π w = .k i ∧ x (u, w) = true := by
      obtain ⟨v, hv, hcl, hx⟩ := hNK u hu i
      exact ⟨v, mem_union_right _ hv, hcl, hx⟩
    rcases s238_mem_Q.1 hu with h1 | h1 | rfl | rfl | rfl | h1
    · exact htrue (s238_cls_D hc h1) rfl hget
    · exact htrue (s238_cls_E hc h1) rfl hget
    · exact htrue s238_cls_r rfl hget
    · exact htrue (s238_cls_c hc) rfl hget
    · exact htrue (s238_cls_b hc) rfl hget
    · exact htrue (s238_cls_K hsub h1) rfl hget

/-- A point of `Q` in a `K`-class lies in `Ks`. -/
lemma s238sg_of_cls_K (hc : s238_Cf D0 E0 r c b) (hKs : Ks ⊆ s238_T D0 E0 r c b) {u : Fin n}
    {i : Bool × Bool} (hu : u ∈ s238_Q D0 E0 r c b Ks)
    (h : s238_cls D0 E0 r c b Ks x u = .k i) : u ∈ Ks ∧ s230_pat r b x u = i := by
  rcases s238_mem_Q.1 hu with h1 | h1 | rfl | rfl | rfl | h1
  · rw [s238_cls_D hc h1] at h; cases h
  · rw [s238_cls_E hc h1] at h; cases h
  · rw [s238_cls_r] at h; cases h
  · rw [s238_cls_c hc] at h; cases h
  · rw [s238_cls_b hc] at h; cases h
  · rw [s238_cls_K hKs h1] at h; exact ⟨h1, s238_C.k.inj h⟩

lemma s238sg_dev {X N k : ℕ} (h : |(X : ℝ) - N / 4| < (k : ℝ) / 48) :
    12 * N < 48 * X + k ∧ 48 * X < 12 * N + k := by
  rw [abs_lt] at h
  obtain ⟨h1, h2⟩ := h
  constructor
  · have : (12 * N : ℝ) < 48 * X + k := by linarith
    exact_mod_cast this
  · have : (48 * X : ℝ) < 12 * N + k := by linarith
    exact_mod_cast this

/-- **The labels that occur are those of `σ_x`** (the book's proof of (c), deterministic part). -/
theorem s238sg_labs_eq (hc : s238_Cf D0 E0 r c b) {k l smin : ℕ} (hD : D0.card = k - 1)
    (hE : E0.card = k + l) (hkl : 60 * l + 1000 ≤ k)
    (hrow : ∀ v ∈ s238_T D0 E0 r c b, s238_RowOK D0 E0 c v x)
    (hC : s238sg_ConcB D0 E0 Em r c b smin (17 * k / 10) (23 * k / 10) (k - 18) (k + l + 30)
      ((k : ℝ) / 48) (s238_KS D0 E0 r c b x) x)
    (hG : s238_GoodF D0 E0 Em XE XD r c b (k - 18) (s238_KS D0 E0 r c b x) x) :
    s238_SL (s238_Q D0 E0 r c b (s238_KS D0 E0 r c b x))
        (s238_cls D0 E0 r c b (s238_KS D0 E0 r c b x) x) x =
      s238_bookS (s238sg_sig (s238_Q D0 E0 r c b (s238_KS D0 E0 r c b x))
        (s238_cls D0 E0 r c b (s238_KS D0 E0 r c b x) x) (k - 18)) := by
  set Ks := s238_KS D0 E0 r c b x with hKs
  set Q := s238_Q D0 E0 r c b Ks with hQ
  set π := s238_cls D0 E0 r c b Ks x with hπ
  have hsub : Ks ⊆ s238_T D0 E0 r c b := s238_KS_sub
  obtain ⟨⟨-, -, -, hK1, hKG⟩, hBal, hK0⟩ := hC
  obtain ⟨-, hN3, hN4⟩ := hG
  -- the labels of the bulk points are admissible
  have hadm : ∀ v, v ∉ Q → s238_admL (s234_miss Q π x v) := by
    intro v hv
    obtain ⟨hT, hK⟩ := s238_mem_B.1 (s238_notMem_Q hv)
    refine (s238_Gd_iff hc hsub v).2 ?_
    rcases hrow v hT with h | h
    · exact absurd (s238_mem_KS.2 ⟨hT, h⟩) hK
    · exact h
  -- the single classes
  have hsing : ∀ (j : s238_C) (w0 : Fin n),
      (∀ u ∈ Q, π u = j → u = w0) → s238sg_cc Q π j ≤ 1 := by
    intro j w0 h
    refine card_le_one.2 fun a ha a' ha' => ?_
    obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
    obtain ⟨ha1', ha2'⟩ := mem_filter.1 ha'
    rw [h a ha1 ha2, h a' ha1' ha2']
  have hr := hsing .r r fun u hu h => (s238_of_cls_single hc hsub hu).1 h
  have hcc := hsing .c c fun u hu h => (s238_of_cls_single hc hsub hu).2.1 h
  have hbb := hsing .b b fun u hu h => (s238_of_cls_single hc hsub hu).2.2 h
  -- the class sizes
  have ecD : ∀ i, s238sg_cc Q π (.d i) = s230sg_cls D0 (s230_pat r b x) i := by
    intro i
    unfold s238sg_cc s230sg_cls
    congr 1
    ext u
    simp only [mem_filter]
    constructor
    · rintro ⟨hu, h⟩; exact s238_of_cls_D hc hsub hu h
    · rintro ⟨hu, h⟩
      exact ⟨s238_mem_Q.2 (Or.inl hu), by rw [hπ, s238_cls_D hc hu, h]⟩
  have ecE : ∀ i, s238sg_cc Q π (.e i) = s230sg_cls E0 (s230_pat r b x) i := by
    intro i
    unfold s238sg_cc s230sg_cls
    congr 1
    ext u
    simp only [mem_filter]
    constructor
    · rintro ⟨hu, h⟩; exact s238_of_cls_E hc hsub hu h
    · rintro ⟨hu, h⟩
      exact ⟨s238_mem_Q.2 (Or.inr (Or.inl hu)), by rw [hπ, s238_cls_E hc hu, h]⟩
  have ecK : ∀ i, s238sg_cc Q π (.k i) = s230sg_cls Ks (s230_pat r b x) i := by
    intro i
    unfold s238sg_cc s230sg_cls
    congr 1
    ext u
    simp only [mem_filter]
    constructor
    · rintro ⟨hu, h⟩; exact s238sg_of_cls_K hc hsub hu h
    · rintro ⟨hu, h⟩
      refine ⟨s238_mem_Q.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hu))))), ?_⟩
      rw [hπ, s238_cls_K hsub hu, h]
  have hB : ∀ i, (k / 5 ≤ s238sg_cc Q π (.d i) ∧ s238sg_cc Q π (.d i) ≤ 3 * k / 10) ∧
      (k / 5 ≤ s238sg_cc Q π (.e i) ∧ s238sg_cc Q π (.e i) ≤ 3 * k / 10) ∧
      (2 * (k / 5) ≤ s238sg_cc Q π (.k i) ∧ s238sg_cc Q π (.k i) ≤ 2 * (3 * k / 10)) := by
    intro i
    obtain ⟨h1, h2, h3⟩ := hBal i
    have d1 := s238sg_dev h1
    have d2 := s238sg_dev h2
    have d3 := s238sg_dev h3
    rw [ecD, ecE, ecK]
    rw [hD] at d1
    rw [hE] at d2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega
  exact s238sg_SL_eq hKG (by omega) hadm (fun v hv => hN3 v (s238_notMem_Q hv))
    (fun M hM h0 => by
      obtain ⟨v, hv, hl, -⟩ := hN4 M hM h0 r
      exact ⟨v, Finset.disjoint_left.1 s238_B_disj hv, hl⟩)
    hr hcc hbb hB (by omega) (by omega)

end maps

/-! ## The strengthened good event -/

/-- The strengthened good event of a core with the point `r`. -/
def s238sg_GoodR (fD fE : Bool) (j smin h0 h1 s0 s1 : ℕ) (tb : ℝ) (ω : Fin 4 → Finset (Fin n))
    (r c b : Fin n) (x : s234_St n) : Prop :=
  s238_Core (ω 0) (ω 1) r c b (s238_AR fD fE j ω r c b) x ∧
  s238sg_ConcB (ω 0) (ω 1) (s238_Em j (ω 1)) r c b smin h0 h1 s0 s1 tb
    (s238_KS (ω 0) (ω 1) r c b x) x ∧
  s238_GoodF (ω 0) (ω 1) (s238_Em j (ω 1)) (s238_XE fE ω r) (s238_XD fE r) r c b s0
    (s238_KS (ω 0) (ω 1) r c b x) x

/-- The strengthened good event of a core. -/
def s238sg_Good (fD fE : Bool) (j smin h0 h1 s0 s1 : ℕ) (tb : ℝ) (ω : Fin 4 → Finset (Fin n))
    (x : s234_St n) : Prop :=
  ∃ r c b, ω 2 = {c} ∧ ω 3 = {b} ∧ r ∉ s062U ω ∧
    s238sg_GoodR fD fE j smin h0 h1 s0 s1 tb ω r c b x

/-- The bound for the failure of the strengthened shape conditions. -/
noncomputable def s238sg_delta (n k m w smin h1 s0 s1 : ℕ) (s ε tb : ℝ) : ℝ :=
  ((n - (k + m) - 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (k - 1 + 1) / s238_rhoK k m) / s ^ 2 +
    ((12 * (smin : ℝ) + 32768 * ((s1 - s0 : ℕ) : ℝ)) * (2 / w) +
      (((k - 1 : ℕ) : ℝ) + ((m - 1 : ℕ) : ℝ) + h1) / tb ^ 2) + ε

section good

variable {k m j smin h0 h1 s0 s1 : ℕ} {tb : ℝ} {ω : Fin 4 → Finset (Fin n)} {fD fE : Bool}

/-- **On the strengthened good event the frame maps onto the book's `𝓗^τ_{σ,f}`.** -/
theorem s238sg_Good_maps {l : ℕ} (hω : ω ∈ s062Cfg n (s235_sz k (k + l + 1)))
    (hf : ¬ (fD = true ∧ fE = true)) (hkl : 60 * l + 1000 ≤ k) {x : s234_St n}
    (h : s238sg_Good fD fE j smin (17 * k / 10) (23 * k / 10) (k - 18) (k + l + 30)
      ((k : ℝ) / 48) ω x) :
    ∃ (fC fB fr : Bool) (σ : s238sg_Tri → Bool),
      MapsOnto (fun u v : Fin n => x (u, v) = true) (s238_H fD fE fC fB fr (s238_bookS σ)) := by
  obtain ⟨r, c, b, hc, hb, hr, hCore, hConc, hGood⟩ := h
  have hW : s238_W0 k (k + l + 1) ω r c b := ⟨hω, hc, hb, hr⟩
  have hD := s235_card0 hω
  have hE : (ω 1).card = k + l := by rw [s235_card1 hω]; omega
  obtain ⟨-, hM⟩ := s238sg_good_maps (s238_cf hW) s238_XE_sup (s238_base hW hf hCore.1)
    hCore.2 hConc.1 hGood
  rw [s238sg_labs_eq (s238_cf hW) hD hE hkl hCore.2 hConc hGood] at hM
  exact ⟨_, _, _, _, hM⟩

/-- The good event implies the event `F_ω` of Theorem 235. -/
lemma s238sg_Good_holds (hω : ω ∈ s062Cfg n (s235_sz k m)) {x : s234_St n}
    (h : s238sg_Good fD fE j smin h0 h1 s0 s1 tb ω x) : (s235_spec ω).Holds x := by
  obtain ⟨r, c, b, hc, hb, hr, hCore, -, -⟩ := h
  have hW : s238_W0 k m ω r c b := ⟨hω, hc, hb, hr⟩
  rw [s235_holds_iff]
  refine ⟨⟨fun i hi => absurd hi (notMem_empty _), fun i hi => s238_AR_neg hW hCore.1 hi⟩,
    fun v hv ρ _ => ?_⟩
  have hvU : v ∉ s062U ω := (mem_sdiff.1 hv).2
  have hmem : ∀ d, d ∈ s235_D ω → x (v, d) = true → ∃ i ∈ ((s235_spec ω).req ρ).H v,
      x i = true := fun d hd hx => ⟨(v, d), by
    change (v, d) ∈ ({v} : Finset (Fin n)) ×ˢ s235_D ω
    exact mem_product.2 ⟨mem_singleton_self _, hd⟩, hx⟩
  have hcD : c ∈ s235_D ω := s235_mem_D.2 (Or.inr (by rw [hc]; exact mem_singleton_self _))
  by_cases hvr : v = r
  · subst hvr
    exact hmem c hcD (s238_AR_true hCore.1 (s238_mem_Zp.2 (Or.inl rfl)))
  · have hvT : v ∈ s238_T (ω 0) (ω 1) r c b :=
      mem_compl.2 fun hU => ((s238_mem_U' hW).1 hU).elim hvr hvU
    rcases hCore.2 v hvT with hK | hG
    · exact hmem c hcD hK.1
    · obtain ⟨d, hd, hx⟩ := hG.1
      exact hmem d (s235_mem_D.2 (Or.inl hd)) hx

/-- **The probability of the good event.** -/
theorem s238sg_pr_good (hω : ω ∈ s062Cfg n (s235_sz k m)) (hf : ¬ (fD = true ∧ fE = true))
    (hk : 2 ≤ k) (hkm : k ≤ m) (hn : k + m + 2 ≤ n) (hj : j + k = m + 1) {w : ℕ}
    {s ε : ℝ} (htb : 0 < tb) (hw : 0 < w)
    (hD : 16 * w ^ 2 ≤ k - 2) (hK : 16 * w ^ 2 ≤ h0) (hs1 : s1 ≤ h0)
    (hs0 : 3 ≤ s0) (hsmin : 1 ≤ smin) (hs : 0 < s)
    (hμ0 : (h0 : ℝ) + s ≤
      ((n - (k + m) - 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (k - 1 + 1) / s238_rhoK k m))
    (hμ1 : ((n - (k + m) - 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (k - 1 + 1) / s238_rhoK k m) + s ≤ h1)
    (hε0 : 0 ≤ ε)
    (hε : ∀ bb kk : ℕ, bb + kk = n - (k + m) - 1 → kk ≤ h1 →
      s238_gK k m ^ bb * ((4 * (((k + m : ℕ) : ℝ) + kk) + 4 +
        4 * (((k + m + 1 : ℕ) : ℝ) + kk)) * (1 / 2 : ℝ) ^ smin) +
        s238_eps3 n bb s0 s1 (s238_gK k m) ≤ s238_gK k m ^ bb * ε) :
    ((n - (k + m) : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ ((k + m) * k + 2 * m + (m + 2)) *
        s238_rhoK k m ^ (n - (k + m) - 1 - 1) *
        (s238_rhoK k m * (1 - s238sg_delta n k m w smin h1 s0 s1 s ε tb) -
          ((n - (k + m) - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m + 2))) ≤
      pr (1 / 2) (s238sg_Good fD fE j smin h0 h1 s0 s1 tb ω) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  obtain ⟨c, hc⟩ := card_eq_one.1 (s235_card2 hω)
  obtain ⟨b, hb⟩ := card_eq_one.1 (s235_card3 hω)
  set R := (s062U ω)ᶜ with hR
  have hRcard : R.card = n - (k + m) := by
    rw [hR, card_compl, s235_card_U hω (by omega) (by omega), Fintype.card_fin]
  set G : Fin n → s234_St n → Prop := fun r =>
    s238sg_GoodR fD fE j smin h0 h1 s0 s1 tb ω r c b with hG
  have hstep : pr (1 / 2) (fun x => ∃ r ∈ R, G r x) ≤
      pr (1 / 2) (s238sg_Good fD fE j smin h0 h1 s0 s1 tb ω) :=
    pr_mono hp hp1 fun x ⟨r, hr, h⟩ => ⟨r, c, b, hc, hb, mem_compl.1 hr, h⟩
  refine le_trans ?_ ((s238_bonferroni R G).trans hstep)
  set ρ := s238_rhoK k m with hρ
  set PA : ℝ := (1 / 2 : ℝ) ^ ((k + m) * k + 2 * m + (m + 2)) with hPA
  set t := n - (k + m) - 1 with ht
  have ht1 : t = (t - 1) + 1 := by omega
  have hterm : ∀ r ∈ R, PA * ρ ^ (t - 1) *
      (ρ * (1 - s238sg_delta n k m w smin h1 s0 s1 s ε tb) - (t : ℝ) * (1 / 2 : ℝ) ^ (m + 2)) ≤
      pr (1 / 2) (G r) - ∑ r' ∈ R.erase r, pr (1 / 2) (fun x => G r x ∧ G r' x) := by
    intro r hr
    have hW : s238_W0 k m ω r c b := ⟨hω, hc, hb, mem_compl.1 hr⟩
    have hcf := s238_cf hW
    have hok := s238_aok (j := j) (fD := fD) (fE := fE) hW
    have hA : Dep (s238_AR fD fE j ω r c b) ↑(s238_KA fD fE j ω r c b) :=
      s238_dep_allEq _ _
    have h0c := s235_card0 hω
    have h1c := s235_card1 hω
    have hTc := s238_card_T hW (by omega) (by omega)
    have hgeq : s238_g (ω 0) (ω 1) = s238_gK k m := by
      unfold s238_g s238_gK; rw [h0c, h1c]
    have hkeq : s238_kap (ω 0) = (1 / 2 : ℝ) ^ (k - 1 + 1) := by
      unfold s238_kap; rw [h0c]
    have hρeq : s238_rho (ω 0) (ω 1) = ρ := by
      unfold s238_rho; rw [hgeq, hkeq, hρ]; rfl
    have hPAr := s238_pr_AR hW hf hk hkm hj
    have hCore : pr (1 / 2) (s238_Core (ω 0) (ω 1) r c b (s238_AR fD fE j ω r c b)) =
        PA * ρ ^ t := by
      rw [s238_pr_Core hcf _ hA hok.sub, hPAr, hρeq, hTc]
    -- the shape conditions
    have hEmc : (ω 1 \ s238_Em j (ω 1)).card = k - 2 := by
      have h1 := card_sdiff_add_card_eq_card (s238_Em_sub j (ω 1))
      have h2 := s238_Em_card (j := j) (E := ω 1) (by omega)
      omega
    have hXEc : ((s238_XE fE ω r).card : ℝ) ≤ ((k + m : ℕ) : ℝ) := by
      have h1 : (s238_XE fE ω r).card ≤ (ω 0 ∪ ω 1).card + 1 := by
        unfold s238_XE
        refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
        cases fE <;> simp
      have h2 := card_union_le (ω 0) (ω 1)
      exact_mod_cast (by omega : (s238_XE fE ω r).card ≤ k + m)
    have hXDc : ((s238_XD fE r).card : ℝ) ≤ 1 := by
      have : (s238_XD fE r).card ≤ 1 := by
        unfold s238_XD; cases fE <;> simp
      exact_mod_cast this
    have hUc := s238_card_U hW (by omega : 1 ≤ k) (by omega : 1 ≤ m)
    have hfail := s238sg_shape_fail hcf (s238_AR fD fE j ω r c b) hA hok htb hw
      (by rw [h0c]; omega) (by rw [hEmc]; exact hD) hK hs1 hs0 hsmin hs
      (by rw [hTc, hkeq, hρeq]; exact hμ0) (by rw [hTc, hkeq, hρeq]; exact hμ1) hε0
      (by
        intro bb kk hbk hkk
        rw [hTc] at hbk
        rw [hgeq, hUc]
        refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_
          (by positivity)) (pow_nonneg (by rw [← hgeq]; exact s238_g_nonneg) _)) le_rfl)
          (hε bb kk hbk hkk)
        linarith) (h1 := h1)
    rw [hTc, hkeq, hρeq, hCore, h0c, h1c] at hfail
    have hsum := s230_pr_or_disj
      (A := fun x : s234_St n => G r x)
      (B := fun x : s234_St n => s238_Core (ω 0) (ω 1) r c b (s238_AR fD fE j ω r c b) x ∧
        ¬ (s238sg_ConcB (ω 0) (ω 1) (s238_Em j (ω 1)) r c b smin h0 h1 s0 s1 tb
            (s238_KS (ω 0) (ω 1) r c b x) x ∧
          s238_GoodF (ω 0) (ω 1) (s238_Em j (ω 1)) (s238_XE fE ω r) (s238_XD fE r) r c b s0
            (s238_KS (ω 0) (ω 1) r c b x) x))
      (fun x ⟨h1, h2⟩ => h2.2 h1.2)
    rw [pr_congr (fun x : s234_St n => (by
      rw [hG]; unfold s238sg_GoodR; tauto :
      (G r x ∨ (s238_Core (ω 0) (ω 1) r c b (s238_AR fD fE j ω r c b) x ∧
        ¬ (s238sg_ConcB (ω 0) (ω 1) (s238_Em j (ω 1)) r c b smin h0 h1 s0 s1 tb
            (s238_KS (ω 0) (ω 1) r c b x) x ∧
          s238_GoodF (ω 0) (ω 1) (s238_Em j (ω 1)) (s238_XE fE ω r) (s238_XD fE r) r c b s0
            (s238_KS (ω 0) (ω 1) r c b x) x))) ↔
      s238_Core (ω 0) (ω 1) r c b (s238_AR fD fE j ω r c b) x)), hCore] at hsum
    -- pairs
    have hpair : ∀ r' ∈ R.erase r, pr (1 / 2) (fun x => G r x ∧ G r' x) ≤
        PA * ρ ^ (t - 1) * (1 / 2 : ℝ) ^ (m + 2) := by
      intro r' hr'
      have hne : r' ≠ r := ne_of_mem_erase hr'
      have hr'U : r' ∉ s062U ω := mem_compl.1 (mem_of_mem_erase hr')
      have hW' : s238_W0 k m ω r' c b := ⟨hω, hc, hb, hr'U⟩
      have hr'T : r' ∈ s238_T (ω 0) (ω 1) r c b :=
        mem_compl.2 fun hU => ((s238_mem_U' hW).1 hU).elim hne hr'U
      have e := s238_pr_prod hcf (s238_AR fD fE j ω r c b) (s238_Mk fD fE j ω r' c b) hA
        hok.sub ((s238_T (ω 0) (ω 1) r c b).erase r') (erase_subset _ _)
        ↑(s238_KM fD fE j ω r' c b) (s238_dep_allEq _ _) (fun p hp hpA => by
          have hp1 : p.1 = r' := mem_singleton.1 (mem_product.1 (mem_coe.1 hp)).1
          rcases mem_union.1 (mem_coe.1 hpA) with h | h
          · rcases (s238_mem_Neg hW).1 h with ⟨h3, -⟩ | ⟨h3 | h3, -⟩
            · exact hr'U (hp1 ▸ h3)
            · exact (s238_cf hW').hrc (hp1.symm.trans h3)
            · exact (s238_cf hW').hrb (hp1.symm.trans h3)
          · exact hne (hp1.symm.trans (mem_singleton.1 (mem_product.1 h).1)))
        (fun p hp => Or.inl fun hm =>
          (ne_of_mem_erase hm) (mem_singleton.1 (mem_product.1 (mem_coe.1 hp)).1))
      rw [card_erase_of_mem hr'T, hTc, hPAr, hρeq, s238_pr_Mk hW' hf hk hkm hj] at e
      rw [← e]
      refine pr_mono hp hp1 fun x ⟨h1, h2⟩ => ⟨h1.1.1, fun w hw => h1.1.2 w
        (mem_of_mem_erase hw), s238_AR_Mk h2.1.1⟩
    have hsumpair : ∑ r' ∈ R.erase r, pr (1 / 2) (fun x => G r x ∧ G r' x) ≤
        (t : ℝ) * (PA * ρ ^ (t - 1) * (1 / 2 : ℝ) ^ (m + 2)) := by
      refine (Finset.sum_le_sum hpair).trans (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul, card_erase_of_mem hr, hRcard]
    have hρt : ρ ^ t = ρ ^ (t - 1) * ρ := by rw [← pow_succ, ← ht1]
    rw [hρt] at hsum hfail
    unfold s238sg_delta
    rw [← hρ, ← ht]
    have hmain : PA * (ρ ^ (t - 1) * ρ) * (1 - ((t : ℝ) * ((1 / 2 : ℝ) ^ (k - 1 + 1) / ρ) /
        s ^ 2 + ((12 * (smin : ℝ) + 32768 * ((s1 - s0 : ℕ) : ℝ)) * (2 / w) +
          (((k - 1 : ℕ) : ℝ) + ((m - 1 : ℕ) : ℝ) + h1) / tb ^ 2) + ε)) ≤
        pr (1 / 2) (G r) := by linarith
    linarith
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum hterm)
  rw [Finset.sum_const, nsmul_eq_mul, hRcard]

end good

/-! ## The count of the strengthened good cores -/

/-- `W`: the number of good cores. -/
noncomputable def s238sg_W (fD fE : Bool) (j smin h0 h1 s0 s1 : ℕ) (tb : ℝ) (n k m : ℕ)
    (x : s234_St n) : ℝ :=
  gsm_W (s062Cfg n (s235_sz k m)) (fun _ => (1 : ℝ))
    (fun ω => s238sg_Good fD fE j smin h0 h1 s0 s1 tb ω) x

section count

variable {fD fE : Bool} {j smin h0 h1 s0 s1 k m : ℕ} {tb : ℝ}

lemma s238sg_W_nonneg (x : s234_St n) : 0 ≤ s238sg_W fD fE j smin h0 h1 s0 s1 tb n k m x :=
  gsm_W_nonneg (fun _ _ => zero_le_one) _ x

lemma s238sg_W_le_Y (x : s234_St n) :
    s238sg_W fD fE j smin h0 h1 s0 s1 tb n k m x ≤ s235_Y n k m x := by
  classical
  unfold s238sg_W s235_Y gsm_W
  refine Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left ?_ zero_le_one
  unfold ind
  by_cases h : s238sg_Good fD fE j smin h0 h1 s0 s1 tb ω x
  · simp only [h, s238sg_Good_holds hω h, ↓reduceIte, le_refl]
  · simp only [h, ↓reduceIte]; split_ifs <;> norm_num

/-- **Paley–Zygmund** for `W`, with the second moment of `Y`. -/
theorem s238sg_pz :
    ex (1 / 2) (s238sg_W fD fE j smin h0 h1 s0 s1 tb n k m) ^ 2 ≤
      ex (1 / 2) (fun x => s235_Y n k m x ^ 2) *
        pr (1 / 2) (fun x => s238sg_W fD fE j smin h0 h1 s0 s1 tb n k m x ≠ 0) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  refine (gsm_pz hp hp1 (s238sg_W fD fE j smin h0 h1 s0 s1 tb n k m)).trans ?_
  refine mul_le_mul_of_nonneg_right (ex_mono hp hp1 fun x => ?_) (pr_nonneg hp hp1 _)
  exact pow_le_pow_left₀ (s238sg_W_nonneg x) (s238sg_W_le_Y x) 2

/-- The first moment of `W`. -/
lemma s238sg_ex_W_ge {c : ℝ}
    (h : ∀ ω ∈ s062Cfg n (s235_sz k m),
      c ≤ pr (1 / 2) (s238sg_Good fD fE j smin h0 h1 s0 s1 tb ω)) :
    ((s062Cfg n (s235_sz k m)).card : ℝ) * c ≤
      ex (1 / 2) (s238sg_W fD fE j smin h0 h1 s0 s1 tb n k m) := by
  unfold s238sg_W
  rw [gsm_ex_W, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun ω hω => by rw [one_mul]; exact h ω hω

end count


/-! ## The limit -/

open Real

section lim

variable {k l m : ℕ}

lemma s238sg_aux1 {x k : ℝ} (hk : 2048 ≤ k) (hx : x ≤ 128 / 63 * k) :
    x / (k / 4) ^ 2 ≤ 1 / 32 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma s238sg_aux5 {x k : ℝ} (hk : 442368 ≤ k) (hx : x ≤ 6 * k) :
    x / (k / 48) ^ 2 ≤ 1 / 32 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- **Every core is good (strengthened) with probability at least `π e^{-16}/32`.** -/
theorem s238sg_good_ge {fD fE : Bool} (hf : ¬ (fD = true ∧ fE = true)) (hk : 64 ≤ k)
    (hl1 : 2 ^ l ≤ k) (hl2 : k < 2 ^ (l + 1)) (hl60 : 60 ≤ l) (hm : m = k + l + 1)
    (hn : n = k * 2 ^ (k + 1)) {ω : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s235_sz k m)) :
    s235_pi n k m * (exp (-16) / 32) ≤
      pr (1 / 2) (s238sg_Good fD fE (l + 2) (2 * l + 16) (17 * k / 10) (23 * k / 10) (k - 18)
        (k + l + 30) ((k : ℝ) / 48) ω) := by
  have hlk : l < k := lt_of_lt_of_le (Nat.lt_two_pow_self) hl1
  have hlog := s238_log_big l hl60
  have hsq : l + 49 ≤ (l + 49) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hkbig : 2 ^ 46 * (l + 49) ^ 2 + 2 ≤ k := hlog.trans hl1
  have hk1024 : 1024 ≤ k := by omega
  have hnc := s229b_n_cast hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkR : (1024 : ℝ) ≤ k := by exact_mod_cast hk1024
  have h2k : 64 ≤ 2 ^ k := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hP : 64 * k ≤ k * 2 ^ k := by nlinarith
  have hn2 : n = 2 * (k * 2 ^ k) := by rw [hn, pow_succ]; ring
  have hnn : k + m + 2 ≤ n := by omega
  obtain ⟨hg1, hg2, hρ1, hρ2, hρ5⟩ := s238_rho_bounds (k := k) (m := m) (by omega) (by omega)
  obtain ⟨hμa, hμb⟩ := s238_mu_bounds (n := n) (m := m) hk hl1 hm hn
  obtain ⟨ha1, ha2⟩ := s238_a_bounds (n := n) (m := m) hl1 hl2 hm hn
  -- the parameters
  have hw : 0 < 2 ^ 21 * (l + 49) := by positivity
  have hw2 : 16 * (2 ^ 21 * (l + 49)) ^ 2 = 2 ^ 46 * (l + 49) ^ 2 := by ring
  have hμ0 : ((17 * k / 10 : ℕ) : ℝ) + (k : ℝ) / 4 ≤
      ((n - (k + m) - 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (k - 1 + 1) / s238_rhoK k m) := by
    have h := (Nat.cast_div_le : ((17 * k / 10 : ℕ) : ℝ) ≤ ((17 * k : ℕ) : ℝ) / ((10 : ℕ) : ℝ))
    push_cast at h
    linarith
  have hμ1 : ((n - (k + m) - 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (k - 1 + 1) / s238_rhoK k m) +
      (k : ℝ) / 4 ≤ ((23 * k / 10 : ℕ) : ℝ) := by
    have h : 23 * k ≤ 10 * (23 * k / 10) + 9 := by omega
    have h' : (23 : ℝ) * k ≤ 10 * ((23 * k / 10 : ℕ) : ℝ) + 9 := by exact_mod_cast h
    linarith
  have hgood := s238sg_pr_good (fD := fD) (fE := fE) (j := l + 2) (smin := 2 * l + 16)
    (h0 := 17 * k / 10) (h1 := 23 * k / 10) (s0 := k - 18) (s1 := k + l + 30)
    (tb := (k : ℝ) / 48) hω hf (by omega) (by omega) hnn (by omega)
    (w := 2 ^ 21 * (l + 49)) (s := (k : ℝ) / 4) (ε := 1 / 16) (by positivity) hw
    (by rw [hw2]; omega) (by rw [hw2]; omega) (by omega) (by omega) (by omega) (by positivity)
    hμ0 hμ1 (by norm_num)
    (fun bb kk hbk hkk => s238_eps_le hk hl1 hl2 hm hn bb kk hbk (by omega))
  refine le_trans ?_ hgood
  -- abbreviations
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = s238_rhoK k m := ⟨_, rfl⟩
  obtain ⟨t, htdef⟩ : ∃ t : ℕ, t = n - (k + m) - 1 := ⟨_, rfl⟩
  obtain ⟨N', hNdef⟩ : ∃ N' : ℕ, N' = n - (k + m) := ⟨_, rfl⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = s238sg_delta n k m (2 ^ 21 * (l + 49)) (2 * l + 16)
    (23 * k / 10) (k - 18) (k + l + 30) ((k : ℝ) / 4) (1 / 16) ((k : ℝ) / 48) := ⟨_, rfl⟩
  rw [← hρdef] at hρ1 hρ2 hρ5 hμa hμb ⊢
  rw [← htdef] at hμa hμb ⊢
  rw [← hNdef, ← hδdef]
  have ht1 : t + 1 = N' := by omega
  -- `δ ≤ 3/16`
  have hδ : δ ≤ 3 / 16 := by
    rw [hδdef]
    unfold s238sg_delta
    rw [← hρdef, ← htdef]
    have e1 : k + l + 30 - (k - 18) = l + 48 := by omega
    rw [e1]
    have hT1 := s238sg_aux1 (by exact_mod_cast (by omega : 2048 ≤ k)) hμb
    have hT2 := s238_aux2 l
    have hnum : ((k - 1 : ℕ) : ℝ) + ((m - 1 : ℕ) : ℝ) + ((23 * k / 10 : ℕ) : ℝ) ≤ 6 * k := by
      have : k - 1 + (m - 1) + 23 * k / 10 ≤ 6 * k := by omega
      exact_mod_cast this
    have hT3 := s238sg_aux5 (by exact_mod_cast (by omega : 442368 ≤ k)) hnum
    linarith
  -- the bracket
  have hM2 : (1 / 2 : ℝ) ^ (m + 2) = (1 / 2 : ℝ) ^ m * (1 / 4) := by rw [pow_add]; norm_num
  have hm0 : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
  have htn : (t : ℝ) ≤ n := by
    have : t ≤ n := by omega
    exact_mod_cast this
  have hBr : 1 / 4 ≤ ρ * (1 - δ) - (t : ℝ) * (1 / 2 : ℝ) ^ (m + 2) := by
    rw [hM2]
    rw [← mul_assoc]
    exact s238_aux3 hρ1 hδ (mul_le_mul_of_nonneg_right htn hm0.le) ha2
  -- `N' 2^{-(m+2)} ≥ 1/8`
  have hNM : 1 / 8 ≤ (N' : ℝ) * (1 / 2 : ℝ) ^ (m + 2) := by
    rw [hM2]
    have hN2 : (n : ℝ) ≤ 2 * N' := by
      have : n ≤ 2 * N' := by omega
      exact_mod_cast this
    exact s238_aux4 hm0.le hN2 ha1
  -- `ρ^{t-1} ≥ (1 - 2^{-k})^{N'} e^{-16}`
  have hm2 : m - 2 + 2 = m := by omega
  have hc := s230_cprime (j := m - 2) hk hl1 hl2 (by omega) hn
  rw [hm2, ← hNdef] at hc
  have hA1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hB1 : (1 / 2 : ℝ) ^ (m - 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hEk0 : 0 ≤ (1 - (1 / 2 : ℝ) ^ k) ^ N' := pow_nonneg (by linarith) _
  have hRt : (1 - (1 / 2 : ℝ) ^ k) ^ N' * exp (-16) ≤ ρ ^ (t - 1) := by
    have h1 : ρ ^ N' ≤ ρ ^ (t - 1) :=
      pow_le_pow_of_le_one (by linarith) hρ2 (by omega)
    have h2 : ((1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ (m - 2))) ^ N' ≤ ρ ^ N' :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) hρ5 N'
    rw [mul_pow] at h2
    exact (mul_le_mul_of_nonneg_left hc hEk0).trans (h2.trans h1)
  have hRt0 : 0 ≤ ρ ^ (t - 1) := pow_nonneg (by linarith) _
  have hNM0 : 0 ≤ (N' : ℝ) * (1 / 2 : ℝ) ^ (m + 2) := by positivity
  have hP0 : 0 ≤ (1 / 2 : ℝ) ^ ((k + m) * k + 2 * m) := by positivity
  have hexp0 : 0 < exp (-16 : ℝ) := exp_pos _
  unfold s235_pi
  rw [← hNdef, pow_add (1 / 2 : ℝ) ((k + m) * k + 2 * m) (m + 2)]
  calc (1 / 2 : ℝ) ^ ((k + m) * k + 2 * m) * (1 - (1 / 2 : ℝ) ^ k) ^ N' * (exp (-16) / 32)
      = (1 / 2 : ℝ) ^ ((k + m) * k + 2 * m) *
          (1 / 8 * ((1 - (1 / 2 : ℝ) ^ k) ^ N' * exp (-16) * (1 / 4))) := by ring
    _ ≤ (1 / 2 : ℝ) ^ ((k + m) * k + 2 * m) * ((N' : ℝ) * (1 / 2 : ℝ) ^ (m + 2) *
          (ρ ^ (t - 1) * (ρ * (1 - δ) - (t : ℝ) * (1 / 2 : ℝ) ^ (m + 2)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hNM (mul_le_mul hRt hBr (by norm_num) hRt0)
          (by positivity) hNM0) hP0
    _ = _ := by ring

end lim

section params2sg

variable {a j : ℕ}

/-- **Some strengthened good core exists with probability at least `e^{-36}/32768`**, at
`n = k 2^{k+1}`, `m = k + l + 1`. -/
theorem s238sg_W_pos (hk : 64 ≤ a + 1) (hbig : 6144 * (a + 1) ^ 6 ≤ 2 ^ (a + 1))
    (hl1 : 2 ^ l ≤ a + 1) (hl2 : a + 1 < 2 ^ (l + 1)) (hl3 : (l + 1) ^ 2 ≤ a + 1)
    (hl60 : 60 ≤ l) (hn : n = (a + 1) * 2 ^ (a + 1 + 1)) {fD fE : Bool}
    (hf : ¬ (fD = true ∧ fE = true)) :
    exp (-36) / 32768 ≤
      pr (1 / 2) (fun x => s238sg_W fD fE (l + 2) (2 * l + 16) (17 * (a + 1) / 10)
        (23 * (a + 1) / 10) (a + 1 - 18) (a + 1 + l + 30) (((a + 1 : ℕ) : ℝ) / 48) n (a + 1)
        (a + 1 + l + 1) x ≠ 0) := by
  have hl : l + 1 ≤ a + 1 := le_trans (Nat.le_self_pow (by norm_num) _) hl3
  have hl8 : l + 8 ≤ a + 1 := by
    have : l + 8 ≤ (l + 1) ^ 2 := by nlinarith
    omega
  obtain ⟨j, hj⟩ : ∃ j, a + 1 + l + 1 = j + 2 := ⟨a + 1 + l - 1, by omega⟩
  obtain ⟨i0, hi0⟩ : ∃ i0, i0 + (l + 8) = a + 1 := ⟨a + 1 - (l + 8), by omega⟩
  rw [hj]
  have hm : a + 1 + (l + 1) = j + 2 := by omega
  have hjk : j + 2 ≤ 2 * (a + 1) := by omega
  have hk1 : 1 ≤ a + 1 := by omega
  have hm1 : 1 ≤ j + 2 := by omega
  have hnn : 2 * (a + 1) + (j + 2) ≤ n := by
    have : 4 ≤ 2 ^ (a + 1 + 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (a + 1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [hn]; nlinarith
  have hfirst := s235_first (j := j) hk hbig hl1 hl3 hm hn
  have hSA := s229b_SA_le (j := j) hk hbig hl1 hjk hn hi0
  have hKF := s235_KF_le (j := j) hk hbig hl1 hl2 hjk hn hi0
  have hsec := s235_second (n := n) hk1 hm1 hnn i0
  have hpz := s238sg_pz (n := n) (fD := fD) (fE := fE) (j := l + 2) (smin := 2 * l + 16)
    (h0 := 17 * (a + 1) / 10) (h1 := 23 * (a + 1) / 10)
    (tb := ((a + 1 : ℕ) : ℝ) / 48) (s0 := a + 1 - 18) (s1 := a + 1 + l + 30) (k := a + 1)
    (m := j + 2)
  have hgood : ∀ ω ∈ s062Cfg n (s235_sz (a + 1) (j + 2)),
      s235_pi n (a + 1) (j + 2) * (exp (-16) / 32) ≤
        pr (1 / 2) (s238sg_Good fD fE (l + 2) (2 * l + 16) (17 * (a + 1) / 10)
          (23 * (a + 1) / 10) (a + 1 - 18) (a + 1 + l + 30) (((a + 1 : ℕ) : ℝ) / 48) ω) :=
      fun ω hω =>
        s238sg_good_ge hf hk hl1 hl2 hl60 (by omega) hn hω
  have hZ := s238sg_ex_W_ge hgood
  have hSA0 : 0 ≤ s229b_SA n (a + 1) (j + 2) i0 := by
    unfold s229b_SA
    refine Finset.sum_nonneg fun i _ => ?_
    have := s229b_eps_pos hk1
    have : 0 < (1 - (1 / 2 : ℝ) ^ (a + 1)) ^ (a + 1) := by positivity
    positivity
  have hkm : (((a + 1) * (j + 2) : ℕ) : ℝ) ≤ (((j + 2) * (j + 2) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right (j + 2) (by omega : a + 1 ≤ j + 2)
  have hmm : (((a + 1) * (j + 2) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j + 2) ≤ 1 := by
    have h1 : (j + 2) * (j + 2) ≤ 2 ^ (j + 2) := by
      have := s229b_sq_le_two_pow (j + 1) (by omega)
      calc (j + 2) * (j + 2) = (j + 1 + 1) ^ 2 := by ring
        _ ≤ 2 ^ (j + 1) := this
        _ ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (((j + 2) * (j + 2) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (j + 2) := by exact_mod_cast h1
    have h3 : (2 : ℝ) ^ (j + 2) * (1 / 2 : ℝ) ^ (j + 2) = 1 := by
      rw [← mul_pow]; norm_num
    have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 2) := by positivity
    nlinarith
  -- abbreviations
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = ((s062Cfg n (s235_sz (a + 1) (j + 2))).card : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨pp, hπdef⟩ : ∃ pp : ℝ, pp = s235_pi n (a + 1) (j + 2) := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = pr (1 / 2) (fun x => s238sg_W fD fE (l + 2) (2 * l + 16)
    (17 * (a + 1) / 10) (23 * (a + 1) / 10) (a + 1 - 18) (a + 1 + l + 30)
    (((a + 1 : ℕ) : ℝ) / 48) n (a + 1) (j + 2) x ≠ 0) := ⟨_, rfl⟩
  obtain ⟨S2, hS2def⟩ : ∃ S2 : ℝ, S2 = ex (1 / 2) (fun x => s235_Y n (a + 1) (j + 2) x ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨EZ, hEZdef⟩ : ∃ EZ : ℝ, EZ = ex (1 / 2) (s238sg_W fD fE (l + 2) (2 * l + 16)
    (17 * (a + 1) / 10) (23 * (a + 1) / 10) (a + 1 - 18) (a + 1 + l + 30)
    (((a + 1 : ℕ) : ℝ) / 48) n (a + 1) (j + 2)) := ⟨_, rfl⟩
  obtain ⟨SA, hSAdef⟩ : ∃ SA : ℝ, SA = s229b_SA n (a + 1) (j + 2) i0 := ⟨_, rfl⟩
  obtain ⟨KM, hKMdef⟩ : ∃ KM : ℝ, KM = (((a + 1) * (j + 2) : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨MM, hMMdef⟩ : ∃ MM : ℝ, MM = (((j + 2) * (j + 2) : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = (1 / 2 : ℝ) ^ (j + 2) := ⟨_, rfl⟩
  obtain ⟨KF, hKFdef⟩ : ∃ KF : ℝ, KF = s235_KF n (a + 1) (j + 2) i0 := ⟨_, rfl⟩
  rw [← hNdef, ← hπdef] at hfirst hsec
  rw [← hNdef, ← hπdef, ← hEZdef] at hZ
  rw [← hPdef, ← hS2def, ← hEZdef] at hpz
  rw [← hPdef]
  rw [← hS2def, ← hSAdef, ← hKMdef, ← hXdef, ← hKFdef] at hsec
  rw [← hSAdef, ← hMMdef] at hSA
  rw [← hSAdef] at hSA0
  rw [← hKMdef, ← hMMdef] at hkm
  rw [← hKMdef, ← hXdef] at hmm
  rw [← hKFdef, ← hNdef] at hKF
  have hπ0 : 0 ≤ pp := by rw [hπdef]; exact s235_pi_nonneg hk1
  have hN0 : 0 ≤ N := by rw [hNdef]; exact Nat.cast_nonneg _
  have hP0 : 0 ≤ P := by rw [hPdef]; exact pr_nonneg (by norm_num) (by norm_num) _
  have hKM0 : 0 ≤ KM := by rw [hKMdef]; exact Nat.cast_nonneg _
  clear hNdef hπdef hPdef hS2def hEZdef hSAdef hKMdef hMMdef hXdef hKFdef hgood
  -- `E[Y²] ≤ 3a + 24a²`
  have hS : S2 ≤ 3 * (N * pp) + 24 * (N * pp) ^ 2 := by
    have hKS : KM * SA ≤ 1 := (mul_le_mul_of_nonneg_right hkm hSA0).trans hSA
    have h1 : pp * (1 + KM * X + KM * SA) ≤ 3 * pp := by nlinarith
    have h2 : pp ^ 2 * KF ≤ pp ^ 2 * (24 * N) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc S2 ≤ N * (pp * (1 + KM * X + KM * SA) + pp ^ 2 * KF) := hsec
      _ ≤ N * (3 * pp + pp ^ 2 * (24 * N)) :=
          mul_le_mul_of_nonneg_left (by linarith) hN0
      _ = _ := by ring
  have hEZ : N * pp * (exp (-16) / 32) ≤ EZ := by
    calc N * pp * (exp (-16) / 32) = N * (pp * (exp (-16) / 32)) := by ring
      _ ≤ EZ := hZ
  have hmain : (N * pp * (exp (-16) / 32)) ^ 2 ≤ (3 * (N * pp) + 24 * (N * pp) ^ 2) * P := by
    calc (N * pp * (exp (-16) / 32)) ^ 2 ≤ EZ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hEZ 2
      _ ≤ S2 * P := hpz
      _ ≤ _ := mul_le_mul_of_nonneg_right hS hP0
  have hfin := s229b_final (a := N * pp) (c := exp (-16) / 32) (P := P) (e0 := exp (-4) / 8)
    (c0 := exp (-16) / 32) (by positivity) hfirst (by positivity) le_rfl hmain
  refine le_trans ?_ hfin
  have he4 : exp (-4) ≤ 1 / 13 := by
    rw [exp_neg, one_div]
    refine inv_anti₀ (by norm_num) ?_
    have := Real.quadratic_le_exp_of_nonneg (x := 4) (by norm_num)
    linarith
  have he36 : exp (-36) = exp (-4) * exp (-16) ^ 2 := by
    rw [← exp_natCast_mul, ← exp_add]; norm_num
  have hpos : 0 < exp (-4) := exp_pos _
  have hpos16 : 0 < exp (-16) := exp_pos _
  rw [le_div_iff₀ (by positivity), he36]
  have : exp (-4) * exp (-16) ^ 2 / 32768 * (3 + 24 * (exp (-4) / 8)) ≤
      exp (-4) * exp (-16) ^ 2 / 32768 * 4 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith [this]

end params2sg

end Modal.S238
