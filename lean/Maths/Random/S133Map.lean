import Maths.Random.S133Prob

/-!
# S133, part 4: the frames and the partition (step 3)

The frames of Theorem 133: a central point `none` and five points `s, c, t, u, w` of `Fin 5`
(`S133P`), whose absent arrows are exactly `s → s`, `c → s`, `t → c`, `w → u`, and `t → u`
(variant β, `vb = true`) or `u → t` (variant α, `vb = false`), and `u → u` if `lp = false`
(`s133Abs`; `S133Hyp` asks that the frame has exactly these absent arrows).

**Step 3** (`s133_map`): a configuration `ω = (S, C, T, Y)` with `G_ω` and nonempty sets gives a
surjective p-morphism onto the frame (Lemma 38, `s059_mapsOnto_toF`) with the clusters
`S, C, T, Y`, `P_w = Z(Y) \ U` (the points outside the configuration that send no arrow into
`Y`) and the rest (the cluster of the central point), on the event `s059E15831 y m` (for every
`y`-set `Y` and every point, more than `m` successors in `Z(Y)` and more than `m` outside),
with `m ≥ k + c + t + y`. This replaces the book's conditioning on `G_ω` by an event about the
graph alone, as `s059E15831` does for frame 15831; the requirement (d5) is not used here.
-/

namespace Modal.Random

open Finset Modal.S045

variable {n : ℕ}

/-- The points of the frame and the two bits. -/
structure S133P where
  s : Fin 5
  c : Fin 5
  t : Fin 5
  u : Fin 5
  w : Fin 5
  vb : Bool
  lp : Bool

/-- The absent arrows among the non-central points. -/
def s133Abs (P : S133P) (a b : Fin 5) : Prop :=
  (a = P.s ∧ b = P.s) ∨ (a = P.c ∧ b = P.s) ∨ (a = P.t ∧ b = P.c) ∨ (a = P.w ∧ b = P.u) ∨
    (P.vb = true ∧ a = P.t ∧ b = P.u) ∨ (P.vb = false ∧ a = P.u ∧ b = P.t) ∨
    (P.lp = false ∧ a = P.u ∧ b = P.u)

instance (P : S133P) (a b : Fin 5) : Decidable (s133Abs P a b) := by
  unfold s133Abs; infer_instance

/-- **The frames of Theorem 133**: central point `none`, five distinct points, and exactly the
absent arrows `s133Abs`. -/
structure S133Hyp (RF : Option (Fin 5) → Option (Fin 5) → Prop) (P : S133P) : Prop where
  cen_out : ∀ a, RF none a
  cen_in : ∀ a, RF a none
  cover : ∀ i, i = P.s ∨ i = P.c ∨ i = P.t ∨ i = P.u ∨ i = P.w
  sc : P.s ≠ P.c
  st : P.s ≠ P.t
  su : P.s ≠ P.u
  sw : P.s ≠ P.w
  ct : P.c ≠ P.t
  cu : P.c ≠ P.u
  cw : P.c ≠ P.w
  tu : P.t ≠ P.u
  tw : P.t ≠ P.w
  uw : P.u ≠ P.w
  arr : ∀ a b, RF (some a) (some b) ↔ ¬ s133Abs P a b

/-- `P_w`: the points outside the configuration that send no arrow into `Y`. -/
def s133Pw (x : Fin n × Fin n → Bool) (ω : Fin 4 → Finset (Fin n)) : Finset (Fin n) :=
  s055Z x (ω 3) \ s062U ω

/-- The clusters. -/
def s133X (P : S133P) (x : Fin n × Fin n → Bool) (ω : Fin 4 → Finset (Fin n)) (i : Fin 5) :
    Finset (Fin n) :=
  if i = P.s then ω 0 else if i = P.c then ω 1 else if i = P.t then ω 2 else if i = P.u then ω 3
    else s133Pw x ω

section map

variable {RF : Option (Fin 5) → Option (Fin 5) → Prop} {P : S133P}
  {x : Fin n × Fin n → Bool} {ω : Fin 4 → Finset (Fin n)}

lemma s133_X_s : s133X P x ω P.s = ω 0 := by simp [s133X]
lemma s133_X_c (H : S133Hyp RF P) : s133X P x ω P.c = ω 1 := by simp [s133X, H.sc.symm]
lemma s133_X_t (H : S133Hyp RF P) : s133X P x ω P.t = ω 2 := by
  simp [s133X, H.st.symm, H.ct.symm]
lemma s133_X_u (H : S133Hyp RF P) : s133X P x ω P.u = ω 3 := by
  simp [s133X, H.su.symm, H.cu.symm, H.tu.symm]
lemma s133_X_w (H : S133Hyp RF P) : s133X P x ω P.w = s133Pw x ω := by
  simp [s133X, H.sw.symm, H.cw.symm, H.tw.symm, H.uw.symm]

/-- **Step 3: a good configuration gives a partition.** -/
theorem s133_map (H : S133Hyp RF P) {k c t y m : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c) (ht : 1 ≤ t)
    (hy : 1 ≤ y) (hm : k + c + t + y ≤ m)
    (hω : ω ∈ s062Cfg n (s133D P.vb P.lp n k c t y).s) (hG : s133Good P.vb P.lp ω x)
    (hE : s059E15831 y m x) :
    Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RF := by
  classical
  obtain ⟨c0, c1, c2, c3, d01, d02, d03, d12, d13, d23⟩ := s133_cfg hω
  simp only [s133D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at c0 c1 c2 c3
  have hU : (s062U ω).card = k + c + t + y := by
    rw [s062_card_U hω]; simp [s133D, Fin.sum_univ_four]
  set X := s133X P x ω with hXdef
  have Xs : X P.s = ω 0 := s133_X_s
  have Xc : X P.c = ω 1 := s133_X_c H
  have Xt : X P.t = ω 2 := s133_X_t H
  have Xu : X P.u = ω 3 := s133_X_u H
  have Xw : X P.w = s133Pw x ω := s133_X_w H
  have hPwU : ∀ v ∈ s133Pw x ω, v ∉ s062U ω := fun v hv => (mem_sdiff.1 hv).2
  have hPwZ : ∀ v ∈ s133Pw x ω, v ∈ s055Z x (ω 3) := fun v hv => (mem_sdiff.1 hv).1
  -- the two facts from the event
  have hsuccZ : ∀ u, ∃ v ∈ s133Pw x ω, x (u, v) = true := by
    intro u
    have h1 := (hE (ω 3) c3 u).1
    by_contra hno
    push Not at hno
    have hsub : ((s055Z x (ω 3)).filter fun v => x (u, v) = true) ⊆ s062U ω := by
      intro v hv
      rw [mem_filter] at hv
      by_contra hvU
      exact hno v (mem_sdiff.2 ⟨hv.1, hvU⟩) hv.2
    have := card_le_card hsub
    omega
  have hsuccA : ∀ u, ∃ v, v ∉ s062U ω ∧ v ∉ s055Z x (ω 3) ∧ x (u, v) = true := by
    intro u
    have h2 := (hE (ω 3) c3 u).2
    by_contra hno
    push Not at hno
    have hsub : ((s055Z x (ω 3))ᶜ.filter fun v => x (u, v) = true) ⊆ s062U ω := by
      intro v hv
      rw [mem_filter, mem_compl] at hv
      by_contra hvU
      exact hno v hvU hv.1 hv.2
    have := card_le_card hsub
    omega
  -- disjointness
  have hD : ∀ a b : Fin 4, a ≠ b → Disjoint (ω a) (ω b) := (s062_mem_cfg.1 hω).2
  have hDw : ∀ a : Fin 4, Disjoint (ω a) (s133Pw x ω) := fun a =>
    Finset.disjoint_left.2 fun v hv hv' => hPwU v hv' (s062_sub_U ω a hv)
  have hX : ∀ i j, i ≠ j → Disjoint (X i) (X j) := by
    intro i j hij
    rcases H.cover i with rfl | rfl | rfl | rfl | rfl <;>
    rcases H.cover j with rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hij
    | (simp only [Xs, Xc, Xt, Xu, Xw]
       first
       | exact hD _ _ (by decide)
       | exact hDw _
       | exact (hDw _).symm)
  have e : ∀ v i, s059toF X v = some i ↔ v ∈ X i := s059toF_eq_some hX
  have eS : ∀ v, s059toF X v = some P.s ↔ v ∈ ω 0 := fun v => Xs ▸ e v P.s
  have eC : ∀ v, s059toF X v = some P.c ↔ v ∈ ω 1 := fun v => Xc ▸ e v P.c
  have eT : ∀ v, s059toF X v = some P.t ↔ v ∈ ω 2 := fun v => Xt ▸ e v P.t
  have eY : ∀ v, s059toF X v = some P.u ↔ v ∈ ω 3 := fun v => Xu ▸ e v P.u
  have eW : ∀ v, s059toF X v = some P.w ↔ v ∈ s133Pw x ω := fun v => Xw ▸ e v P.w
  have eA : ∀ v, v ∉ s062U ω → v ∉ s055Z x (ω 3) → s059toF X v = none := by
    intro v hv hz
    refine s059toF_none fun i => ?_
    rw [s133_mem_U] at hv
    push Not at hv
    rcases H.cover i with rfl | rfl | rfl | rfl | rfl
    · rw [Xs]; exact hv.1
    · rw [Xc]; exact hv.2.1
    · rw [Xt]; exact hv.2.2.1
    · rw [Xu]; exact hv.2.2.2
    · rw [Xw]; exact fun h => hz (hPwZ v h)
  have ne : ∀ Z : Finset (Fin n), 1 ≤ Z.card → Z.Nonempty := fun Z hZ => by
    rw [← Finset.card_pos]; omega
  have see : ∀ u (V : Finset (Fin n)) τ, s055Sees x u V → (∀ v ∈ V, s059toF X v = τ) →
      ∃ v, s059toF X v = τ ∧ x (u, v) = true := fun u V τ ⟨v, hv, hx⟩ hV => ⟨v, hV v hv, hx⟩
  -- the arrows of the frame
  have hRF : ∀ a b, ¬ s133Abs P a b → RF (some a) (some b) := fun a b h => (H.arr a b).2 h
  have hnRF : ∀ a b, RF (some a) (some b) → ¬ s133Abs P a b := fun a b h => (H.arr a b).1 h
  refine s059_mapsOnto_toF RF x X hX (fun i => ?_) ?_ ?_ ?_
  · rcases H.cover i with rfl | rfl | rfl | rfl | rfl
    · rw [Xs]; exact ne _ (by omega)
    · rw [Xc]; exact ne _ (by omega)
    · rw [Xt]; exact ne _ (by omega)
    · rw [Xu]; exact ne _ (by omega)
    · rw [Xw]
      obtain ⟨v0, -⟩ := ne (ω 0) (by omega)
      obtain ⟨v, hv, -⟩ := hsuccZ v0
      exact ⟨v, hv⟩
  · obtain ⟨v0, hv0⟩ := ne (ω 0) (by omega)
    obtain ⟨v, hv1, hv2, -⟩ := hsuccA v0
    exact ⟨v, (s059toF_eq_none hX v).1 (eA v hv1 hv2)⟩
  · -- no arrow where the frame has none
    intro u v h
    rcases hu : s059toF X u with _ | a
    · rw [hu] at h; exact absurd (H.cen_out _) h
    rcases hv : s059toF X v with _ | b
    · rw [hu, hv] at h; exact absurd (H.cen_in _) h
    rw [hu, hv] at h
    have hab : s133Abs P a b := by
      by_contra hab; exact h (hRF a b hab)
    have mu : u ∈ X a := (e u a).1 hu
    have mv : v ∈ X b := (e v b).1 hv
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ |
      ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
    · rw [Xs] at mu mv; exact hG.1 _ (s133_mem_A.2 (Or.inl ⟨mu, mv⟩))
    · rw [Xc] at mu; rw [Xs] at mv; exact hG.1 _ (s133_mem_A.2 (Or.inr (Or.inl ⟨mu, mv⟩)))
    · rw [Xt] at mu; rw [Xc] at mv
      exact hG.1 _ (s133_mem_A.2 (Or.inr (Or.inr (Or.inl ⟨mu, mv⟩))))
    · rw [Xw] at mu; rw [Xu] at mv; exact s055_mem_Z.1 (hPwZ u mu) v mv
    · rw [Xt] at mu; rw [Xu] at mv
      exact hG.1 _ (s133_mem_A.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, mu, mv⟩)))))
    · rw [Xu] at mu; rw [Xt] at mv
      exact hG.1 _ (s133_mem_A.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, mu, mv⟩))))))
    · rw [Xu] at mu mv
      exact hG.1 _ (s133_mem_A.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, mu, mv⟩))))))
  · -- every arrow of the frame is realised
    intro u τ hτ
    -- where `u` lies
    have notS : (s059toF X u = some P.s ∨ s059toF X u = some P.c) → ¬ RF (s059toF X u)
        (some P.s) := by
      rintro (h | h) <;> rw [h] <;> intro h'
      · exact hnRF _ _ h' (Or.inl ⟨rfl, rfl⟩)
      · exact hnRF _ _ h' (Or.inr (Or.inl ⟨rfl, rfl⟩))
    rcases τ with _ | b
    · obtain ⟨v, hv1, hv2, hx⟩ := hsuccA u
      exact ⟨v, eA v hv1 hv2, hx⟩
    rcases H.cover b with rfl | rfl | rfl | rfl | rfl
    · -- into `S`
      have h0 : u ∉ ω 0 := fun h => notS (Or.inl ((eS u).2 h)) hτ
      have h1 : u ∉ ω 1 := fun h => notS (Or.inr ((eC u).2 h)) hτ
      exact see u _ _ (s133_g1 hG h0 h1) fun v hv => (eS v).2 hv
    · -- into `C`
      have h2 : u ∉ ω 2 := by
        intro h
        rw [(eT u).2 h] at hτ
        exact hnRF _ _ hτ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      exact see u _ _ (s133_g2 hG h2) fun v hv => (eC v).2 hv
    · -- into `T`
      have h3 : P.vb = true ∨ u ∉ ω 3 := by
        by_cases hv : P.vb = true
        · exact Or.inl hv
        · right
          intro h
          rw [(eY u).2 h] at hτ
          simp only [Bool.not_eq_true] at hv
          exact hnRF _ _ hτ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, rfl, rfl⟩))))))
      exact see u _ _ (s133_g3 hG h3) fun v hv => (eT v).2 hv
    · -- into `Y`
      refine see u (ω 3) _ ?_ fun v hv => (eY v).2 hv
      by_cases hSC : u ∈ ω 0 ∨ u ∈ ω 1
      · exact s133_g4sc hG hSC
      by_cases hT : u ∈ ω 2
      · have hv : P.vb = false := by
          by_contra hv
          rw [(eT u).2 hT] at hτ
          simp only [Bool.not_eq_false] at hv
          exact hnRF _ _ hτ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, rfl, rfl⟩)))))
        exact s133_g4t hG hv hT
      by_cases hY : u ∈ ω 3
      · have hl : P.lp = true := by
          by_contra hl
          rw [(eY u).2 hY] at hτ
          simp only [Bool.not_eq_true] at hl
          exact hnRF _ _ hτ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hl, rfl, rfl⟩))))))
        exact s133_g4y hG hl hY
      have hUu : u ∉ s062U ω := by
        rw [s133_mem_U]; push Not at hSC ⊢; exact ⟨hSC.1, hSC.2, hT, hY⟩
      by_cases hZ : u ∈ s055Z x (ω 3)
      · exfalso
        rw [(eW u).2 (mem_sdiff.2 ⟨hZ, hUu⟩)] at hτ
        exact hnRF _ _ hτ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      · exact s055_not_mem_Z.1 hZ
    · -- into `P_w`
      obtain ⟨v, hv, hx⟩ := hsuccZ u
      exact ⟨v, (eW v).2 hv, hx⟩

end map

end Modal.Random
