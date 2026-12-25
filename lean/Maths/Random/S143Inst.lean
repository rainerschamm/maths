import Maths.Random.S143Gen
import Maths.Random.S143Part
import Maths.Random.S187CClasses

/-!
# S143, part 6: the instance for frame 215 with the thin anchor

Theorem 143 in the form proved here. The points `P, S, C` of frame 215 are the indices
`0, 1, 2` (absent arrows `S ↛ S`, `C ↛ S`, `C ↛ P`; the scheme `s187csc16976443359` of
`S187CClasses`: seed `S`, `C` the Z-child of `S`, `P` the D-child of `C`), and `y` is the index
`3`. The case `cs : Fin 6` is the one absent arrow between `y` and `{S, C, P}`: `Sy, Cy, Py, yS,
yC, yP` (`s143Arr`); `lp` is the loop at `y`. `S143RP cs lp` is the frame on `P, S, C, y`.

* `s143_ext`, `s143_sc`: the frame conditions (`decide`);
* `s143Qraw`: the set `Q(S, x)` that contains `P_y` in every good configuration with seed set
  `S`: `D(S)`, `D(C)`, `D(P)`, `Z(S)`, `Z(C)`, `Z(P)` in the six cases, where `C = Z(S) \ S` and
  `P = D(C) \ S` are read off from `S` (`s143_Q`); its size is at most `t + capN`;
* `s143_mapsOnto`: the partition from a good configuration and the two events;
* `s143_present_of`: **a frame with the central point, a host `K` of `y` and the rest
  `S143RP cs lp` on `P, S, C, y` is present at `p = 1/2`.**
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

variable {n : ℕ}

/-- Frame 215 on `0 = P, 1 = S, 2 = C`. -/
def s143b215 : Option (Fin 3) → Option (Fin 3) → Bool
  | some a, some b => !(decide ((a, b) = (1, 1)) || decide ((a, b) = (2, 1)) ||
      decide ((a, b) = (2, 0)))
  | _, _ => true

/-- Frame 215 as a relation. -/
abbrev S143R215 (a b : Option (Fin 3)) : Prop := s143b215 a b = true

/-- The absent arrow between `y = 3` and `{P, S, C}` in the six cases `Sy, Cy, Py, yS, yC, yP`. -/
def s143Arr : Fin 6 → Fin 4 × Fin 4 := ![(1, 3), (2, 3), (0, 3), (3, 1), (3, 2), (3, 0)]

/-- The point of frame 215 at the absent arrow. -/
def s143X : Fin 6 → Fin 3 := ![1, 2, 0, 1, 2, 0]

/-- The frame on `P, S, C, y` in case `cs` with loop `lp` at `y`. -/
def s143bP (cs : Fin 6) (lp : Bool) : Option (Fin 4) → Option (Fin 4) → Bool
  | some a, some b => if a = 3 ∧ b = 3 then lp else
      !(decide ((a, b) = (1, 1)) || decide ((a, b) = (2, 1)) || decide ((a, b) = (2, 0)) ||
        decide ((a, b) = s143Arr cs))
  | _, _ => true

/-- The frame on `P, S, C, y` as a relation. -/
abbrev S143RP (cs : Fin 6) (lp : Bool) (a b : Option (Fin 4)) : Prop :=
  s143bP cs lp a b = true

/-- The frame conditions. -/
theorem s143_ext (cs : Fin 6) (lp : Bool) : S143Ext S143R215 (S143RP cs lp) (s143X cs) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> revert cs lp <;> decide

theorem s143_sc : S184IsScheme S143R215 s187csc16976443359 := by
  decide

/-! ## The set `Q(S, x)` -/

/-- The points that send no arrow into `V`. -/
noncomputable def s143Zs (x : Fin n × Fin n → Bool) (V : Finset (Fin n)) : Finset (Fin n) := by
  classical exact univ.filter fun u => ∀ v ∈ V, x (u, v) = false

/-- The points that receive no arrow from `V`. -/
noncomputable def s143Ds (x : Fin n × Fin n → Bool) (V : Finset (Fin n)) : Finset (Fin n) := by
  classical exact univ.filter fun u => ∀ v ∈ V, x (v, u) = false

lemma s143_mem_Zs {x : Fin n × Fin n → Bool} {V : Finset (Fin n)} {u : Fin n} :
    u ∈ s143Zs x V ↔ ∀ v ∈ V, x (u, v) = false := by
  unfold s143Zs; simp

lemma s143_mem_Ds {x : Fin n × Fin n → Bool} {V : Finset (Fin n)} {u : Fin n} :
    u ∈ s143Ds x V ↔ ∀ v ∈ V, x (v, u) = false := by
  unfold s143Ds; simp

/-- `Q(S, x)` in the six cases. -/
noncomputable def s143Qraw (cs : Fin 6) (x : Fin n × Fin n → Bool) (S : Finset (Fin n)) :
    Finset (Fin n) :=
  ![s143Ds x S, s143Ds x (s143Zs x S \ S), s143Ds x (s143Ds x (s143Zs x S \ S) \ S),
    s143Zs x S, s143Zs x (s143Zs x S \ S), s143Zs x (s143Ds x (s143Zs x S \ S) \ S)] cs

/-- `Q(S, x)`, truncated at `B` points. -/
noncomputable def s143Qf (cs : Fin 6) (B : ℕ) (x : Fin n × Fin n → Bool) (S : Finset (Fin n)) :
    Finset (Fin n) := by
  classical exact if (s143Qraw cs x S).card ≤ B then s143Qraw cs x S else ∅

lemma s143_card_Qf (cs : Fin 6) (B : ℕ) (x : Fin n × Fin n → Bool) (S : Finset (Fin n)) :
    (s143Qf cs B x S).card ≤ B := by
  unfold s143Qf; split_ifs with h
  · exact h
  · simp

section Q

variable {cs : Fin 6} {lp : Bool} {s : Fin 4 → ℕ} {ω : Fin 4 → Finset (Fin n)}
  {x : Fin n × Fin n → Bool}

lemma s143_Z_mem (hω : ω ∈ s062Cfg n s) (hG : s187cGood (S143RP cs lp) s187csc16976443359 ω x)
    (c : Fin 3) (u : Fin n) :
    u ∈ s143Zs x (ω c.castSucc) ↔ ∃ d, ¬ S143RP cs lp (some d) (some c.castSucc) ∧ u ∈ ω d := by
  rw [s143_mem_Zs]; exact s187c_Z_iff hω hG c u

lemma s143_D_mem (hω : ω ∈ s062Cfg n s) (hG : s187cGood (S143RP cs lp) s187csc16976443359 ω x)
    (u : Fin n) :
    u ∈ s143Ds x (ω (2 : Fin 3).castSucc) ↔
      ∃ d, ¬ S143RP cs lp (some (2 : Fin 3).castSucc) (some d) ∧ u ∈ ω d := by
  rw [s143_mem_Ds]
  exact s187c_D_iff hω hG (Y' := 2) ⟨0, by decide, by decide, by decide⟩ u

/-- `Z(P_c)` lies in `U`. -/
lemma s143_card_Z (hω : ω ∈ s062Cfg n s) (hG : s187cGood (S143RP cs lp) s187csc16976443359 ω x)
    (c : Fin 3) : (s143Zs x (ω c.castSucc)).card ≤ ∑ a, s a := by
  rw [← s062_card_U hω]
  refine card_le_card fun u hu => ?_
  obtain ⟨d, -, hd⟩ := (s143_Z_mem hω hG c u).1 hu
  exact s062_sub_U ω d hd

lemma s143_card_DC (hω : ω ∈ s062Cfg n s) (hG : s187cGood (S143RP cs lp) s187csc16976443359 ω x) :
    (s143Ds x (ω (2 : Fin 3).castSucc)).card ≤ ∑ a, s a := by
  rw [← s062_card_U hω]
  refine card_le_card fun u hu => ?_
  obtain ⟨d, -, hd⟩ := (s143_D_mem hω hG u).1 hu
  exact s062_sub_U ω d hd

/-- `D(P_c)` for `c` without a D-child: at most `t + capN` points (the cap). -/
lemma s143_card_Dcap (hω : ω ∈ s062Cfg n s) {capN : ℕ}
    (hcap : s143Cap s187csc16976443359 capN ω x) (c : Fin 3)
    (hc : ¬ s187csc16976443359.HasD c) : (s143Ds x (ω c.castSucc)).card ≤ ∑ a, s a + capN := by
  classical
  have hsub : s143Ds x (ω c.castSucc) ⊆ s062U ω ∪ s143Dout ω c x := by
    intro u hu
    by_cases hU : u ∈ s062U ω
    · exact mem_union_left _ hU
    · refine mem_union_right _ ?_
      unfold s143Dout
      rw [mem_filter]
      exact ⟨Finset.mem_sdiff.2 ⟨mem_univ _, hU⟩, s143_mem_Ds.1 hu⟩
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  rw [s062_card_U hω]
  exact Nat.add_le_add_left (hcap c hc) _

lemma s143_Y_Z (hG : s187cGood (S143RP cs lp) s187csc16976443359 ω x) (c : Fin 3)
    (h : ¬ S143RP cs lp (some 3) (some c.castSucc)) : ω 3 ⊆ s143Zs x (ω c.castSucc) :=
  fun _ hu => s143_mem_Zs.2 fun _ hv => hG.1 _ (s184_mem_A.2 ⟨3, c.castSucc, h, hu, hv⟩)

lemma s143_Y_D (hG : s187cGood (S143RP cs lp) s187csc16976443359 ω x) (c : Fin 3)
    (h : ¬ S143RP cs lp (some c.castSucc) (some 3)) : ω 3 ⊆ s143Ds x (ω c.castSucc) :=
  fun _ hu => s143_mem_Ds.2 fun _ hv => hG.1 _ (s184_mem_A.2 ⟨c.castSucc, 3, h, hv, hu⟩)

/-- `Z(S) \ S = C` when `y` sees `S`. -/
lemma s143_ZS (hω : ω ∈ s062Cfg n s) (hG : s187cGood (S143RP cs lp) s187csc16976443359 ω x)
    (h : ∀ d : Fin 4, ¬ S143RP cs lp (some d) (some 1) ↔ d = 1 ∨ d = 2) :
    s143Zs x (ω 1) \ ω 1 = ω 2 := by
  ext u
  have e := s143_Z_mem hω hG (cs := cs) (lp := lp) 1 u
  simp only [Fin.castSucc_one] at e
  rw [Finset.mem_sdiff, e]
  constructor
  · rintro ⟨⟨d, hd, hu⟩, hu1⟩
    rcases (h d).1 hd with rfl | rfl
    · exact absurd hu hu1
    · exact hu
  · intro hu
    refine ⟨⟨2, (h 2).2 (Or.inr rfl), hu⟩, fun hu1 => ?_⟩
    exact absurd (s184_eq_of_mem hω hu hu1) (by decide)

/-- `D(C) \ S = P` when `C` sees `y`. -/
lemma s143_DC (hω : ω ∈ s062Cfg n s) (hG : s187cGood (S143RP cs lp) s187csc16976443359 ω x)
    (h : ∀ d : Fin 4, ¬ S143RP cs lp (some 2) (some d) ↔ d = 1 ∨ d = 0) :
    s143Ds x (ω 2) \ ω 1 = ω 0 := by
  ext u
  have e := s143_D_mem hω hG (cs := cs) (lp := lp) u
  simp only [show (2 : Fin 3).castSucc = 2 from rfl] at e
  rw [Finset.mem_sdiff, e]
  constructor
  · rintro ⟨⟨d, hd, hu⟩, hu1⟩
    rcases (h d).1 hd with rfl | rfl
    · exact absurd hu hu1
    · exact hu
  · intro hu
    refine ⟨⟨0, (h 0).2 (Or.inr rfl), hu⟩, fun hu1 => ?_⟩
    exact absurd (s184_eq_of_mem hω hu hu1) (by decide)

/-- **`P_y ⊆ Q(S, x)` and `|Q(S, x)| ≤ t + capN`** in every good configuration. -/
theorem s143_Q (hω : ω ∈ s062Cfg n s) {capN : ℕ}
    (hG : s143Good (S143RP cs lp) s187csc16976443359 capN ω x) :
    ω 3 ⊆ s143Qraw cs x (ω 1) ∧ (s143Qraw cs x (ω 1)).card ≤ ∑ a, s a + capN := by
  obtain ⟨hG, hcap⟩ := hG
  have hD1 : ¬ s187csc16976443359.HasD 1 := by decide
  have hD0 : ¬ s187csc16976443359.HasD 0 := by decide
  fin_cases cs
  · -- `Sy`
    refine ⟨s143_Y_D hG 1 (by cases lp <;> decide), ?_⟩
    exact s143_card_Dcap hω hcap 1 hD1
  · -- `Cy`
    have e := s143_ZS hω hG (by cases lp <;> decide)
    simp only [s143Qraw]
    change ω 3 ⊆ s143Ds x (s143Zs x (ω 1) \ ω 1) ∧
      (s143Ds x (s143Zs x (ω 1) \ ω 1)).card ≤ ∑ a, s a + capN
    rw [e]
    exact ⟨s143_Y_D hG 2 (by cases lp <;> decide), (s143_card_DC hω hG).trans (by omega)⟩
  · -- `Py`
    have e := s143_ZS hω hG (by cases lp <;> decide)
    have e2 := s143_DC hω hG (by cases lp <;> decide)
    change ω 3 ⊆ s143Ds x (s143Ds x (s143Zs x (ω 1) \ ω 1) \ ω 1) ∧
      (s143Ds x (s143Ds x (s143Zs x (ω 1) \ ω 1) \ ω 1)).card ≤ ∑ a, s a + capN
    rw [e, e2]
    exact ⟨s143_Y_D hG 0 (by cases lp <;> decide), s143_card_Dcap hω hcap 0 hD0⟩
  · -- `yS`
    exact ⟨s143_Y_Z hG 1 (by cases lp <;> decide), (s143_card_Z hω hG 1).trans (by omega)⟩
  · -- `yC`
    have e := s143_ZS hω hG (by cases lp <;> decide)
    change ω 3 ⊆ s143Zs x (s143Zs x (ω 1) \ ω 1) ∧
      (s143Zs x (s143Zs x (ω 1) \ ω 1)).card ≤ ∑ a, s a + capN
    rw [e]
    exact ⟨s143_Y_Z hG 2 (by cases lp <;> decide), (s143_card_Z hω hG 2).trans (by omega)⟩
  · -- `yP`
    have e := s143_ZS hω hG (by cases lp <;> decide)
    have e2 := s143_DC hω hG (by cases lp <;> decide)
    change ω 3 ⊆ s143Zs x (s143Ds x (s143Zs x (ω 1) \ ω 1) \ ω 1) ∧
      (s143Zs x (s143Ds x (s143Zs x (ω 1) \ ω 1) \ ω 1)).card ≤ ∑ a, s a + capN
    rw [e, e2]
    exact ⟨s143_Y_Z hG 0 (by cases lp <;> decide), (s143_card_Z hω hG 0).trans (by omega)⟩

end Q

/-! ## The data of frame 215 -/

/-- The window starts `A/8` of the scheme of frame 215. -/
noncomputable def s143a : Fin 3 → ℝ := fun c => (s187cA16976443359 c : ℝ) / 8

lemma s143_Phi : ∀ᶠ n in atTop,
    ((251 / 500 : ℚ) : ℝ) ≤ s184Phi s187csc16976443359 (fun t => s184β s143a t n) :=
  s184r_Phi_rat s187csc16976443359 8 (by norm_num) s187cA16976443359 s184rU8 s184r_tab8
    (251 / 500) (by decide +kernel)

lemma s143_overlap :
    S184Overlap S143R215 s187csc16976443359.s (s184κ s187csc16976443359 s143a)
      ((2 : ℕ) / (3 : ℕ) : ℝ) := by
  have hcert := s184_overlap_certN S143R215 s187csc16976443359.s s187cκN16976443359 64
    (by norm_num) 2 3 (by norm_num) (s184wf s187cw16976443359) (s184gf s187cg16976443359) 3
    (by norm_num) (by decide) (by decide)
  exact s184_overlap_mono hcert fun c => s184r_κ_le s187csc16976443359 (d := 8) (by norm_num)
    s184r_tab8 s187cA16976443359 s187cκN16976443359 64 (by decide +kernel) c

lemma s143_Xk (cs : Fin 6) : ∀ᶠ n : ℕ in atTop,
    (1 / 2 : ℝ) ≤ (n : ℝ) * (1 / 2 : ℝ) ^ s184k s187csc16976443359 s143a n (s143X cs) := by
  refine s187c_Yk _ _ ?_
  fin_cases cs
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · right; simp [s143X, s143a, s187csc16976443359, s187cA16976443359]; norm_num
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · right; simp [s143X, s143a, s187csc16976443359, s187cA16976443359]; norm_num

/-! ## The partition -/

variable {m : ℕ} {RG : Option (Fin m) → Option (Fin m) → Prop}

/-- **The partition** from a good configuration and the two events. -/
theorem s143_mapsOnto {t h : Fin m} (e : Fin 3 → Fin m) {cs : Fin 6} {lp : Bool}
    (hRP : ∀ a b, s187bRed RG (s187cE t e) a b ↔ S143RP cs lp a b)
    (hc : ∀ a, RG none a ∧ RG a none)
    (hcov : ∀ u, u = t ∨ u = h ∨ ∃ i, e i = u)
    (hhost : ¬ RG (some h) (some t) ∧ (∀ u, u ≠ t → RG (some h) (some u)) ∧
      ∀ u, RG (some u) (some h))
    (he : ∀ i, e i ≠ t) {kk : Fin 3 → ℕ} (hk1 : ∀ c, 1 ≤ kk c) {j : ℕ} (hj : 1 ≤ j)
    {n : ℕ} {ω : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s187cS j kk))
    {x : Fin n × Fin n → Bool} (hG : s187cGood (S143RP cs lp) s187csc16976443359 ω x)
    (hEv : s143Ev j (∑ c, kk c) x) :
    Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RG := by
  classical
  obtain ⟨hc1, hd⟩ := s062_mem_cfg.1 hω
  have hres := s187c_res_mem hω
  simp only [s187cS_cs] at hres
  have hUc : (s062U (s187cRes ω)).card = ∑ c, kk c := s062_card_U hres
  have hBc : (ω (Fin.last 3)).card = j := by rw [hc1]; exact s187cS_last _ _
  have hE3 : s187cE t e 3 = t := s187cE_last t e
  have hBP : ω (Fin.last 3) ∈ powersetCard j (univ : Finset (Fin n)) :=
    mem_powersetCard.2 ⟨subset_univ _, hBc⟩
  have hA : ∀ a b u v, u ∈ ω a → v ∈ ω b →
      ¬ s187bRed RG (s187cE t e) (some a) (some b) → x (u, v) = false :=
    fun a b u v hu hv hab => hG.1 _ (s184_mem_A.2 ⟨a, b, mt (hRP _ _).2 hab, hu, hv⟩)
  refine s143_mapsOnto_abs e hc hcov hhost he (X := s187cRes ω) (s062_mem_cfg.1 hres).2
    (fun c => Finset.card_pos.1 (by rw [(s062_mem_cfg.1 hres).1 c]; exact hk1 c))
    (B := ω (Fin.last 3)) (Finset.card_pos.1 (by omega))
    (Finset.disjoint_left.2 fun v hv hvU => by
      obtain ⟨c, hc⟩ := s062_mem_U.1 hvU
      exact Finset.disjoint_left.1 (hd _ _ (Fin.castSucc_ne_last c).symm) hv hc)
    hUc.le ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun v => hEv.1 _ hBP v) (fun v => hEv.2 _ hBP v)
  · intro a b u v hu hv hab
    exact hA a.castSucc b.castSucc u v hu hv (by simpa [s187bRed, hE3] using hab)
  · intro b u v hu hv hab
    exact hA (Fin.last 3) b.castSucc u v hu hv (by simpa [s187bRed, hE3] using hab)
  · intro a u v hu hv hab
    exact hA a.castSucc (Fin.last 3) u v hu hv (by simpa [s187bRed, hE3] using hab)
  · intro hl u hu v hv
    exact hA (Fin.last 3) (Fin.last 3) u v hu hv (by simpa [s187bRed, hE3] using hl)
  · intro u c hX hB
    obtain ⟨r', hr'⟩ := s187c_rq_surj s187csc16976443359 (tb := (c, true)) (Or.inl rfl)
    have happ : s184App (S143RP cs lp) ω u (s187cRq s187csc16976443359 r') := by
      intro d hd
      rw [hr']
      simp only [↓reduceIte]
      refine (hRP _ _).1 ?_
      induction d using Fin.lastCases with
      | last => simpa [s187bRed, hE3] using hB hd
      | cast d => simpa [s187bRed, hE3] using hX d hd
    obtain ⟨i, hi, hx⟩ := hG.2.1 u r' happ
    simp only [s062H, hr', ↓reduceIte, mem_product, mem_singleton] at hi
    refine ⟨i.2, hi.2, ?_⟩
    rw [show (u, i.2) = i from Prod.ext hi.1.symm rfl]; exact hx
  · intro a ha u hu
    exact hG.2.2 a.castSucc ((hRP _ _).1 (by simpa [s187bRed, hE3] using ha)) u hu
  · intro hl u hu
    exact hG.2.2 (Fin.last 3) ((hRP _ _).1 (by simpa [s187bRed, hE3] using hl)) u hu

/-! ## The presence theorem -/

/-- **Theorem 143 for a frame given by its reductions**: a central point, a host `h` of `t`,
the points `e 0, e 1, e 2` = `P, S, C` forming frame 215 and `t = y` with the frame
`S143RP cs lp` on `P, S, C, y`. Then the frame is present at `p = 1/2`. -/
theorem s143_present_of (RG : Option (Fin m) → Option (Fin m) → Prop)
    (t h : Fin m) (e : Fin 3 → Fin m) (cs : Fin 6) (lp : Bool)
    (hRP : ∀ a b, s187bRed RG (s187cE t e) a b ↔ S143RP cs lp a b)
    (hc : ∀ a, RG none a ∧ RG a none)
    (hcov : ∀ u, u = t ∨ u = h ∨ ∃ i, e i = u)
    (hhost : ¬ RG (some h) (some t) ∧ (∀ u, u ≠ t → RG (some h) (some u)) ∧
      ∀ u, RG (some u) (some h))
    (he : ∀ i, e i ≠ t) : Modal.Present (1 / 2) RG := by
  classical
  set sc := s187csc16976443359 with hscdef
  set a := s143a with hadef
  obtain ⟨K, hK, hM⟩ := s187b_size sc a
  set T₁ : ℕ → ℕ := fun n => ∑ b, s187cS (s187bJ n) (s184k sc a n) b with hT₁
  set Qf : (n : ℕ) → Finset (Fin n) → (Fin n × Fin n → Bool) → Finset (Fin n) :=
    fun n S x => s143Qf cs (T₁ n + s143capN n) x S with hQf
  refine s143_S184_gen S143R215 (S143RP cs lp) (s143X cs) (s143_ext cs lp) sc s143_sc a
    (s143_Xk cs) (φ₀ := ((251 / 500 : ℚ) : ℝ)) (by norm_num) s143_Phi (τ := (2 : ℕ) / (3 : ℕ))
    (by positivity) (by norm_num) s143_overlap Qf (Kq := K + 3) ?_ ?_ RG
    (fun n x => s143Ev (s187bJ n) (∑ c, s184k sc a n c) x) (s143_Ev_tendsto hK _ hM) ?_
  · filter_upwards with n ω hω x hG
    obtain ⟨h1, h2⟩ := s143_Q hω hG
    have e1 : (Fin.last 3 : Fin 4) = 3 := rfl
    have e2 : sc.s.castSucc = (1 : Fin 4) := rfl
    rw [e1, e2]
    simp only [hQf, s143Qf]
    split_ifs with hh
    · exact h1
    · exact absurd h2 hh
  · filter_upwards [hM, s187b_J_facts, s184_facts sc a] with n hMn hJ F S x
    obtain ⟨-, hjj, -⟩ := hJ
    have hL1 : 1 ≤ s059L n := by linarith [F.L2]
    have hb := s143_card_Qf cs (T₁ n + s143capN n) x S
    have hT : (T₁ n : ℝ) ≤ K * s059L n + s059L n := by
      have e := s187c_sum_S (s187bJ n) (s184k sc a n)
      simp only [hT₁, e]
      rw [Nat.cast_add]
      have hj1 : (s187bJ n : ℝ) ≤ s059L n := by
        have : (0 : ℝ) ≤ s187bJ n := Nat.cast_nonneg _
        nlinarith
      linarith
    have hcap : (s143capN n : ℝ) ≤ s059L n ^ 2 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hcast : ((Qf n S x).card : ℝ) ≤ (T₁ n : ℝ) + s143capN n := by exact_mod_cast hb
    have hK0 : 0 ≤ K := hK.le
    nlinarith
  · filter_upwards [s184_facts sc a, s187b_J_facts] with n F hJ x ω hω hG hEv
    exact s143_mapsOnto e hRP hc hcov hhost he F.k1 hJ.1 hω hG hEv

end Modal.Random
