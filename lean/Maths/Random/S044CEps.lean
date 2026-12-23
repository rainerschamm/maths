import Maths.Random.S044CProb

/-!
# S44 (monograph Theorem 7.10) in general: the bound for fixed `n`

* `s044c_eps`: the bound for the back end, uniform over the clusters `T` of `t` and `C` of `c`
  of the sizes allowed by the front end (`s044c_pr_not_Bk_le`).
* `s044c_fixed`: for fixed `n`, with the seeds of the seed points `y ≠ c` of size `k` in the part
  `W` and disjoint, `Pr(Ind ∧ no ℱ-partition) ≤ Pr(Ind) · (Pr(E1) + Pr(E2) + Pr(¬Q))`, with the
  terms bounded explicitly.
-/

namespace Modal.S044C

open Modal Modal.Random Modal.Paths Modal.S041 Modal.S044B Finset

set_option linter.unusedSectionVars false

open scoped Classical

variable {F : Type*} [Fintype F] [DecidableEq F] {RF : F → F → Prop} {r t c x0 : F}
  [Nonempty (s044c_Fm r t)] {n : ℕ} {p : ℝ}

/-- The bound for the back end (`G = |ℱ⁻|`, `N` the size of the region). -/
noncomputable def s044c_eps (p : ℝ) (G N k m MU B kr ks Mkr cl : ℕ) : ℝ :=
  ((G : ℝ) ^ 2 * (2 / m) + G * (((G * k : ℕ) : ℝ) * (1 - p) ^ k) +
    (G : ℝ) ^ 2 * (N * ((1 - p) ^ k * (1 - p) ^ k)) +
    (G : ℝ) ^ 2 * (N * (1 - p) ^ m) +
    (G : ℝ) ^ 2 * (4 * (N * (1 - p) ^ k) / (MU : ℝ) ^ 2) +
    G * (N * (1 - p) ^ B)) +
  (((G * k : ℕ) : ℝ) * (1 - p) ^ cl +
    G * (N * ((1 - p) ^ cl * (1 - p) ^ k)) +
    G * (4 * (N * (1 - p) ^ cl) / (MU : ℝ) ^ 2)) +
  (((Mkr + ks : ℕ) : ℝ) * (G * (1 - p) ^ min k (min m B)) + ((kr + ks : ℕ) : ℝ) * (1 - p) ^ cl)

lemma s044c_eps_nonneg (hp1 : p ≤ 1) (G N k m MU B kr ks Mkr cl : ℕ) :
    0 ≤ s044c_eps p G N k m MU B kr ks Mkr cl := by
  have : 0 ≤ 1 - p := by linarith
  unfold s044c_eps; positivity

variable {D : ForestData (s044c_RFm RF r t)} {cm : s044c_Fm r t}

/-- **The back end, uniformly.** -/
theorem s044c_pr_not_Bk_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (hcs : D.IsSeed cm)
    {kr M ks cl ch k m MU B : ℕ} (hM : M * kr ≤ n) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hchk : ch ≤ k) (_hcl1 : 1 ≤ cl)
    (hsz : 2 * (m : ℝ) ≤ (((n - M * kr - ks) / Fintype.card (s044c_Fm r t) -
      Fintype.card (s044c_Fm r t) * k : ℕ) : ℝ) * (1 - p) ^ k)
    (hMU : 0 < MU) (h2 : 2 * (((n - M * kr - ks : ℕ) : ℝ) * (1 - p) ^ k) ≤ MU)
    (h2c : 2 * (((n - M * kr - ks : ℕ) : ℝ) * (1 - p) ^ cl) ≤ MU)
    (hB : B + Fintype.card (s044c_Fm r t) * MU + Fintype.card (s044c_Fm r t) * k ≤
      (n - M * kr - ks) / Fintype.card (s044c_Fm r t))
    {Sg : s044c_Fm r t → Finset (Fin n)} (hSgW : ∀ y, Sg y ⊆ s044b_W kr M)
    (hSgd : ∀ y y', D.IsSeed y → D.IsSeed y' → y ≠ cm → y' ≠ cm → y ≠ y' →
      Disjoint (Sg y) (Sg y'))
    (hSgk : ∀ y, D.IsSeed y → y ≠ cm → (Sg y).card = k)
    {j : ℕ} (hj : j < M) {T : Finset (Fin n)} (hTW : T ⊆ s044b_W kr M) (hTc : T.card = ks)
    {C : Finset (Fin n)} (hCW : C ⊆ s044b_W kr M \ T) (hcl : cl ≤ C.card) (hch : C.card ≤ ch) :
    pr p (fun x => ¬ s044c_Bk D cm kr M Sg k m MU B (s044b_S kr j) T C x) ≤
      s044c_eps p (Fintype.card (s044c_Fm r t)) (n - M * kr - ks) k m MU B kr ks (M * kr) cl := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  by_cases hdisj : Disjoint (T ∪ C) (s044c_SSg D cm Sg)
  swap
  · refine le_trans (le_of_eq ?_) (s044c_eps_nonneg hp1 _ _ _ _ _ _ _ _ _ _)
    rw [← pr_false (p := p) (ι := Fin n × Fin n)]
    exact pr_congr fun x => ⟨fun h' => h' fun h'' => absurd h'' hdisj, False.elim⟩
  set Y := s044b_W (n := n) kr M \ T with hY
  have hYc : Y.card = n - M * kr - ks := by
    rw [hY, Finset.card_sdiff_of_subset hTW, hTc, s044b_card_W]
  set G := Fintype.card (s044c_Fm r t) with hG
  set S' := s044c_seeds Y cm C Sg with hS'
  have hSgY : ∀ y, D.IsSeed y → y ≠ cm → Sg y ⊆ Y := by
    intro y hy hyc v hv
    refine Finset.mem_sdiff.2 ⟨hSgW y hv, fun hvT => Finset.disjoint_left.1 hdisj
      (Finset.mem_union_left _ hvT) (s044c_mem_SSg.2 ⟨y, ⟨hy, hyc⟩, hv⟩)⟩
  obtain ⟨hS'c, hS'k⟩ := s044c_seeds_card hSgY hSgk hCW (C := C)
  have hS'd : SeedsDisj D S' := s044c_seeds_disj hSgd
    (Finset.disjoint_left.2 fun v hv => Finset.disjoint_left.1 hdisj
      (Finset.mem_union_right _ hv))
  have hkle : ∀ y, D.IsSeed y → (S' y).card ≤ k := by
    intro y hy
    by_cases hyc : y = cm
    · subst hyc; rw [hS'c]; omega
    · rw [hS'k y hy hyc]
  have hkge : ∀ y, D.IsSeed y → y ≠ cm → k ≤ (S' y).card := fun y hy hyc => by
    rw [hS'k y hy hyc]
  have hWr : ∀ r', ((n - M * kr - ks) / G - G * k : ℕ) ≤ (Wr D Y.card S' r').card := by
    intro r'; have := s044c_Wr_ge hkle r'; rw [← hYc]; exact this
  have hszY : ∀ c', 2 * (m : ℝ) ≤ (Wr D Y.card S' c').card * (1 - p) ^ k := by
    intro c'
    refine hsz.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0 _))
    exact_mod_cast hWr c'
  have hBY : ∀ r', B ≤ (Wr D Y.card S' r').card - G * MU := by
    intro r'
    have := hWr r'
    generalize (n - M * kr - ks) / G = A at hB this
    omega
  have hXa : Disjoint (s044b_V (n := n) kr M ∪ T) Y := by
    refine Finset.disjoint_left.2 fun v hv hv' => ?_
    rcases Finset.mem_union.1 hv with h1 | h1
    · exact Finset.disjoint_left.1 (s044b_V_disj_W kr M) h1 (Finset.mem_sdiff.1 hv').1
    · exact (Finset.mem_sdiff.1 hv').2 h1
  have hYcR : (Y.card : ℝ) = ((n - M * kr - ks : ℕ) : ℝ) := by rw [hYc]
  have hqC : (1 - p) ^ (S' cm).card ≤ (1 - p) ^ cl := by
    rw [hS'c]; exact pow_le_pow_of_le_one hq0 hq1 hcl
  have h2c' : 2 * ((Y.card : ℝ) * (1 - p) ^ (S' cm).card) ≤ MU := by
    rw [hYcR]
    exact le_trans (by gcongr) h2c
  have h2' : 2 * ((Y.card : ℝ) * (1 - p) ^ k) ≤ MU := by rw [hYcR]; exact h2
  have hmain := s044c_pr_not_back_le hp hp1 Y (s044b_V kr M ∪ T) (s044b_S kr j ∪ T) hXa hcs S'
    hS'd hkle hkge le_rfl hkm (by omega) hszY hMU h2' h2c' hBY
  have hstep : pr p (fun x => ¬ s044c_Bk D cm kr M Sg k m MU B (s044b_S kr j) T C x) ≤
      pr p (fun x => ¬ s044c_Back D Y (s044b_V kr M ∪ T) (s044b_S kr j ∪ T) cm S' k m MU B x) :=
    pr_mono hp hp1 fun x hx hb => hx fun _ => hb
  refine hstep.trans (hmain.trans ?_)
  have hSS : ((SS D Y.card S').card : ℝ) ≤ ((G * k : ℕ) : ℝ) := by
    exact_mod_cast s044c_SS_card_le hkle
  have hXac : (((s044b_V (n := n) kr M ∪ T).card : ℕ) : ℝ) ≤ ((M * kr + ks : ℕ) : ℝ) := by
    have := Finset.card_union_le (s044b_V (n := n) kr M) T
    rw [s044b_card_V hM, hTc] at this
    exact_mod_cast this
  have hX0c : (((s044b_S (n := n) kr j ∪ T).card : ℕ) : ℝ) ≤ ((kr + ks : ℕ) : ℝ) := by
    have := Finset.card_union_le (s044b_S (n := n) kr j) T
    rw [s044b_card_S ((Nat.mul_le_mul_right kr hj).trans hM), hTc] at this
    exact_mod_cast this
  unfold s044c_eps
  rw [hYcR]
  have hN0 : (0 : ℝ) ≤ ((n - M * kr - ks : ℕ) : ℝ) := Nat.cast_nonneg _
  gcongr

/-- **The bound for fixed `n`.** -/
theorem s044c_fixed (hp0 : 0 < p) (hp1 : p < 1) (hx0 : IsCentral RF x0) (hx0r : x0 ≠ r)
    (hx0t : x0 ≠ t) (hcm : cm.1 = c) (hcs : D.IsSeed cm) (hccl : RF c c)
    (F1 : ∀ b, RF r b) (F2 : ∀ b, b ≠ r → RF t b) (F3 : ∀ a, a ≠ t → RF a r)
    (F4 : ∀ a, a ≠ c → RF a t) (F5 : ∀ b, b ≠ c → RF (D.lc cm).1 b) (htr : t ≠ r)
    (G2 : ¬ RF t r) (G4 : ¬ RF c t) (G5 : ¬ RF (D.lc cm).1 c)
    {kr M ks cl ch k m MU B : ℕ} (hM : M * kr ≤ n) (hkr : 1 ≤ kr) (hks : 1 ≤ ks)
    (hcl1 : 1 ≤ cl) (hchk : ch ≤ k) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hN : 0 < n - M * kr - ks)
    (hlo : (cl : ℝ) ≤ 19 / 20 * (((n - M * kr - ks : ℕ) : ℝ) * (1 - p) ^ ks))
    (hhi : 21 / 20 * (((n - M * kr - ks : ℕ) : ℝ) * (1 - p) ^ ks) ≤ ch)
    (hμ0 : 0 < ((n - M * kr - ks : ℕ) : ℝ) * (1 - p) ^ ks)
    (hsz : 2 * (m : ℝ) ≤ (((n - M * kr - ks) / Fintype.card (s044c_Fm r t) -
      Fintype.card (s044c_Fm r t) * k : ℕ) : ℝ) * (1 - p) ^ k)
    (hMU : 0 < MU) (h2 : 2 * (((n - M * kr - ks : ℕ) : ℝ) * (1 - p) ^ k) ≤ MU)
    (h2c : 2 * (((n - M * kr - ks : ℕ) : ℝ) * (1 - p) ^ cl) ≤ MU)
    (hB : B + Fintype.card (s044c_Fm r t) * MU + Fintype.card (s044c_Fm r t) * k ≤
      (n - M * kr - ks) / Fintype.card (s044c_Fm r t))
    {Sg : s044c_Fm r t → Finset (Fin n)} (hSgW : ∀ y, Sg y ⊆ s044b_W kr M)
    (hSgd : ∀ y y', D.IsSeed y → D.IsSeed y' → y ≠ cm → y' ≠ cm → y ≠ y' →
      Disjoint (Sg y) (Sg y'))
    (hSgk : ∀ y, D.IsSeed y → y ≠ cm → (Sg y).card = k) :
    pr p (fun x => s044c_Ind D Sg x ∧ ¬ MapsOnto (fun u v : Fin n => x (u, v) = true) RF) ≤
      pr p (s044c_Ind D Sg) *
        (M * (((Fintype.card (s044c_Fm r t) * k : ℕ) : ℝ) * (1 - p) ^ kr) +
          M * (((Fintype.card (s044c_Fm r t) * k : ℕ) : ℝ) * (1 - p) ^ ks) +
          (pr p (fun x => ∀ j ∈ range M, ¬ s044b_Succ (n := n) kr M ks j x) +
            ((((M * kr : ℕ) : ℝ) + ks) * (1 - p) ^ ks +
              400 / (((n - M * kr - ks : ℕ) : ℝ) * (1 - p) ^ ks) +
              s044c_eps p (Fintype.card (s044c_Fm r t)) (n - M * kr - ks) k m MU B kr ks
                (M * kr) cl))) := by
  have hp : 0 ≤ p := hp0.le
  have hp1' : p ≤ 1 := hp1.le
  have hq0 : 0 ≤ 1 - p := by linarith
  have hccl' : s044c_RFm RF r t cm cm := by show RF cm.1 cm.1; rw [hcm]; exact hccl
  set Good := fun x => ¬ s044c_E1 D cm kr M Sg x ∧ ¬ s044c_E2 D cm kr M ks Sg x ∧
      s044c_Q D cm kr M ks cl ch Sg k m MU B x with hGood
  have hI : Random.DependsOn (s044c_Ind D Sg) (s044c_K D Sg) := by
    intro x x' hxx
    exact forall_congr' fun y => forall_congr' fun hy => forall_congr' fun hl =>
      forall₂_congr fun s hs => forall₂_congr fun w hw => by
        rw [hxx (s, w) ⟨y, hy, hl, hs, hw⟩]
  have hGd := s044c_good_dependsOn hcs hccl' (cl := cl) (ch := ch) (ks := ks) hSgW hSgd k m MU B
  have hnGd : Random.DependsOn (fun x => ¬ Good x) (s044c_K D Sg)ᶜ :=
    fun x x' hxx => not_congr (hGd x x' hxx)
  have h1 : pr p (fun x => s044c_Ind D Sg x ∧
      ¬ MapsOnto (fun u v : Fin n => x (u, v) = true) RF) ≤
      pr p (s044c_Ind D Sg) * pr p (fun x => ¬ Good x) := by
    rw [← pr_and hI hnGd disjoint_compl_right]
    refine pr_mono hp hp1' fun x ⟨hind, hnm⟩ => ⟨hind, fun hg => hnm ?_⟩
    exact s044c_det hx0 hx0r hx0t D cm hcm hcs hccl F1 F2 F3 F4 F5 htr G2 G4 G5 hM hkr hks
      hcl1 hchk hk1 le_rfl hkm hN hB hSgW hSgd hSgk hind hg.1 hg.2.1 hg.2.2
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (pr_nonneg hp hp1' _))
  have hSSg : ((s044c_SSg D cm Sg).card : ℝ) ≤ ((Fintype.card (s044c_Fm r t) * k : ℕ) : ℝ) := by
    exact_mod_cast s044c_SSg_card_le hSgk
  have hE1 : pr p (s044c_E1 D cm kr M Sg) ≤
      M * (((Fintype.card (s044c_Fm r t) * k : ℕ) : ℝ) * (1 - p) ^ kr) :=
    (s044c_pr_E1_le hp hp1' hM Sg).trans (by gcongr)
  have hE2 : pr p (s044c_E2 D cm kr M ks Sg) ≤
      M * (((Fintype.card (s044c_Fm r t) * k : ℕ) : ℝ) * (1 - p) ^ ks) :=
    (s044c_pr_E2_le hp hp1' Sg hSgW).trans (by gcongr)
  have hQ := s044b_front_le hp0 hp1 hM hlo hhi hμ0 (s044c_Bk D cm kr M Sg k m MU B)
    (fun j _ T _ C _ x x' hxx => imp_congr_right fun _ =>
      s044c_back_dependsOn_Y _ _ _ _ _ k m MU B x x' hxx)
    (s044c_eps_nonneg hp1' _ _ _ _ _ _ _ _ _ _)
    (fun j hj T hTW hTc C hCW hcl hch =>
      s044c_pr_not_Bk_le hp hp1' hcs hM hk1 hkm hchk hcl1 hsz hMU h2 h2c hB hSgW hSgd hSgk
        hj hTW hTc hCW hcl hch)
    (s044c_Q D cm kr M ks cl ch Sg k m MU B) (fun x j hj hs hf => ⟨j, hj, hs, hf⟩)
  have hor : pr p (fun x => ¬ Good x) ≤ pr p (s044c_E1 D cm kr M Sg) +
      (pr p (s044c_E2 D cm kr M ks Sg) +
        pr p (fun x => ¬ s044c_Q D cm kr M ks cl ch Sg k m MU B x)) := by
    refine le_trans (pr_mono hp hp1' (B := fun x => s044c_E1 D cm kr M Sg x ∨
      (s044c_E2 D cm kr M ks Sg x ∨ ¬ s044c_Q D cm kr M ks cl ch Sg k m MU B x))
        fun x hx => ?_)
      ((pr_or_le hp hp1' _ _).trans (add_le_add le_rfl (pr_or_le hp hp1' _ _)))
    by_contra hc
    push Not at hc
    exact hx ⟨hc.1, hc.2.1, hc.2.2⟩
  linarith

end Modal.S044C
