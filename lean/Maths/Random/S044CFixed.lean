import Maths.Random.S044CGlue
import Maths.Random.S044BFixed

/-!
# S44 (monograph Theorem 7.10) in general: the events for fixed `n`

The seeds `Sg y` of the seed points `y ≠ c` of `ℱ⁻` are given (in the part `W` of the points
outside the candidates); the seed points without loops must have independent seeds (`s044c_Ind`).

* `s044c_E1`: a seed point sends no arrow into some candidate (so it could lie in `T`).
* `s044c_E2`: for a successful candidate, a seed point sends no arrow into `T` (so it would lie in
  `C`).
* `s044c_Bk`: the back end (`s044c_Back` on `Y = W \ T`, with the seeds `C` for `c` and `Sg`).
* `s044c_Q`: some candidate is successful and the front end with this back end holds.
* `s044c_det`: with the seeds without loops independent, outside `E1`, `E2` and on `Q`, the
  random frame maps onto `ℱ`.
-/

namespace Modal.S044C

open Modal Modal.Random Modal.Paths Modal.S041 Modal.S044B Finset

set_option linter.unusedSectionVars false

open scoped Classical

variable {F : Type*} [Fintype F] [DecidableEq F] {RF : F → F → Prop} {r t c x0 : F}
  [Nonempty (s044c_Fm r t)] {n : ℕ} {p : ℝ}

section Events

variable (D : ForestData (s044c_RFm RF r t)) (cm : s044c_Fm r t)

/-- The union of the given seeds. -/
noncomputable def s044c_SSg (Sg : s044c_Fm r t → Finset (Fin n)) : Finset (Fin n) :=
  (univ.filter fun y => D.IsSeed y ∧ y ≠ cm).biUnion Sg

/-- The seeds of the seed points without loops are independent. -/
def s044c_Ind (Sg : s044c_Fm r t → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ y, D.IsSeed y → ¬ s044c_RFm RF r t y y → ∀ s ∈ Sg y, ∀ w ∈ Sg y, x (s, w) = false

/-- The arrows inside the seeds without loops. -/
def s044c_K (Sg : s044c_Fm r t → Finset (Fin n)) : Set (Fin n × Fin n) :=
  {e | ∃ y, D.IsSeed y ∧ ¬ s044c_RFm RF r t y y ∧ e.1 ∈ Sg y ∧ e.2 ∈ Sg y}

/-- A seed point sends no arrow into some candidate. -/
def s044c_E1 (kr M : ℕ) (Sg : s044c_Fm r t → Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    Prop :=
  ∃ j < M, ∃ s ∈ s044c_SSg D cm Sg, ∀ w ∈ s044b_S (n := n) kr j, x (s, w) = false

/-- For a successful candidate, a seed point sends no arrow into `T`. -/
def s044c_E2 (kr M ks : ℕ) (Sg : s044c_Fm r t → Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    Prop :=
  ∃ j < M, s044b_Succ (n := n) kr M ks j x ∧ ∃ s ∈ s044c_SSg D cm Sg,
    ∀ w ∈ s044b_Z (s044b_S kr j) (s044b_W kr M) x, x (s, w) = false

/-- The back end for the candidate `S`, the cluster `T` of `t` and the cluster `C` of `c`. -/
def s044c_Bk (kr M : ℕ) (Sg : s044c_Fm r t → Finset (Fin n)) (h m MU B : ℕ)
    (S T C : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  Disjoint (T ∪ C) (s044c_SSg D cm Sg) →
    s044c_Back D (s044b_W kr M \ T) (s044b_V kr M ∪ T) (S ∪ T) cm
      (s044c_seeds (s044b_W kr M \ T) cm C Sg) h m MU B x

/-- Some candidate is successful and the front end holds with the back end `s044c_Bk`. -/
def s044c_Q (kr M ks cl ch : ℕ) (Sg : s044c_Fm r t → Finset (Fin n)) (h m MU B : ℕ)
    (x : Fin n × Fin n → Bool) : Prop :=
  ∃ j < M, s044b_Succ (n := n) kr M ks j x ∧
    s044b_Front cl ch (s044c_Bk D cm kr M Sg h m MU B (s044b_S kr j)
      (s044b_Z (s044b_S kr j) (s044b_W kr M) x)) (s044b_V kr M)
      (s044b_Z (s044b_S kr j) (s044b_W kr M) x)
      (s044b_W kr M \ s044b_Z (s044b_S kr j) (s044b_W kr M) x) x

end Events

/-! ## Sizes in the region -/

section Sizes

variable {D : ForestData (s044c_RFm RF r t)} {cm : s044c_Fm r t}

lemma s044c_mem_SSg {Sg : s044c_Fm r t → Finset (Fin n)} {v : Fin n} :
    v ∈ s044c_SSg D cm Sg ↔ ∃ y, (D.IsSeed y ∧ y ≠ cm) ∧ v ∈ Sg y := by
  simp [s044c_SSg]

lemma s044c_seeds_cm (Y C : Finset (Fin n)) (Sg : s044c_Fm r t → Finset (Fin n)) :
    s044c_seeds Y cm C Sg cm = s044c_pull Y C := by
  simp [s044c_seeds]

lemma s044c_seeds_ne (Y C : Finset (Fin n)) (Sg : s044c_Fm r t → Finset (Fin n))
    {y : s044c_Fm r t} (hy : y ≠ cm) :
    s044c_seeds Y cm C Sg y = s044c_pull Y (Sg y) := by
  simp [s044c_seeds, hy]

/-- The seeds in the region are disjoint. -/
lemma s044c_seeds_disj {Y C : Finset (Fin n)} {Sg : s044c_Fm r t → Finset (Fin n)}
    (hSgd : ∀ y y', D.IsSeed y → D.IsSeed y' → y ≠ cm → y' ≠ cm → y ≠ y' →
      Disjoint (Sg y) (Sg y'))
    (hC : Disjoint C (s044c_SSg D cm Sg)) :
    SeedsDisj D (s044c_seeds Y cm C Sg) := by
  intro y y' hy hy' hne
  by_cases hyc : y = cm
  · subst hyc
    rw [s044c_seeds_cm, s044c_seeds_ne _ _ _ (Ne.symm hne)]
    refine s044c_pull_disj (Finset.disjoint_left.2 fun v hv hv' => ?_)
    exact Finset.disjoint_left.1 hC hv (s044c_mem_SSg.2 ⟨y', ⟨hy', Ne.symm hne⟩, hv'⟩)
  by_cases hyc' : y' = cm
  · subst hyc'
    rw [s044c_seeds_cm, s044c_seeds_ne _ _ _ hyc]
    refine s044c_pull_disj (Finset.disjoint_left.2 fun v hv hv' => ?_)
    exact Finset.disjoint_left.1 hC hv' (s044c_mem_SSg.2 ⟨y, ⟨hy, hyc⟩, hv⟩)
  rw [s044c_seeds_ne _ _ _ hyc, s044c_seeds_ne _ _ _ hyc']
  exact s044c_pull_disj (hSgd y y' hy hy' hyc hyc' hne)

/-- The sizes of the seeds in the region. -/
lemma s044c_seeds_card {Y C : Finset (Fin n)} {Sg : s044c_Fm r t → Finset (Fin n)} {k : ℕ}
    (hSgY : ∀ y, D.IsSeed y → y ≠ cm → Sg y ⊆ Y)
    (hSgk : ∀ y, D.IsSeed y → y ≠ cm → (Sg y).card = k) (hCY : C ⊆ Y) :
    (s044c_seeds Y cm C Sg cm).card = C.card ∧
      ∀ y, D.IsSeed y → y ≠ cm → (s044c_seeds Y cm C Sg y).card = k := by
  refine ⟨by rw [s044c_seeds_cm, s044c_card_pull hCY], fun y hy hyc => ?_⟩
  rw [s044c_seeds_ne _ _ _ hyc, s044c_card_pull (hSgY y hy hyc), hSgk y hy hyc]

/-- The union of the seeds in the region has at most `|ℱ⁻| k` points. -/
lemma s044c_SS_card_le {Y : Finset (Fin n)} {S' : s044c_Fm r t → Finset (Fin Y.card)} {k : ℕ}
    (hk : ∀ y, D.IsSeed y → (S' y).card ≤ k) :
    (SS D Y.card S').card ≤ Fintype.card (s044c_Fm r t) * k := by
  unfold SS
  refine (Finset.card_biUnion_le).trans ?_
  calc ∑ y ∈ univ.filter D.IsSeed, (S' y).card ≤ ∑ _y ∈ univ.filter D.IsSeed, k :=
        Finset.sum_le_sum fun y hy => hk y (Finset.mem_filter.1 hy).2
    _ ≤ ∑ _y : s044c_Fm r t, k := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = _ := by simp

/-- The reservoirs in the region. -/
lemma s044c_Wr_ge {Y : Finset (Fin n)} {S' : s044c_Fm r t → Finset (Fin Y.card)} {k : ℕ}
    (hk : ∀ y, D.IsSeed y → (S' y).card ≤ k) (r' : s044c_Fm r t) :
    Y.card / Fintype.card (s044c_Fm r t) - Fintype.card (s044c_Fm r t) * k ≤
      (Wr D Y.card S' r').card := by
  have h1 := card_W_ge (n := Y.card) r'
  rw [kF_succ] at h1
  have h2 : (W Y.card r').card ≤ (Wr D Y.card S' r').card + (SS D Y.card S').card :=
    Finset.card_le_card_sdiff_add_card
  have h3 := s044c_SS_card_le hk
  omega

end Sizes

/-! ## The deterministic step -/

/-- **The deterministic step**: with the seeds without loops independent, outside `E1` and `E2`
and on `Q`, the random frame maps onto `ℱ`. -/
theorem s044c_det (hx0 : IsCentral RF x0) (hx0r : x0 ≠ r) (hx0t : x0 ≠ t)
    (D : ForestData (s044c_RFm RF r t)) (cm : s044c_Fm r t) (hcm : cm.1 = c)
    (hcs : D.IsSeed cm) (hccl : RF c c)
    (F1 : ∀ b, RF r b) (F2 : ∀ b, b ≠ r → RF t b) (F3 : ∀ a, a ≠ t → RF a r)
    (F4 : ∀ a, a ≠ c → RF a t) (F5 : ∀ b, b ≠ c → RF (D.lc cm).1 b) (htr : t ≠ r)
    (G2 : ¬ RF t r) (G4 : ¬ RF c t) (G5 : ¬ RF (D.lc cm).1 c)
    {kr M ks cl ch h k m MU B : ℕ} (hM : M * kr ≤ n) (hkr : 1 ≤ kr) (hks : 1 ≤ ks)
    (hcl : 1 ≤ cl) (hchk : ch ≤ k) (h1 : 1 ≤ h) (hhk : h ≤ k) (hhm : h ≤ m)
    (hN : 0 < n - M * kr - ks)
    (hB : B + Fintype.card (s044c_Fm r t) * MU + Fintype.card (s044c_Fm r t) * k ≤
      (n - M * kr - ks) / Fintype.card (s044c_Fm r t))
    {Sg : s044c_Fm r t → Finset (Fin n)} (hSgW : ∀ y, Sg y ⊆ s044b_W kr M)
    (hSgd : ∀ y y', D.IsSeed y → D.IsSeed y' → y ≠ cm → y' ≠ cm → y ≠ y' →
      Disjoint (Sg y) (Sg y'))
    (hSgk : ∀ y, D.IsSeed y → y ≠ cm → (Sg y).card = k)
    {x : Fin n × Fin n → Bool} (hI : s044c_Ind D Sg x) (hE1 : ¬ s044c_E1 D cm kr M Sg x)
    (hE2 : ¬ s044c_E2 D cm kr M ks Sg x) (hQ : s044c_Q D cm kr M ks cl ch Sg h m MU B x) :
    MapsOnto (fun u v : Fin n => x (u, v) = true) RF := by
  obtain ⟨j, hj, hsucc, hH1, hc1, hc2, hBk⟩ := hQ
  set V := s044b_V (n := n) kr M with hV
  set W := s044b_W (n := n) kr M with hW
  set S := s044b_S (n := n) kr j with hS
  set T := s044b_Z S W x with hT
  set Y := W \ T with hY
  set C := s044b_Z T Y x with hC
  have hSV : S ⊆ V := s044b_S_subset_V hj
  have hScard : S.card = kr := s044b_card_S ((Nat.mul_le_mul_right kr hj).trans hM)
  have hTW : T ⊆ W := s044b_Z_subset _ _ _
  have hCY : C ⊆ Y := s044b_Z_subset _ _ _
  have hYcard : Y.card = n - M * kr - ks := by
    rw [hY, Finset.card_sdiff_of_subset hTW, hsucc.2, hW, s044b_card_W]
  -- the seeds avoid `T` and `C`
  have hTSS : ∀ v ∈ T, v ∉ s044c_SSg D cm Sg := by
    intro v hvT hvS
    refine hE1 ⟨j, hj, v, hvS, fun w hw => ?_⟩
    exact (s044b_mem_Z.1 hvT).2 w hw
  have hCSS : ∀ v ∈ C, v ∉ s044c_SSg D cm Sg := by
    intro v hvC hvS
    exact hE2 ⟨j, hj, hsucc, v, hvS, fun w hw => (s044b_mem_Z.1 hvC).2 w hw⟩
  have hdisj : Disjoint (T ∪ C) (s044c_SSg D cm Sg) := by
    refine Finset.disjoint_left.2 fun v hv => ?_
    rcases Finset.mem_union.1 hv with h' | h'
    · exact hTSS v h'
    · exact hCSS v h'
  have hBack := hBk hdisj
  have hSgY : ∀ y, D.IsSeed y → y ≠ cm → Sg y ⊆ Y := by
    intro y hy hyc v hv
    refine Finset.mem_sdiff.2 ⟨hSgW y hv, fun hvT => hTSS v hvT ?_⟩
    exact s044c_mem_SSg.2 ⟨y, ⟨hy, hyc⟩, hv⟩
  set S' := s044c_seeds Y cm C Sg with hS'
  obtain ⟨hS'c, hS'k⟩ := s044c_seeds_card hSgY hSgk hCY (C := C)
  have hS'disj : SeedsDisj D S' :=
    s044c_seeds_disj hSgd (Finset.disjoint_left.2 fun v hv => hCSS v hv)
  have hkle : ∀ y, D.IsSeed y → (S' y).card ≤ k := by
    intro y hy
    by_cases hyc : y = cm
    · subst hyc; rw [hS'c]; exact hc2.trans hchk
    · rw [hS'k y hy hyc]
  have hBr : ∀ r', B ≤ (Wr D Y.card S' r').card - Fintype.card (s044c_Fm r t) * MU := by
    intro r'
    have h1 := s044c_Wr_ge hkle r'
    rw [← hYcard] at hB
    generalize Y.card / Fintype.card (s044c_Fm r t) = A at h1 hB
    generalize Fintype.card (s044c_Fm r t) * k = A2 at h1 hB
    generalize Fintype.card (s044c_Fm r t) * MU = A3 at hB ⊢
    omega
  have hind : Indep D Y.card S' (s044c_res Y x) := by
    intro y hy hl s hs w hw
    have hcl' : s044c_RFm RF r t cm cm := by
      show RF cm.1 cm.1
      rw [hcm]; exact hccl
    have hyc : y ≠ cm := fun e => hl (e ▸ hcl')
    rw [hS', s044c_seeds_ne _ _ _ hyc] at hs hw
    exact hI y hy hl _ (s044c_mem_pull.1 hs) _ (s044c_mem_pull.1 hw)
  have hG := s044c_good hcs (fun y hy hyc => by rw [hS'k y hy hyc]; exact hhk)
    (by rw [hS'c]; omega) hS'disj h1 hhm hBr hind hBack.1 hBack.2.1
  exact s044c_mapsOnto hx0 hx0r hx0t D cm hcm hcs F1 F2 F3 F4 F5 htr G2 G4 G5
    (s044b_V_union_W kr M) (s044b_V_disj_W kr M) hSV
    (Finset.card_pos.1 (by rw [hScard]; omega)) rfl
    (Finset.card_pos.1 (by rw [hsucc.2]; omega)) hsucc.1 hH1 rfl rfl
    (s044c_seeds_cm Y C Sg) (by rw [hYcard]; exact hN) hG hBack

end Modal.S044C
