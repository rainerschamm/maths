import Maths.Random.S138Cost

/-!
# S138, part 4: `|A|`, determination, the partition

Theorem 138 (book: appendix A1), on the event `G_ω` of `S138Gen`:

* `s138_card_forb`: `|A| = ∑_e |ω (P e).1| |ω (P e).2|` for injective forbidden pairs.
* `s138_Z`: a point has no arrow into `ω j` iff it lies in `N_j`.
* `s138_det_gen`: if the pairs into `J` (a core set) come from the core and from `T`, `T → J`
  and `T → V` are forbidden pairs, then the core determines the configuration: `T = Z(J) \ core`
  and `V` is the set of the points outside the core and `T` without an arrow from `T` (the book:
  "the core determines the configuration"; `V` is the *whole* region, by (m)).
* `s138_K_A`, `s138_K_D`: the forbidden core arrows of `ω'` are absent on `G_ω'`.
* `s138_map`: a good configuration and the event `s138Ev` (every point sends an arrow outside any
  set of `b ≥ |U|` points) give a partition (Lemma 38) with the clusters `ω (g i)` for the
  points `y_{i+1}` of the frame and the rest for the central point.
* `s138_pr_not_ev`: `Pr(¬ s138Ev b) ≤ 2 n² C(n,b) (3/4)^{n-b-1}`, from `s121_pr_not_ev` with
  `t = 1`.
-/

namespace Modal.Random

open Finset Filter Topology

variable {n : ℕ}

/-- The forbidden pairs, cases A to C (`J = ω j`). -/
def s138PA (j : Fin 3) : Fin 5 → Fin 5 × Fin 5 := s137Pa (s138j j)

/-- **`|A|`.** -/
theorem s138_card_forb {P : Fin 5 → Fin 5 × Fin 5} (hP : Function.Injective P)
    {s : Fin 5 → ℕ} {ω : Fin 5 → Finset (Fin n)} (hω : ω ∈ s062Cfg n s) :
    (s120Forb P ω).card = ∑ e, s (P e).1 * s (P e).2 := by
  have hc := (s062_mem_cfg.1 hω).1
  have hd := (s062_mem_cfg.1 hω).2
  unfold s120Forb
  rw [card_biUnion]
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [card_product, hc, hc]
  · intro e _ e' _ hne
    simp only [Function.onFun]
    rw [disjoint_product]
    have h3 : P e ≠ P e' := fun h => hne (hP h)
    by_cases h4 : (P e).1 = (P e').1
    · exact Or.inr (hd _ _ fun h => h3 (Prod.ext h4 h))
    · exact Or.inl (hd _ _ h4)

section Det

variable {P : Fin 5 → Fin 5 × Fin 5} {ω : Fin 5 → Finset (Fin n)} {x : Fin n × Fin n → Bool}

/-- A point has no arrow into `ω j` iff it lies in `N_j`. -/
lemma s138_Z (hG : s138Good P ω x) (j : Fin 5) (u : Fin n) :
    (∀ v ∈ ω j, x (u, v) = false) ↔ u ∈ s138N P ω j := by
  constructor
  · intro h
    by_contra hN
    obtain ⟨v, hv, hx⟩ := s138_hit hG j hN
    rw [h v hv] at hx
    exact Bool.false_ne_true hx
  · intro hN v hv
    obtain ⟨e, he, hue⟩ := s138_mem_N.1 hN
    exact s138_forb hG (s138_mem_forb.2 ⟨e, hue, he ▸ hv⟩)

/-- **The core determines the configuration.** -/
theorem s138_det_gen (J : Fin 5) (hJ3 : J.val < 3)
    (hJ : ∀ e, (P e).2 = J → (P e).1 = 3 ∨ (P e).1.val < 3)
    (hT : ∃ e, P e = (3, J)) (hV : ∃ e, P e = (3, 4))
    {s : Fin 5 → ℕ} {ω' ω'' : Fin 5 → Finset (Fin n)} (hω' : ω' ∈ s062Cfg n s)
    (hω'' : ω'' ∈ s062Cfg n s) (hG' : s138Good P ω' x) (hG'' : s138Good P ω'' x)
    (hc : s138core s138σA ω' = s138core s138σA ω'') : ω' = ω'' := by
  have d' := (s062_mem_cfg.1 hω').2
  have d'' := (s062_mem_cfg.1 hω'').2
  have ec : ∀ a : Fin 5, a.val < 3 → ω' a = ω'' a := fun a ha => by
    have := congrFun hc ⟨a.val, ha⟩
    simp only [s138core, s138σA] at this
    exact this
  -- `T`
  have hTT : ∀ (ω₁ ω₂ : Fin 5 → Finset (Fin n)), (∀ i j, i ≠ j → Disjoint (ω₁ i) (ω₁ j)) →
      s138Good P ω₁ x → s138Good P ω₂ x → (∀ a : Fin 5, a.val < 3 → ω₁ a = ω₂ a) →
      ω₁ 3 ⊆ ω₂ 3 := by
    intro ω₁ ω₂ d₁ G₁ G₂ e u hu
    obtain ⟨eT, heT⟩ := hT
    have hN1 : u ∈ s138N P ω₁ J := s138_mem_N.2 ⟨eT, by rw [heT], by rw [heT]; exact hu⟩
    have hZ := (s138_Z G₁ J u).2 hN1
    rw [e J hJ3] at hZ
    obtain ⟨e', he', hu'⟩ := s138_mem_N.1 ((s138_Z G₂ J u).1 hZ)
    rcases hJ e' he' with h | h
    · rw [h] at hu'; exact hu'
    · rw [← e _ h] at hu'
      exact absurd hu' (Finset.disjoint_left.1 (d₁ 3 _ (fun h' => by
        rw [← h'] at h; simp at h)) hu)
  have e3 : ω' 3 = ω'' 3 := Finset.Subset.antisymm (hTT ω' ω'' d' hG' hG'' ec)
    (hTT ω'' ω' d'' hG'' hG' fun a ha => (ec a ha).symm)
  -- `V`
  have hVV : ∀ (ω₁ ω₂ : Fin 5 → Finset (Fin n)), (∀ i j, i ≠ j → Disjoint (ω₁ i) (ω₁ j)) →
      (∀ i j, i ≠ j → Disjoint (ω₂ i) (ω₂ j)) →
      s138Good P ω₁ x → s138Good P ω₂ x → (∀ a : Fin 5, a.val < 4 → ω₁ a = ω₂ a) →
      ω₁ 4 ⊆ ω₂ 4 := by
    intro ω₁ ω₂ d₁ d₂ G₁ G₂ e u hu
    obtain ⟨eV, heV⟩ := hV
    have hno : ∀ w ∈ ω₂ 3, x (w, u) = false := fun w hw => by
      rw [← e 3 (by decide)] at hw
      exact s138_forb G₁ (s138_mem_forb.2 ⟨eV, by rw [heV]; exact hw, by rw [heV]; exact hu⟩)
    by_contra hu4
    have hU : u ∈ s062U ω₂ := by
      by_contra hU
      obtain ⟨w, hw, hx⟩ := s138_recv G₂ hU
      rw [hno w hw] at hx; exact Bool.false_ne_true hx
    obtain ⟨a, ha⟩ := s062_mem_U.1 hU
    have ha4 : a ≠ 4 := fun h => hu4 (h ▸ ha)
    have hlt : a.val < 4 := by
      have := a.isLt
      have : a.val ≠ 4 := fun h => ha4 (Fin.ext h)
      omega
    rw [← e a hlt] at ha
    exact Finset.disjoint_left.1 (d₁ 4 a (Ne.symm ha4)) hu ha
  have ec4 : ∀ a : Fin 5, a.val < 4 → ω' a = ω'' a := fun a ha => by
    by_cases h : a.val < 3
    · exact ec a h
    · have : a = 3 := Fin.ext (by omega)
      rw [this]; exact e3
  have e4 : ω' 4 = ω'' 4 := Finset.Subset.antisymm (hVV ω' ω'' d' d'' hG' hG'' ec4)
    (hVV ω'' ω' d'' d' hG'' hG' fun a ha => (ec4 a ha).symm)
  funext a
  fin_cases a
  exacts [ec 0 (by decide), ec 1 (by decide), ec 2 (by decide), e3, e4]

lemma s138_PA_core (j : Fin 3) : ∀ e : Fin 3, (s138σA (s123Pc e).1, s138σA (s123Pc e).2) =
    s138PA j e.castSucc.castSucc := by
  fin_cases j <;> decide

lemma s138_PD_core : ∀ e : Fin 3, (s138σA (s121Pc e).1, s138σA (s121Pc e).2) =
    s137Pb e.castSucc.castSucc := by decide

/-- The forbidden core arrows of a good configuration are absent. -/
lemma s138_K_gen (Pc : Fin 3 → Fin 3 × Fin 3)
    (hPc : ∀ e : Fin 3, (s138σA (Pc e).1, s138σA (Pc e).2) = P e.castSucc.castSucc)
    (hG : s138Good P ω x) : ∀ i ∈ s120Forb Pc (s138core s138σA ω), x i = false := by
  rintro ⟨u, v⟩ h
  simp only [s120Forb, mem_biUnion, mem_univ, true_and, mem_product] at h
  obtain ⟨e, h1, h2⟩ := h
  have he := hPc e
  simp only [s138core] at h1 h2
  refine s138_forb hG (s138_mem_forb.2 ⟨e.castSucc.castSucc, ?_, ?_⟩)
  · rw [← he]; exact h1
  · rw [← he]; exact h2

end Det

/-! ## The partition -/

/-- Every point sends an arrow outside any set of `b` points. -/
def s138Ev (b : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ B ∈ powersetCard b (univ : Finset (Fin n)), ∀ u, ∃ v ∉ B, x (u, v) = true

/-- **A good configuration and `Ev` give a partition.** -/
theorem s138_map {P : Fin 5 → Fin 5 × Fin 5} {c : ℕ} (g h : Fin 5 → Fin 5)
    (hgh : ∀ i, g (h i) = i) (hhg : ∀ i, h (g i) = i)
    (hF : ∀ a b, ¬ s017codeFrame 5 c a b ↔
      ∃ e, a = some (h (P e).1) ∧ b = some (h (P e).2))
    {s : Fin 5 → ℕ} {b : ℕ} {ω : Fin 5 → Finset (Fin n)} (hω : ω ∈ s062Cfg n s)
    (hs : ∀ i, 1 ≤ s i) (hb : (s062U ω).card ≤ b) (hbn : b ≤ n)
    {x : Fin n × Fin n → Bool} (hG : s138Good P ω x) (hE : s138Ev b x) :
    Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) (s017codeFrame 5 c) := by
  classical
  have hc := (s062_mem_cfg.1 hω).1
  have hd := (s062_mem_cfg.1 hω).2
  set X : Fin 5 → Finset (Fin n) := fun i => ω (g i) with hXdef
  have hginj : Function.Injective g := fun a b hab => by rw [← hhg a, hab, hhg]
  have hX : ∀ i j, i ≠ j → Disjoint (X i) (X j) := fun i j hij =>
    hd _ _ fun h' => hij (hginj h')
  have hne : ∀ i, (X i).Nonempty := fun i =>
    Finset.card_pos.1 (by simp only [X]; rw [hc]; exact hs _)
  obtain ⟨B, hUB, hB⟩ := Finset.exists_superset_card_eq hb (by simpa using hbn)
  have hBm : B ∈ powersetCard b (univ : Finset (Fin n)) := mem_powersetCard.2 ⟨subset_univ _, hB⟩
  have hout : ∀ v, v ∉ B → ∀ i, v ∉ X i := fun v hv i hi =>
    hv (hUB (s062_mem_U.2 ⟨_, hi⟩))
  have e : ∀ v i, s059toF X v = some i ↔ v ∈ X i := s059toF_eq_some hX
  have en : ∀ v, s059toF X v = none ↔ ∀ i, v ∉ X i := s059toF_eq_none hX
  have hA : ∃ v, ∀ i, v ∉ X i := by
    obtain ⟨u, -⟩ := hne 0
    obtain ⟨v, hv, -⟩ := hE B hBm u
    exact ⟨v, hout v hv⟩
  have hnone : ∀ a, s017codeFrame 5 c a none ∧ s017codeFrame 5 c none a := fun a => by
    constructor
    · by_contra hn
      obtain ⟨e', -, h'⟩ := (hF _ _).1 hn
      exact absurd h' (by simp)
    · by_contra hn
      obtain ⟨e', h', -⟩ := (hF _ _).1 hn
      exact absurd h' (by simp)
  refine s059_mapsOnto_toF _ x X hX hne hA ?_ ?_
  · intro u v huv
    obtain ⟨e', hu, hv⟩ := (hF _ _).1 huv
    have hu' : u ∈ X (h (P e').1) := (e u _).1 hu
    have hv' : v ∈ X (h (P e').2) := (e v _).1 hv
    simp only [X, hgh] at hu' hv'
    exact s138_forb hG (s138_mem_forb.2 ⟨e', hu', hv'⟩)
  · intro u t ht
    rcases t with _ | i
    · obtain ⟨v, hv, hx⟩ := hE B hBm u
      exact ⟨v, (en v).2 (hout v hv), hx⟩
    · have hN : u ∉ s138N P ω (g i) := by
        intro hN
        obtain ⟨e', he', hue⟩ := s138_mem_N.1 hN
        have hu : s059toF X u = some (h (P e').1) := (e u _).2 (by simp only [X, hgh]; exact hue)
        rw [hu] at ht
        refine ((hF _ _).2 ⟨e', rfl, ?_⟩) ht
        rw [he', hhg]
      obtain ⟨v, hv, hx⟩ := s138_hit hG (g i) hN
      exact ⟨v, (e v i).2 hv, hx⟩

/-- **The probability of `¬Ev`.** -/
theorem s138_pr_not_ev (b : ℕ) (h1 : 1 ≤ n) :
    pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ s138Ev b x) ≤
      n * n * n.choose b * (2 * (3 / 4 : ℝ) ^ (n - b - 1)) := by
  classical
  have hT : ∃ T, T ∈ powersetCard 1 (univ : Finset (Fin n)) :=
    ⟨{⟨0, h1⟩}, mem_powersetCard.2 ⟨subset_univ _, card_singleton _⟩⟩
  obtain ⟨T, hT⟩ := hT
  have hsub : ∀ x : Fin n × Fin n → Bool, ¬ s138Ev b x → ¬ s121Ev 1 b x := by
    intro x hx hE
    apply hx
    intro B hB u
    obtain ⟨-, v, hv, hx', -⟩ := hE T hT B hB u
    exact ⟨v, hv, hx'⟩
  refine (pr_mono (by norm_num) (by norm_num) hsub).trans ((s121_pr_not_ev 1 b le_rfl).trans ?_)
  simp only [Nat.choose_one_right]
  have : (1 - 1 / 2 * (1 / 2 : ℝ) ^ 1) = 3 / 4 := by norm_num
  rw [this]
  ring_nf
  exact le_rfl

end Modal.Random
