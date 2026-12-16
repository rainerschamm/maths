import Maths.Statements.S203
import Maths.Statements.S218
import Maths.Statements.S096
import Maths.Statements.S008
import Maths.Statements.S001

/-!
# S205 (monograph Proposition 3.10, `prop:depth-two`): depth two and depth three

`M_{≤d}` is the set of formulae of modal depth at most `d` in a logic `M` (`Formula.depth`, S171).
An *anchor frame* is a frame of `𝒞` with a set `S` of anchors satisfying (A1), (A2)
(`IsAnchorSet`, S10); anchor frames are present for every `p` (S10).

**Statement (book).**
* (a) `ML^r_{≤2} = L_{≤2} = ML^as_{≤2} = Λ_{≤2}`, and the same holds for `ML^d` and every
  `ML^as_A`. More precisely, a formula of depth at most 2 that is refuted on some frame of `𝒞`
  is refuted on an anchor frame. (After the statement: for formulae of depth at most 2 every
  formula has limiting probability 0 or 1, and membership in `ML^as` is decidable.)
* (b) With `κ = ¬(◇◇p ∧ ◇◇¬p ∧ □□((¬p → ◇¬p ∧ ◇p) ∧ (p → ◇¬p ∧ □¬p)))`: a 2-step complete frame
  refutes `κ` iff it maps onto `K₂`, iff it has a kernel. So `κ ∈ ML^as \ ML^r`. More generally,
  for every finite frame `ℱ`, `χ_ℱ` is interderivable over `ML^r` with a formula of depth 3 in
  `⌈log₂|ℱ|⌉` variables.

**Formal statements** (formulae over `ℕ` for the logics; `L = s097LA p`, `Λ = s203Lam p ℕ`).
* (a) `S205a_anchor`: for `ℋ ∈ 𝒞` on `Fin k`, a valuation and a point refuting `φ` of depth
  `≤ 2`, the frame `s205R ℋ w` (the book's construction) has a central point, is an anchor
  frame (`IsAnchorSet` with the anchors `s205S`) and refutes `φ`. `S205a_present`: it is
  present (`0 < p < 1`). `S205a`: for `φ` of depth `≤ 2` and `0 < p < 1`,
  `φ ∈ ML^r ↔ φ ∈ L`, `φ ∈ L ↔ φ ∈ ML^as`, `φ ∈ ML^as ↔ φ ∈ Λ`, `φ ∈ ML^r ↔ φ ∈ ML^d`, and
  `φ ∈ ML^r ↔ φ ∈ ML^as_A` for every **infinite** `A` (for finite `A` the filter along `A` is
  trivial and `ML^as_A` contains every formula). `S205a_zero_one`: `P_n(φ) → 1` or `P_n(φ) → 0`.
* (b) `s205kappa`, `S205b_kernel` (2-step complete: refutes `κ` iff it has a kernel),
  `S205b_K2` (iff `↠ K₂`), `S205b_mem` (`κ ∈ ML^as`, `0 < p < 1`), `S205b_notMem` (`κ ∉ ML^r`),
  `S205b_depth` (`κ` has depth 3). `S205b_general`: for every frame `ℱ` on `Fin n` there is a
  formula `θ` over `Fin (Nat.clog 2 n)` (that is, `⌈log₂ n⌉` variables) of depth `≤ 3` whose
  renaming into `ℕ` is interderivable with `χ_ℱ` over `ML^r` (`Derives (ML^r ∪ {·})` both
  ways). `S205b_axiomatise`: `L = ML^r ⊕ L_{≤3}`.

**Proof and differences from the book.**
* (a) The book compares 2-types; here a depth-2 bisimulation (`s205Bis`) between the constructed
  model and `ℋ` is used, which is the same argument. The construction indexes the anchors `y_v`
  by **all** points `v` of `ℋ` (with `w' → y_v` iff `w → v`) and the extra points `e_u` by all
  points `u` of `ℋ` (with `y_v → e_u` iff `v → u`), instead of by the 1-types of `Π(w)` and the
  colours of `K`; repetitions do no harm (the anchor `y_v` has the 1-type of `v`, and the
  successors of `w'` realise exactly the 1-types of the successors of `w`). The finite frame
  property of `ML^r` is S097's `s097_ffp` (proved there). Not formalised: decidability of
  `ML^r` and of `ML^as_{≤2}` (a computability statement).
* (b) The book derives `κ ∈ ML^as` through a substitution instance of `χ_{K₂}`; here directly:
  on 2-step complete frames refuting `κ` is having a kernel (as the book says), and kernels are
  almost surely absent (S1). For the general statement the book reduces the variables with
  `ρ_i = γ_i` (`i < |ℱ|`) and a catch-all `ρ_{|ℱ|}`; here `ρ_i = γ_i` for all `i` (the binary
  code of `i`), and the converse derivation is the Jankov lemma S203(a) (`ℱ` refutes the formula
  of depth 3, if `ℱ ∈ 𝒞`; otherwise `χ_ℱ ∈ ML^r`). The equivalence of `χ_ℱ` with its depth-3
  form `¬(⋀ᵢ ◇◇pᵢ ∧ □□δ')` is proved semantically in `ML^r` (frames with the extension property
  are 2-step complete) rather than from the axioms of Goranko and Kapron.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Modal.Random Filter Topology Formula

/-! ## Bisimulation up to a depth -/

section bisim

variable {α W W' : Type*} (R : W → W → Prop) (V : α → Set W) (R' : W' → W' → Prop)
  (V' : α → Set W')

/-- `n`-bisimilar points: the same variables, and (for `n + 1`) forth and back to
`n`-bisimilar successors. -/
def s205Bis : ℕ → W → W' → Prop
  | 0, u, u' => ∀ a, u ∈ V a ↔ u' ∈ V' a
  | n + 1, u, u' => (∀ a, u ∈ V a ↔ u' ∈ V' a) ∧
      (∀ v, R u v → ∃ v', R' u' v' ∧ s205Bis n v v') ∧
      (∀ v', R' u' v' → ∃ v, R u v ∧ s205Bis n v v')

variable {R V R' V'}

lemma s205Bis.atoms {n : ℕ} {u : W} {u' : W'} (h : s205Bis R V R' V' n u u') (a : α) :
    u ∈ V a ↔ u' ∈ V' a := by
  cases n with
  | zero => exact h a
  | succ n => exact h.1 a

/-- `n`-bisimilar points satisfy the same formulae of depth at most `n`. -/
lemma s205_sat_of_bis (φ : Formula α) :
    ∀ {n : ℕ} {u : W} {u' : W'}, φ.depth ≤ n → s205Bis R V R' V' n u u' →
      (Sat R V φ u ↔ Sat R' V' φ u') := by
  induction φ with
  | var a => intro n u u' _ h; exact h.atoms a
  | falsum => intro _ _ _ _ _; simp
  | neg φ ih => intro n u u' hd h; simp only [sat_neg, ih hd h]
  | conj φ ψ ih1 ih2 =>
    intro n u u' hd h
    simp only [Formula.depth, max_le_iff] at hd
    simp only [sat_conj, ih1 hd.1 h, ih2 hd.2 h]
  | disj φ ψ ih1 ih2 =>
    intro n u u' hd h
    simp only [Formula.depth, max_le_iff] at hd
    simp only [sat_disj, ih1 hd.1 h, ih2 hd.2 h]
  | imp φ ψ ih1 ih2 =>
    intro n u u' hd h
    simp only [Formula.depth, max_le_iff] at hd
    simp only [sat_imp, ih1 hd.1 h, ih2 hd.2 h]
  | box φ ih =>
    intro n u u' hd h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only [Formula.depth] at hd; omega⟩
    have hd' : φ.depth ≤ m := by simp only [Formula.depth] at hd; omega
    simp only [sat_box]
    constructor
    · intro hu v' hv'
      obtain ⟨v, hv, hb⟩ := h.2.2 v' hv'
      exact (ih hd' hb).1 (hu v hv)
    · intro hu v hv
      obtain ⟨v', hv', hb⟩ := h.2.1 v hv
      exact (ih hd' hb).2 (hu v' hv')
  | dia φ ih =>
    intro n u u' hd h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only [Formula.depth] at hd; omega⟩
    have hd' : φ.depth ≤ m := by simp only [Formula.depth] at hd; omega
    simp only [sat_dia]
    constructor
    · rintro ⟨v, hv, hs⟩
      obtain ⟨v', hv', hb⟩ := h.2.1 v hv
      exact ⟨v', hv', (ih hd' hb).1 hs⟩
    · rintro ⟨v', hv', hs⟩
      obtain ⟨v, hv, hb⟩ := h.2.2 v' hv'
      exact ⟨v, hv, (ih hd' hb).2 hs⟩

end bisim

/-! ## (a): the anchor frame built from a refutation -/

section anchor

variable {k : ℕ}

/-- The points: anchors `inl a` (`inl none` is `w'`, `inl (some v)` is `y_v`), covering points
`inr (inl α)` (`c_α`, `α` a set of anchors) and extra points `inr (inr u)` (`e_u`). -/
abbrev s205Pt (k : ℕ) := Option (Fin k) ⊕ ((Option (Fin k) → Bool) ⊕ Fin k)

/-- The arrows of the book's frame `ℱ`. -/
def s205R (H : Fin k → Fin k → Prop) (w : Fin k) : s205Pt k → s205Pt k → Prop
  | .inr _, .inr _ => True
  | .inl _, .inr (.inl _) => True
  | .inl (some v), .inr (.inr u) => H v u
  | .inl none, .inr (.inr _) => False
  | .inr (.inl α), .inl a => α a = true
  | .inr (.inr _), .inl _ => False
  | .inl none, .inl (some v) => H w v
  | .inl none, .inl none => False
  | .inl (some _), .inl _ => False

/-- The central point `x = c_{S_a}`. -/
def s205x : s205Pt k := .inr (.inl fun _ => true)

/-- The anchors. -/
noncomputable def s205S : Finset (s205Pt k) := Finset.univ.map Function.Embedding.inl

/-- The point of `ℋ` whose colour a point of `ℱ` gets. -/
def s205g (x₀ w : Fin k) : s205Pt k → Fin k
  | .inl none => w
  | .inl (some v) => v
  | .inr (.inl _) => x₀
  | .inr (.inr u) => u

/-- The valuation of `ℱ`. -/
def s205V {α : Type*} (V : α → Set (Fin k)) (x₀ w : Fin k) (a : α) : Set (s205Pt k) :=
  {q | s205g x₀ w q ∈ V a}

variable {H : Fin k → Fin k → Prop} {x₀ : Fin k}

lemma s205_central (H : Fin k → Fin k → Prop) (w : Fin k) : IsCentral (s205R H w) s205x := by
  refine ⟨trivial, fun u => ?_⟩
  rcases u with a | b
  · exact ⟨rfl, trivial⟩
  · exact ⟨trivial, trivial⟩

lemma s205_mem_S {q : s205Pt k} : q ∈ (s205S : Finset (s205Pt k)) ↔ ∃ a, q = .inl a := by
  simp [s205S, eq_comm]

lemma s205_anchorSet (H : Fin k → Fin k → Prop) (w : Fin k) :
    Modal.S008.IsAnchorSet (s205R H w) s205S := by
  classical
  refine ⟨fun c d hc hd => ?_, fun A _ => ⟨.inr (.inl fun a => decide (.inl a ∈ A)), ?_, ?_, ?_⟩⟩
  · rcases c with a | b
    · exact absurd (s205_mem_S.2 ⟨a, rfl⟩) hc
    rcases d with a | b'
    · exact absurd (s205_mem_S.2 ⟨a, rfl⟩) hd
    · trivial
  · rw [s205_mem_S]; rintro ⟨a, h⟩; cases h
  · intro s hs
    obtain ⟨a, rfl⟩ := s205_mem_S.1 hs
    simp [s205R]
  · intro s hs
    obtain ⟨a, rfl⟩ := s205_mem_S.1 hs
    trivial

variable {α : Type*} {V : α → Set (Fin k)}

/-- Covering points are 1-bisimilar to `x₀`. -/
lemma s205_bis_cover (hx₀ : IsCentral H x₀) (w : Fin k) (A : Option (Fin k) → Bool) :
    s205Bis (s205R H w) (s205V V x₀ w) H V 1 (.inr (.inl A)) x₀ := by
  refine ⟨fun a => Iff.rfl, fun q _ => ⟨s205g x₀ w q, (hx₀.2 _).1, fun a => Iff.rfl⟩,
    fun t _ => ⟨.inr (.inr t), trivial, fun a => Iff.rfl⟩⟩

/-- The anchor `y_v` is 1-bisimilar to `v`. -/
lemma s205_bis_anchor (hx₀ : IsCentral H x₀) (w v : Fin k) :
    s205Bis (s205R H w) (s205V V x₀ w) H V 1 (.inl (some v)) v := by
  refine ⟨fun a => Iff.rfl, fun q hq => ?_, fun t ht => ⟨.inr (.inr t), ht, fun a => Iff.rfl⟩⟩
  rcases q with b | (A | u)
  · cases b <;> exact absurd hq (by simp [s205R])
  · exact ⟨x₀, (hx₀.2 v).2, fun a => Iff.rfl⟩
  · exact ⟨u, hq, fun a => Iff.rfl⟩

/-- `w'` is 2-bisimilar to `w`. -/
lemma s205_bis_w (hx₀ : IsCentral H x₀) (w : Fin k) :
    s205Bis (s205R H w) (s205V V x₀ w) H V 2 (.inl none) w := by
  refine ⟨fun a => Iff.rfl, fun q hq => ?_,
    fun t ht => ⟨.inl (some t), ht, s205_bis_anchor hx₀ w t⟩⟩
  rcases q with (_ | v) | (A | u)
  · exact absurd hq (by simp [s205R])
  · exact ⟨v, hq, s205_bis_anchor hx₀ w v⟩
  · exact ⟨x₀, (hx₀.2 w).2, s205_bis_cover hx₀ w A⟩
  · exact absurd hq (by simp [s205R])

/-- **S205(a), "more precisely"**: a formula of depth at most 2 refuted at `w` on `ℋ ∈ 𝒞` is
refuted on the anchor frame `s205R ℋ w` (central point `s205x`, anchors `s205S`). -/
theorem S205a_anchor (hx₀ : IsCentral H x₀) {φ : Formula α} (hd : φ.depth ≤ 2) {w : Fin k}
    (hw : ¬ Sat H V φ w) :
    IsCentral (s205R H w) s205x ∧ Modal.S008.IsAnchorSet (s205R H w) s205S ∧
      ¬ ValidOn (s205R H w) φ :=
  ⟨s205_central H w, s205_anchorSet H w, fun hv =>
    hw ((s205_sat_of_bis φ hd (s205_bis_w (V := V) hx₀ w)).1 (hv _ _))⟩

/-- The anchor frame is present (S10), for `0 < p < 1`. -/
theorem S205a_present {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (H : Fin k → Fin k → Prop) (w : Fin k) :
    Present p (s205R H w) := by
  classical
  exact Modal.S008.S010 hp0 hp1 (s205_anchorSet H w)

end anchor

/-! ## (a): the logics agree at depth two -/

section depthTwo

variable {p : ℝ}

/-- Presence passes to images. -/
lemma s205_present_image (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {S S' : Type*} {R : S → S → Prop}
    {R' : S' → S' → Prop} (hP : Present p R) (h : MapsOnto R R') : Present p R' :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le hP tendsto_const_nhds
    (fun _ => prob_mono hp0 hp1 fun _ hE => hE.trans h) (fun _ => prob_le_one hp0 hp1 _)

/-- The key step: a formula of depth `≤ 2` outside `ML^r` is refuted on a present frame with a
central point. -/
lemma s205_key (hp0 : 0 < p) (hp1 : p < 1) {φ : Formula ℕ} (hd : φ.depth ≤ 2)
    (hφ : φ ∉ MLr ℕ) :
    ∃ (k : ℕ) (G : Fin k → Fin k → Prop), (∃ x, IsCentral G x) ∧ Present p G ∧
      ¬ ValidOn G φ := by
  rw [s097_ffp] at hφ
  push Not at hφ
  obtain ⟨k, H, ⟨x₀, hx₀⟩, hnv⟩ := hφ
  simp only [ValidOn, not_forall] at hnv
  obtain ⟨V, w, hw⟩ := hnv
  obtain ⟨hc, -, hnv'⟩ := S205a_anchor hx₀ hd hw
  have hP := S205a_present hp0 hp1 H w
  -- transport to `Fin m`
  let e := Fintype.equivFin (s205Pt k)
  let G : Fin (Fintype.card (s205Pt k)) → Fin (Fintype.card (s205Pt k)) → Prop :=
    fun i j => s205R H w (e.symm i) (e.symm j)
  have hiso : FrameIso (s205R H w) G e := fun u v => by simp [G]
  have h1 : MapsOnto (s205R H w) G := ⟨e, e.surjective, ⟨fun u v h => (hiso u v).1 h,
    fun u t ht => ⟨e.symm t, (hiso u _).2 (by simpa using ht), by simp⟩⟩⟩
  have h2 : MapsOnto G (s205R H w) := ⟨e.symm, e.symm.surjective, ⟨fun u v h => by
    simpa [G] using h, fun u t ht => ⟨e t, by simpa [G] using ht, by simp⟩⟩⟩
  obtain ⟨f, hfs, hf⟩ := h1
  refine ⟨_, G, ⟨f s205x, hc.image hf hfs⟩, s205_present_image hp0.le hp1.le hP ⟨f, hfs, hf⟩,
    fun hv => hnv' (ValidOn.of_mapsOnto h2 hv)⟩

/-- On a present frame refuting `φ`, `P_n(φ) → 0`. -/
lemma s205_tendsto_zero (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {S α : Type*} {G : S → S → Prop}
    (hP : Present p G) {φ : Formula α} (hnv : ¬ ValidOn G φ) :
    Tendsto (fun n => Pn p n φ) atTop (𝓝 0) := by
  have hle : ∀ n, Pn p n φ ≤ 1 - prob p (fun E : Config n => MapsOnto (rel E) G) := by
    intro n
    have hsum := prob_add_not (p := p) (fun E : Config n => MapsOnto (rel E) G)
    have : Pn p n φ ≤ prob p (fun E : Config n => ¬ MapsOnto (rel E) G) :=
      prob_mono hp0 hp1 fun E hv hm => hnv (ValidOn.of_mapsOnto hm hv)
    linarith
  have hlim : Tendsto (fun n => 1 - prob p (fun E : Config n => MapsOnto (rel E) G)) atTop
      (𝓝 0) := by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hP
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => prob_nonneg hp0 hp1 _) hle

/-- The filter of sets of density one is not trivial. -/
lemma s205_densityFilter_neBot : densityFilter.NeBot := by
  refine ⟨fun h => ?_⟩
  have h0 : (∅ : Set ℕ) ∈ densityFilter := by rw [h]; exact Filter.mem_bot
  have hz : DensityZero Set.univ := by simpa [mem_densityFilter] using h0
  have hone : ∀ n, 1 ≤ n → densityFrac Set.univ n = 1 := by
    intro n hn
    have : (Set.univ ∩ Set.Iio n).ncard = n := by
      rw [Set.univ_inter, ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
    rw [densityFrac, this]
    field_simp
  have : Tendsto (densityFrac Set.univ) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn using (hone n hn).symm)
  have := tendsto_nhds_unique hz this
  norm_num at this

/-- A formula with `P_n → 0` is in no logic along a non-trivial filter `L ≤ atTop`. -/
lemma s205_notMem_MLF {α : Type*} {L : Filter ℕ} [L.NeBot] (hL : L ≤ atTop) {φ : Formula α}
    (h0 : Tendsto (fun n => Pn p n φ) atTop (𝓝 0)) : φ ∉ s096_MLF p L α := fun h1 => by
  have := tendsto_nhds_unique (h0.mono_left hL) h1
  norm_num at this

/-- **S205(a)**: at depth at most 2, `ML^r`, `L`, `ML^as`, `Λ`, `ML^d` and every `ML^as_A`
(`A` infinite) contain the same formulae (`0 < p < 1`). -/
theorem S205a (hp0 : 0 < p) (hp1 : p < 1) {φ : Formula ℕ} (hd : φ.depth ≤ 2) :
    (φ ∈ MLr ℕ ↔ φ ∈ s097LA p) ∧ (φ ∈ s097LA p ↔ φ ∈ MLas p ℕ) ∧
      (φ ∈ MLas p ℕ ↔ φ ∈ s203Lam p ℕ) ∧ (φ ∈ MLr ℕ ↔ φ ∈ MLd p ℕ) ∧
      (∀ A : Set ℕ, A.Infinite → (φ ∈ MLr ℕ ↔ φ ∈ MLasA p A ℕ)) := by
  obtain ⟨hLas, hasLam⟩ := S203b_sub (p := p) hp0 hp1.le
  have hrL : φ ∈ MLr ℕ → φ ∈ s097LA p := fun h => Derives.ax (Or.inl h)
  have hras : φ ∈ MLr ℕ → φ ∈ MLas p ℕ := fun h => s097_MLr_subset_MLas hp0 hp1.le h
  -- the key: outside `ML^r`, refuted on a present frame of `𝒞`
  have hkey : φ ∉ MLr ℕ → φ ∉ s203Lam p ℕ ∧ Tendsto (fun n => Pn p n φ) atTop (𝓝 0) := by
    intro hφ
    obtain ⟨k, G, hc, hP, hnv⟩ := s205_key hp0 hp1 hd hφ
    refine ⟨fun hΛ => hnv (hΛ k G hc fun hA => ?_), s205_tendsto_zero hp0.le hp1.le hP hnv⟩
    have := tendsto_nhds_unique hP hA
    norm_num at this
  have hΛr : φ ∈ s203Lam p ℕ → φ ∈ MLr ℕ := fun h => by
    by_contra hn; exact (hkey hn).1 h
  refine ⟨⟨hrL, fun h => hΛr (hasLam (hLas h))⟩, ⟨fun h => hLas h, fun h => hrL (hΛr (hasLam h))⟩,
    ⟨fun h => hasLam h, fun h => hras (hΛr h)⟩, ⟨fun h => MLas_subset_MLd hp0.le hp1.le (hras h),
    fun h => ?_⟩, fun A hA => ⟨fun h => MLas_subset_MLasA A (hras h), fun h => ?_⟩⟩
  · by_contra hn
    have := s205_densityFilter_neBot
    rw [MLd_eq hp0.le hp1.le] at h
    exact s205_notMem_MLF densityFilter_le_atTop (hkey hn).2 h
  · by_contra hn
    have : (atTop ⊓ 𝓟 A).NeBot := by
      rw [← Filter.frequently_iff_neBot]
      exact Nat.frequently_atTop_iff_infinite.2 hA
    rw [MLasA_eq] at h
    exact s205_notMem_MLF inf_le_left (hkey hn).2 h

/-- **S205(a), after the statement**: at depth at most 2 every formula has limiting probability
`0` or `1` (`0 < p < 1`). -/
theorem S205a_zero_one (hp0 : 0 < p) (hp1 : p < 1) {φ : Formula ℕ} (hd : φ.depth ≤ 2) :
    Tendsto (fun n => Pn p n φ) atTop (𝓝 1) ∨ Tendsto (fun n => Pn p n φ) atTop (𝓝 0) := by
  by_cases h : φ ∈ MLr ℕ
  · exact Or.inl (s097_MLr_subset_MLas hp0 hp1.le h)
  · obtain ⟨k, G, -, hP, hnv⟩ := s205_key hp0 hp1 hd h
    exact Or.inr (s205_tendsto_zero hp0.le hp1.le hP hnv)

end depthTwo

/-! ## (b): the formula `κ` -/

section kappa

variable {α W : Type*}

/-- `κ = ¬(◇◇p ∧ ◇◇¬p ∧ □□((¬p → ◇¬p ∧ ◇p) ∧ (p → ◇¬p ∧ □¬p)))`, with `p` the variable `a`. -/
def s205kappa (a : α) : Formula α :=
  neg (conj (dia (dia (var a))) (conj (dia (dia (neg (var a))))
    (box (box (conj (imp (neg (var a)) (conj (dia (neg (var a))) (dia (var a))))
      (imp (var a) (conj (dia (neg (var a))) (box (neg (var a))))))))))

/-- `κ` has depth 3. -/
theorem S205b_depth (a : α) : (s205kappa a).depth = 3 := by
  simp [s205kappa, Formula.depth]

/-- **S205(b)**: a 2-step complete frame refutes `κ` iff it has a kernel. -/
theorem S205b_kernel {R : W → W → Prop} (h2 : TwoStepComplete R) (a : α) :
    ¬ ValidOn R (s205kappa a) ↔ ∃ C, IsKernel R C := by
  constructor
  · intro h
    simp only [ValidOn, s205kappa, sat_neg, sat_conj, sat_dia, sat_box, sat_imp, sat_var,
      not_forall, not_not] at h
    obtain ⟨V, w, ⟨m, -, c, -, hc⟩, -, hβ⟩ := h
    have hβ' : ∀ u, (u ∉ V a → (∃ v, R u v ∧ v ∉ V a) ∧ ∃ v, R u v ∧ v ∈ V a) ∧
        (u ∈ V a → (∃ v, R u v ∧ v ∉ V a) ∧ ∀ v, R u v → v ∉ V a) := fun u => by
      obtain ⟨m', hwm', hm'u⟩ := h2 w u
      exact hβ m' hwm' u hm'u
    refine ⟨V a, ⟨c, hc⟩, fun u hu v hv huv => ((hβ' u).2 hu).2 v huv hv, fun u hu => ?_⟩
    obtain ⟨v, huv, hv⟩ := ((hβ' u).1 hu).2
    exact ⟨v, hv, huv⟩
  · rintro ⟨C, ⟨c, hc⟩, hind, hsee⟩ hv
    have out : ∀ u, ∃ z, R u z ∧ z ∉ C := fun u => by
      obtain ⟨z, huz, hzc⟩ := h2 u c
      exact ⟨z, huz, fun hz => hind z hz c hc hzc⟩
    have := hv (fun _ => C) c
    simp only [s205kappa, sat_neg, sat_conj, sat_dia, sat_box, sat_imp, sat_var] at this
    apply this
    obtain ⟨z, hcz, hz⟩ := out c
    refine ⟨?_, ?_, fun m _ u _ => ⟨fun hu => ⟨out u, ?_⟩, fun hu => ⟨out u, ?_⟩⟩⟩
    · obtain ⟨m, hcm, hmc⟩ := h2 c c
      exact ⟨m, hcm, c, hmc, hc⟩
    · obtain ⟨m, hcm, hmz⟩ := h2 c z
      exact ⟨m, hcm, z, hmz, hz⟩
    · obtain ⟨v, hv, huv⟩ := hsee u hu
      exact ⟨v, huv, hv⟩
    · exact fun v huv hvC => hind u hu v hvC huv

/-- **S205(b)**: a 2-step complete frame refutes `κ` iff it maps onto `K₂`. -/
theorem S205b_K2 {R : W → W → Prop} (h2 : TwoStepComplete R) (a : α) :
    ¬ ValidOn R (s205kappa a) ↔ MapsOnto R K2 :=
  (S205b_kernel h2 a).trans (mapsOnto_K2_iff h2).symm

/-- **S205(b)**: `κ ∈ ML^as` (`0 < p < 1`). -/
theorem S205b_mem {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (a : α) : s205kappa a ∈ MLas p α := by
  have hp := hp0.le
  set b : ℕ → ℝ := fun n => prob p (fun E : Config n => ∃ C, IsKernel (rel E) C)
  set t : ℕ → ℝ := fun n => prob p (fun E : Config n => ¬ TwoStepComplete (rel E))
  have hb : Tendsto b atTop (𝓝 0) := S001 hp0 hp1
  have ht : Tendsto t atTop (𝓝 0) := tendsto_prob_not_twoStep hp hp1.le hp0
  refine mem_MLas_of_lower hp hp1.le (fun n => 1 - (b n + t n))
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hb.add ht)) fun n => ?_
  have hsum := prob_add_not (p := p) (fun E : Config n => ValidOn (rel E) (s205kappa a))
  have : prob p (fun E : Config n => ¬ ValidOn (rel E) (s205kappa a)) ≤ b n + t n := by
    refine (prob_mono hp hp1.le fun E h => ?_).trans (prob_or_le hp hp1.le _ _)
    by_cases h2 : TwoStepComplete (rel E)
    · exact Or.inl ((S205b_kernel h2 a).1 h)
    · exact Or.inr h2
  simp only [Pn]
  linarith

/-- **S205(b)**: `κ ∉ ML^r` (`K₂` validates `ML^r` and refutes `κ`). -/
theorem S205b_notMem (a : α) : s205kappa a ∉ MLr α := by
  intro h
  have hc : IsCentral K2 true := ⟨Or.inl rfl, fun _ => ⟨Or.inl rfl, Or.inr rfl⟩⟩
  refine (S205b_kernel hc.twoStepComplete a).2 ⟨{false}, ⟨false, rfl⟩, ?_, ?_⟩ (validOn_MLr hc h)
  · intro u hu v hv; simp_all [K2]
  · intro u hu
    simp only [Set.mem_singleton_iff] at hu
    exact ⟨false, rfl, by simp [K2, Bool.eq_true_of_ne_false hu]⟩

end kappa

/-! ## (b), general: every `χ_ℱ` has a form of depth 3 with `⌈log₂ |ℱ|⌉` variables -/

section general

variable {S : Type*} [Fintype S]

open Classical in
/-- `δ'`: `δ_ℱ` without its first group (the conjuncts `◇◇pᵢ`). -/
noncomputable def s205Rest (RF : S → S → Prop) : Formula S :=
  conj (fOr fun i => var i)
  (conj (fAnd fun ij : S × S => if ij.1 = ij.2 then top
          else imp (var ij.1) (neg (var ij.2)))
  (conj (fAnd fun ij : S × S => if RF ij.1 ij.2 then imp (var ij.1) (dia (var ij.2))
          else top)
        (fAnd fun ij : S × S => if RF ij.1 ij.2 then top
          else imp (var ij.1) (neg (dia (var ij.2))))))

lemma s205_delta_eq (RF : S → S → Prop) :
    delta RF = conj (fAnd fun i => dia (dia (var i))) (s205Rest RF) := rfl

/-- The depth-3 form `¬(⋀ᵢ ◇◇pᵢ ∧ □□δ')` of `χ_ℱ`. -/
noncomputable def s205Chi3 (RF : S → S → Prop) : Formula S :=
  neg (conj (fAnd fun i => dia (dia (var i))) (box (box (s205Rest RF))))

lemma s205_depth_fAnd {β ι : Type*} [Fintype ι] {f : ι → Formula β} {m : ℕ}
    (h : ∀ i, (f i).depth ≤ m) : (fAnd f).depth ≤ m :=
  s218_depth_bigAnd fun φ hφ => by
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hφ
    obtain ⟨i, rfl⟩ := hφ; exact h i

lemma s205_depth_fOr {β ι : Type*} [Fintype ι] {f : ι → Formula β} {m : ℕ}
    (h : ∀ i, (f i).depth ≤ m) : (fOr f).depth ≤ m :=
  s218_depth_bigOr fun φ hφ => by
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hφ
    obtain ⟨i, rfl⟩ := hφ; exact h i

lemma s205_depth_rest (RF : S → S → Prop) : (s205Rest RF).depth ≤ 1 := by
  classical
  simp only [s205Rest, Formula.depth, max_le_iff]
  refine ⟨s205_depth_fOr fun i => by simp [Formula.depth], s205_depth_fAnd fun ij => ?_,
    s205_depth_fAnd fun ij => ?_, s205_depth_fAnd fun ij => ?_⟩ <;>
    split_ifs <;> simp [Formula.depth, Formula.top]

lemma s205_depth_chi3 (RF : S → S → Prop) : (s205Chi3 RF).depth ≤ 3 := by
  have := s205_depth_rest RF
  simp only [s205Chi3, Formula.depth, max_le_iff]
  exact ⟨s205_depth_fAnd fun i => by simp [Formula.depth], by omega⟩

/-- Substituting formulae of depth 0 does not raise the depth. -/
lemma s205_depth_subst {β γ : Type*} (σ : β → Formula γ) (hσ : ∀ b, (σ b).depth = 0)
    (φ : Formula β) : (φ.subst σ).depth ≤ φ.depth := by
  induction φ with
  | var b => simp [Formula.subst, hσ]
  | falsum => simp [Formula.subst, Formula.depth]
  | neg φ ih => simpa [Formula.subst, Formula.depth] using ih
  | conj φ ψ ih1 ih2 => simp only [Formula.subst, Formula.depth]; omega
  | disj φ ψ ih1 ih2 => simp only [Formula.subst, Formula.depth]; omega
  | imp φ ψ ih1 ih2 => simp only [Formula.subst, Formula.depth]; omega
  | box φ ih => simp only [Formula.subst, Formula.depth]; omega
  | dia φ ih => simp only [Formula.subst, Formula.depth]; omega

/-- Composition of substitutions. -/
lemma s205_subst_subst {β γ δ : Type*} (τ : β → Formula γ) (σ : γ → Formula δ)
    (φ : Formula β) : (φ.subst τ).subst σ = φ.subst fun b => (τ b).subst σ := by
  induction φ <;> simp [Formula.subst, *]

/-- In `ML^r`, `χ_ℱ` implies its depth-3 form (frames with the extension property are 2-step
complete, where `□□` is the universal modality). -/
lemma s205_chi_imp_chi3 (RF : S → S → Prop) : imp (chi RF) (s205Chi3 RF) ∈ MLr S := by
  intro W R _ hEP V w
  have h2 := hEP.twoStepComplete
  simp only [sat_imp, chi, s205Chi3, sat_neg, sat_conj, sat_box, s205_delta_eq, sat_fAnd,
    sat_dia, sat_var]
  intro hchi ⟨hG, hrest⟩
  apply hchi
  intro m _ u _
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨m', _, z, _, hz⟩ := hG i
    obtain ⟨m'', hum'', hm''z⟩ := h2 u z
    exact ⟨m'', hum'', z, hm''z, hz⟩
  · obtain ⟨m', hwm', hm'u⟩ := h2 w u
    exact hrest m' hwm' u hm'u

/-- The binary code: `γ_i` is the complete conjunction of literals in `v_0, …, v_{r-1}` given by
the bits of `i`. -/
noncomputable def s205Code {n : ℕ} (r : ℕ) (i : Fin n) : Formula (Fin r) :=
  fAnd fun l : Fin r => if i.val.testBit l.val then var l else neg (var l)

lemma s205_code_depth {n r : ℕ} (i : Fin n) : (s205Code r i).depth = 0 :=
  Nat.le_zero.1 (s205_depth_fAnd fun l => by split_ifs <;> simp [Formula.depth])

/-- Two numbers below `2^r` with the same first `r` bits are equal. -/
lemma s205_eq_of_bits {r a b : ℕ} (ha : a < 2 ^ r) (hb : b < 2 ^ r)
    (h : ∀ l < r, a.testBit l = b.testBit l) : a = b := by
  refine Nat.eq_of_testBit_eq fun l => ?_
  by_cases hl : l < r
  · exact h l hl
  · have hr : 2 ^ r ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (not_lt.1 hl)
    rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]

/-- **S205(b), general statement**: for every frame `ℱ` on `Fin n` there is a formula `θ` of depth
at most 3 in `⌈log₂ n⌉` variables (`Fin (Nat.clog 2 n)`) whose renaming into `ℕ` is
interderivable with `χ_ℱ` over `ML^r`. -/
theorem S205b_general {n : ℕ} (RF : Fin n → Fin n → Prop) :
    ∃ θ : Formula (Fin (Nat.clog 2 n)), θ.depth ≤ 3 ∧
      Derives (MLr ℕ ∪ {chiNat RF}) (θ.subst (var ∘ Fin.val)) ∧
      Derives (MLr ℕ ∪ {θ.subst (var ∘ Fin.val)}) (chiNat RF) := by
  classical
  set r := Nat.clog 2 n
  have hn : n ≤ 2 ^ r := Nat.le_pow_clog (by norm_num) n
  set θ := (s205Chi3 RF).subst (s205Code r)
  have hθψ : θ.subst (var ∘ Fin.val) =
      (s205Chi3 RF).subst fun i => (s205Code r i).subst (var ∘ Fin.val) :=
    s205_subst_subst _ _ _
  refine ⟨θ, (s205_depth_subst _ (fun i => s205_code_depth i) _).trans (s205_depth_chi3 RF),
    ?_, ?_⟩
  · -- from `χ_ℱ` to the depth-3 form, then substitute the codes
    have hM : (imp (chi RF) (s205Chi3 RF)).subst (var ∘ Fin.val) ∈ MLr ℕ :=
      s203_MLr_subst (s205_chi_imp_chi3 RF) _
    have h3 : Derives (MLr ℕ ∪ {chiNat RF}) ((s205Chi3 RF).subst (var ∘ Fin.val)) :=
      Derives.mp (Derives.ax (Or.inl hM)) (Derives.ax (Or.inr rfl))
    let σ : ℕ → Formula ℕ := fun j =>
      if h : j < n then (s205Code r ⟨j, h⟩).subst (var ∘ Fin.val) else var j
    have := Derives.subst σ h3
    rw [s205_subst_subst] at this
    rw [hθψ]
    convert this using 2
    funext i
    simp [σ, Formula.subst, i.isLt]
  · by_cases hc : ∃ x, IsCentral RF x
    · obtain ⟨x, hx⟩ := hc
      refine S203a_MLr RF ?_
      rw [validOn_subst_var_iff Fin.val_injective]
      intro hv
      let V : Fin r → Set (Fin n) := fun l => {j | j.val.testBit l.val = true}
      have hV : (fun i => {u | Sat RF V (s205Code r i) u}) = fun i => {u | u = i} := by
        funext i
        ext j
        simp only [s205Code, sat_fAnd, Set.mem_ofPred_eq]
        constructor
        · intro hj
          refine Fin.ext (s205_eq_of_bits (lt_of_lt_of_le j.isLt hn) (lt_of_lt_of_le i.isLt hn)
            fun l hl => ?_)
          have := hj ⟨l, hl⟩
          by_cases hb : i.val.testBit l <;> simp_all [V]
        · rintro rfl l
          by_cases hb : j.val.testBit l.val <;> simp [hb, V]
      have hs := (sat_subst (s205Code r) V (s205Chi3 RF) x).1 (hv V x)
      rw [hV] at hs
      apply hs
      simp only [sat_conj, sat_fAnd, sat_dia, sat_box, sat_var, Set.mem_ofPred_eq]
      refine ⟨fun i => ⟨x, hx.1, i, (hx.2 i).1, rfl⟩, fun m _ u _ => ?_⟩
      have hd : Sat RF (fun i => {u | u = i}) (delta RF) u := by
        rw [sat_delta]
        refine ⟨fun i => ⟨x, (hx.2 u).2, i, (hx.2 i).1, rfl⟩, ⟨u, rfl⟩, ?_, ?_, ?_⟩
        · intro i j hij hi hj; exact hij (hi.symm.trans hj)
        · intro i j hij hi; exact ⟨j, by simp only [Set.mem_ofPred_eq] at hi; rwa [hi], rfl⟩
        · intro i j hij hi v huv hv
          simp only [Set.mem_ofPred_eq] at hi hv
          subst hi hv; exact hij huv
      rw [s205_delta_eq, sat_conj] at hd
      exact hd.2
    · exact Derives.ax (Or.inl (s203_chiNat_MLr hc))

/-- **S205(b), last sentence**: the formulae of depth at most 3 of `L` axiomatise `L` over
`ML^r`. -/
theorem S205b_axiomatise (p : ℝ) :
    s097LA p = {φ | Derives (MLr ℕ ∪ {ψ | ψ ∈ s097LA p ∧ ψ.depth ≤ 3}) φ} := by
  ext φ
  constructor
  · intro h
    refine s203_derives_trans ?_ h
    rintro ψ (hψ | ⟨F, hF, rfl⟩)
    · exact Derives.ax (Or.inl hψ)
    · obtain ⟨θ, hd, h1, h2⟩ := S205b_general F.2
      have hmem : θ.subst (var ∘ Fin.val) ∈ s097LA p :=
        s203_derives_trans (fun χ hχ => by
          rcases hχ with hχ | rfl
          · exact Derives.ax (Or.inl hχ)
          · exact Derives.ax (Or.inr ⟨F, hF, rfl⟩)) h1
      refine s203_derives_trans (fun χ hχ => ?_) h2
      rcases hχ with hχ | rfl
      · exact Derives.ax (Or.inl hχ)
      · refine Derives.ax (Or.inr ⟨hmem, ?_⟩)
        exact (s205_depth_subst _ (fun _ => rfl) _).trans hd
  · intro h
    refine s203_derives_trans (fun χ hχ => ?_) h
    rcases hχ with hχ | ⟨hχ, -⟩
    · exact Derives.ax (Or.inl hχ)
    · exact hχ

end general

end Modal
