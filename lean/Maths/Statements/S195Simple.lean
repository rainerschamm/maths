import Maths.Statements.S195Bad
import Maths.Statements.S195a

/-!
# S195(b), the frames of the family are simple (monograph Theorem 10.33)

With the notation of `Maths/Statements/S195Omega.lean` to `S195Bad.lean`. The gadget is
`s198Frame (s195G G)` on `Option (Fin 6)`; the hypotheses on it (`s195GHyp G`): it is simple and
every gadget point has arrows to at most three gadget points (the book's
`|N(v)| ≥ r - 3`, Theorem 189(a)). The hypotheses on the patterns beyond `s195Hyp`
(`s195Hyp2 b`): `b 0, b 1, b 2` differ from `b 3` and from `𝟏`.

* `s195E3`: condition (E3) in the labelled frame. A frame *of `ℬ`* is one with `Ω` (that is,
  (F0) = the gadget and (E0), (E1), (E2)) and (E3).
* `S195a_labelled`: Theorem 195(a) for these labelled frames: in a frame of `ℬ` every
  congruence with at least two blocks has each of the points `0, …, s + 5` (the gadget and the
  special points) as a block on its own. From `S195a`, with (E1′) from (E1) and the bound on
  the gadget rows (`s195_meet`), and `s195_memC` (the abstract sets `C_j` are the sets
  `s195Cset`).
* `s195_simple`: a frame of `ℬ` without a witness event (`s199cWit (s+6) (h+6)`) is simple
  (no sink by `s195_noSink`; a congruence with two blocks and a block of two points gives a
  witness by `s199c_wit_of_cong`).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Modal.Random Modal.S225

variable {k h s : ℕ} {b : Fin 4 → Fin 6 → Bool} {cv : ℕ → Fin h → Bool}
  {G : Fin 6 → Fin 6 → Bool}

/-- The gadget as a labelled frame on `Option (Fin 6)`. -/
def s195G (G : Fin 6 → Fin 6 → Bool) : Fin 6 × Fin 6 → Bool := fun p => G p.1 p.2

/-- The hypotheses on the gadget: simple, and at most three arrows from each gadget point. -/
def s195GHyp (G : Fin 6 → Fin 6 → Bool) : Prop :=
  S225Simple (s198Frame (s195G G)) none ∧ ∀ i, (univ.filter fun j => G i j = true).card ≤ 3

/-- `b 0, b 1, b 2` differ from `b 3` and from `𝟏`. -/
def s195Hyp2 (b : Fin 4 → Fin 6 → Bool) : Prop :=
  ∀ l : Fin 4, l ≠ 3 → b l ≠ b 3 ∧ b l ≠ fun _ => true

/-- (E3) in the labelled frame. -/
def s195E3 (s : ℕ) (b : Fin 4 → Fin 6 → Bool) (cv : ℕ → Fin h → Bool) (hk : h + 6 ≤ k)
    (e : Fin k × Fin k → Bool) : Prop :=
  ∀ j ∈ Icc 1 s, (s195Cset s b cv hk e j).Nonempty ∧
    ∀ w : Fin k, 6 ≤ w.val → w.val ≠ j + 5 → ∃ c ∈ s195Cset s b cv hk e j, e (w, c) = true

/-! ## The embedding into the abstract family -/

/-- The gadget embedding. -/
def s195ι (hk6 : 6 ≤ k) : Option (Fin 6) → Option (Fin k) :=
  Option.map fun i => ⟨i.val, by omega⟩

/-- The special point `u_j` (the point `j + 5`). -/
def s195sp (k j : ℕ) : Option (Fin k) := s199cSpP k (j + 6)

/-- The `V`-patterns as sets. -/
def s195bS (hk6 : 6 ≤ k) (b : Fin 4 → Fin 6 → Bool) (l : ℕ) : Set (Option (Fin k)) :=
  {w | ∃ i : Fin 6, b ⟨l % 4, Nat.mod_lt _ (by norm_num)⟩ i = true ∧ w = some ⟨i.val, by omega⟩}

/-- The vectors as a relation. -/
def s195cvP (cv : ℕ → Fin h → Bool) (j i : ℕ) : Prop := ∃ hi : i - 1 < h, cv j ⟨i - 1, hi⟩ = true

lemma s195sp_eq {j : ℕ} (hj : j + 5 < k) : s195sp k j = some ⟨j + 5, hj⟩ := by
  simp [s195sp, s199cSpP, hj]

section F0

variable {e : Fin k × Fin k → Bool}

lemma s195_F0_G (hF : s195F0 s b G e) (i j : Fin 6) (hi : i.val < k) (hj : j.val < k) :
    e (⟨i.val, hi⟩, ⟨j.val, hj⟩) = G i j := by
  have := hF (⟨i.val, hi⟩, ⟨j.val, hj⟩)
    (mem_union_left _ (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, i.isLt⟩, mem_univ _⟩))
  rw [this]
  simp [s195fv, j.isLt, i.isLt]

lemma s195_F0_out (hF : s195F0 s b G e) {g q : Fin k} (hg : g.val < 6) (hq : 6 ≤ q.val) :
    e (g, q) = false := by
  have := hF (g, q) (mem_union_left _ (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, hg⟩,
    mem_univ _⟩))
  rw [this]
  simp [s195fv, show ¬ q.val < 6 by omega]

lemma s195_F0_sp (hF : s195F0 s b G e) {u : Fin k} (hu1 : 6 ≤ u.val) (hu2 : u.val < s + 6)
    (i : Fin 6) (hi : i.val < k) : e (u, ⟨i.val, hi⟩) = b 3 i := by
  have := hF (u, ⟨i.val, hi⟩) (mem_union_right _ (mem_product.2
    ⟨mem_filter.2 ⟨mem_univ _, hu1, hu2⟩, mem_filter.2 ⟨mem_univ _, i.isLt⟩⟩))
  rw [this]
  simp [s195fv, i.isLt, show ¬ u.val < 6 by omega]

end F0

lemma s195_memV (hk6 : 6 ≤ k) (w : Option (Fin k)) :
    w ∈ s195V (s195ι hk6) none ↔ ∃ w' : Fin k, w = some w' ∧ w'.val < 6 := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 ha
    exact ⟨⟨i.val, by omega⟩, rfl, i.isLt⟩
  · rintro ⟨w', rfl, hw'⟩
    exact ⟨some ⟨w'.val, hw'⟩, by simp, by simp [s195ι]⟩

lemma s195_mem_bS (hk6 : 6 ≤ k) {l : ℕ} (hl : l < 4) (i : Fin 6) :
    (some (⟨i.val, by omega⟩ : Fin k)) ∈ s195bS hk6 b l ↔ b ⟨l, hl⟩ i = true := by
  constructor
  · rintro ⟨i', hb, hi'⟩
    have : i' = i := Fin.ext (by simpa using congrArg Fin.val (Option.some.inj hi').symm)
    subst this
    simpa [Nat.mod_eq_of_lt hl] using hb
  · intro hb
    exact ⟨i, by simpa [Nat.mod_eq_of_lt hl] using hb, rfl⟩

/-- The `V`-pattern of a non-central point as a set. -/
lemma s195_Vpat (hk : h + 6 ≤ k) {e : Fin k × Fin k → Bool} (w' : Fin k) {l : ℕ} (hl : l < 4) :
    (∀ v ∈ s195V (s195ι (by omega : 6 ≤ k)) none,
      (s198Frame e (some w') v ↔ v ∈ s195bS (by omega) b l)) ↔
      (s195Pat hk e w').1 = b ⟨l, hl⟩ := by
  constructor
  · intro H
    funext i
    have := H (some ⟨i.val, by omega⟩) ((s195_memV _ _).2 ⟨_, rfl, i.isLt⟩)
    rw [s195_mem_bS (by omega) hl] at this
    exact Bool.coe_iff_coe.1 this
  · intro H v hv
    obtain ⟨w'', rfl, hw''⟩ := (s195_memV _ _).1 hv
    have := s195_mem_bS (b := b) (k := k) (by omega) hl ⟨w''.val, hw''⟩
    simp only at this
    rw [this, ← H]
    exact Bool.coe_iff_coe.2 rfl

/-- The arrow to the coordinate `i` (the special point `u_{i+1}`, the point `6 + i`). -/
lemma s195_R_coord (hk : h + 6 ≤ k) (e : Fin k × Fin k → Bool) (w' : Fin k) (i : Fin h) :
    s198Frame e (some w') (s195sp k (i.val + 1)) ↔ (s195Pat hk e w').2 i = true := by
  rw [s195sp_eq (by omega)]
  change e (w', _) = true ↔ e (w', _) = true
  have : (⟨i.val + 1 + 5, by omega⟩ : Fin k) = s195pt hk (.inr i) := Fin.ext (by
    simp [s195pt]; omega)
  rw [this]

open Classical in
/-- **The abstract sets `C_j` are the sets `s195Cset`.** -/
lemma s195_memC (hk : h + 6 ≤ k) (e : Fin k × Fin k → Bool) {j : ℕ} (hj : j ∈ Icc 1 s)
    (w : Option (Fin k)) :
    w ∈ s195C (s198Frame e) none (s195V (s195ι (by omega : 6 ≤ k)) none) (s195sp k) h s
      (s195bS (by omega) b) (s195cvP cv) j ↔ ∃ w', w = some w' ∧ w' ∈ s195Cset s b cv hk e j := by
  have hj' := mem_Icc.1 hj
  -- the pattern part
  have hpat : ∀ w' : Fin k, ((if j = 1 then ∀ v ∈ s195V (s195ι (by omega : 6 ≤ k)) none,
        (s198Frame e (some w') v ↔ v ∈ s195bS (by omega) b 1)
      else if j ≤ h + 1 then (∀ v ∈ s195V (s195ι (by omega : 6 ≤ k)) none,
        (s198Frame e (some w') v ↔ v ∈ s195bS (by omega) b 0)) ∧
        (∀ i, 1 ≤ i → i + 1 < j → s198Frame e (some w') (s195sp k i)) ∧
        ¬ s198Frame e (some w') (s195sp k (j - 1))
      else (∀ v ∈ s195V (s195ι (by omega : 6 ≤ k)) none,
        (s198Frame e (some w') v ↔ v ∈ s195bS (by omega) b 2)) ∧
        ∀ i, 1 ≤ i → i ≤ h → (s198Frame e (some w') (s195sp k i) ↔ s195cvP cv j i)) ↔
      s195In b cv j (s195Pat hk e w')) := by
    intro w'
    unfold s195In
    split_ifs with h1 h2
    · exact s195_Vpat hk w' (l := 1) (by norm_num)
    · rw [s195_Vpat hk w' (l := 0) (by norm_num)]
      refine and_congr_right fun _ => ?_
      constructor
      · rintro ⟨H1, H2⟩ i
        refine ⟨fun hi => (s195_R_coord hk e w' i).1 (H1 (i.val + 1) (by omega) (by omega)),
          fun hi => ?_⟩
        have := (s195_R_coord hk e w' i).not.1 (by rw [show i.val + 1 = j - 1 by omega]; exact H2)
        simpa using this
      · intro H
        refine ⟨fun i hi1 hij => ?_, ?_⟩
        · have := (s195_R_coord hk e w' ⟨i - 1, by omega⟩).2 ((H ⟨i - 1, by omega⟩).1
            (by simp; omega))
          rwa [show i - 1 + 1 = i by omega] at this
        · have h3 := (H ⟨j - 2, by omega⟩).2 (by simp; omega)
          intro hR
          have := (s195_R_coord hk e w' ⟨j - 2, by omega⟩).1
            (by rw [show j - 2 + 1 = j - 1 by omega]; exact hR)
          rw [h3] at this
          exact Bool.noConfusion this
    · rw [s195_Vpat hk w' (l := 2) (by norm_num)]
      refine and_congr_right fun _ => ?_
      constructor
      · intro H
        funext i
        have := H (i.val + 1) (by omega) (by omega)
        rw [s195_R_coord hk e w' i] at this
        unfold s195cvP at this
        simp only [add_tsub_cancel_right, Fin.eta] at this
        exact Bool.coe_iff_coe.1 (this.trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨i.isLt, h⟩⟩)
      · intro H i hi1 hih
        have := s195_R_coord hk e w' ⟨i - 1, by omega⟩
        rw [show i - 1 + 1 = i by omega] at this
        rw [this, H]
        exact ⟨fun h => ⟨by omega, h⟩, fun ⟨_, h⟩ => h⟩
  constructor
  · rintro ⟨hwx, hwV, hwsp, hw⟩
    obtain ⟨w', rfl⟩ := Option.ne_none_iff_exists'.1 hwx
    refine ⟨w', rfl, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, (hpat w').1 hw⟩⟩
    by_contra hlt
    by_cases h6 : w'.val < 6
    · exact hwV ((s195_memV _ _).2 ⟨w', rfl, h6⟩)
    · refine hwsp (w'.val - 5) (by omega) (by omega) ?_
      rw [s195sp_eq (by omega)]
      congr 1
      exact Fin.ext (by simp; omega)
  · rintro ⟨w', rfl, hw'⟩
    obtain ⟨hwW, hin⟩ := mem_filter.1 hw'
    have hws : s + 6 ≤ w'.val := (mem_filter.1 hwW).2
    refine ⟨Option.some_ne_none _, fun hV => ?_, fun i hi1 his hsp => ?_, (hpat w').2 hin⟩
    · obtain ⟨w'', h1, h2⟩ := (s195_memV _ _).1 hV
      rw [← Option.some.inj h1] at h2
      omega
    · rw [s195sp_eq (by omega)] at hsp
      have := congrArg Fin.val (Option.some.inj hsp)
      simp at this
      omega

/-! ## Theorem 195(a) for the labelled frames -/

/-- (E1′) from (E1), (E0) with four ones in `b 3`, and at most three arrows from each gadget
point. -/
lemma s195_meet (hk : h + 6 ≤ k) (hy : s195Hyp h s b cv) (hG : s195GHyp G)
    {e : Fin k × Fin k → Bool} (hΩ : s195Ω s b cv G hk e) :
    s195Meet (s198Frame e) none (s195V (s195ι (by omega : 6 ≤ k)) none) := by
  intro w hwx hwV v hv
  obtain ⟨w', rfl⟩ := Option.ne_none_iff_exists'.1 hwx
  have hw6 : 6 ≤ w'.val := by
    by_contra h6
    exact hwV ((s195_memV _ _).2 ⟨w', rfl, by omega⟩)
  obtain ⟨v', rfl, hv6⟩ := (s195_memV _ _).1 hv
  -- the row of `w'` on the gadget has at least four ones
  have h4 : 4 ≤ (univ.filter fun i : Fin 6 => e (w', ⟨i.val, by omega⟩) = true).card := by
    by_cases hws : s + 6 ≤ w'.val
    · have := (hΩ.2 w' (mem_filter.2 ⟨mem_univ _, hws⟩)).2
      exact this
    · have hrow : ∀ i : Fin 6, e (w', ⟨i.val, by omega⟩) = b 3 i := fun i =>
        s195_F0_sp hΩ.1 hw6 (by omega) i _
      simp only [hrow]
      exact hy.1 3
  -- the row of `v'` has at most three
  have h3 := hG.2 ⟨v'.val, hv6⟩
  have hex : ∃ i : Fin 6, e (w', ⟨i.val, by omega⟩) = true ∧ G ⟨v'.val, hv6⟩ i = false := by
    by_contra hno
    push Not at hno
    have hsub : (univ.filter fun i : Fin 6 => e (w', ⟨i.val, by omega⟩) = true) ⊆
        univ.filter fun i => G ⟨v'.val, hv6⟩ i = true := by
      intro i hi
      have := hno i (mem_filter.1 hi).2
      simp only [mem_filter, mem_univ, true_and]
      cases hG' : G ⟨v'.val, hv6⟩ i
      · exact absurd hG' this
      · rfl
    have := card_le_card hsub
    omega
  obtain ⟨i, hwi, hvi⟩ := hex
  refine ⟨some ⟨i.val, by omega⟩, (s195_memV _ _).2 ⟨_, rfl, i.isLt⟩, fun hR => ?_, hwi⟩
  change e (v', ⟨i.val, by omega⟩) = true at hR
  have := s195_F0_G hΩ.1 ⟨v'.val, hv6⟩ i (by omega) (by omega)
  simp only at this
  rw [this, hvi] at hR
  exact Bool.noConfusion hR

open Classical in
/-- **Theorem 195(a) for the labelled frames of `ℬ`**: every congruence with at least two
blocks has each of the points `0, …, s + 5` (the gadget and the special points) as a block on
its own. -/
theorem S195a_labelled (hk : h + 6 ≤ k) (hhs : h < s) (hs : s + 6 ≤ k)
    (hy : s195Hyp h s b cv) (hy2 : s195Hyp2 b) (hG : s195GHyp G)
    {e : Fin k × Fin k → Bool} (hΩ : s195Ω s b cv G hk e) (hE3 : s195E3 s b cv hk e)
    {θ : Setoid (Option (Fin k))} (hc : IsCongruence (s198Frame e) θ)
    (htwo : ∃ a b, ¬ θ a b) :
    ∀ v : Fin k, v.val < s + 6 → ∀ w, θ w (some v) → w = some v := by
  have hk6 : 6 ≤ k := by omega
  set R := s198Frame e
  set V := s195V (s195ι hk6) none
  have hx := s198Frame_central e
  have hRF : ∀ a c, R (s195ι hk6 a) (s195ι hk6 c) ↔ s198Frame (s195G G) a c := by
    rintro (_ | a) (_ | c)
    · exact Iff.rfl
    · exact Iff.rfl
    · exact Iff.rfl
    · change e (_, _) = true ↔ G a c = true
      rw [s195_F0_G hΩ.1 a c]
  have hclosed : ∀ a, a ≠ none → ∀ y, R (s195ι hk6 a) y → ∃ c, s195ι hk6 c = y := by
    rintro (_ | a) ha (_ | y) hR
    · exact absurd rfl ha
    · exact absurd rfl ha
    · exact ⟨none, rfl⟩
    · by_cases hy6 : y.val < 6
      · exact ⟨some ⟨y.val, hy6⟩, rfl⟩
      · change e (_, y) = true at hR
        rw [s195_F0_out hΩ.1 (by simp) (by omega)] at hR
        exact Bool.noConfusion hR
  have hιinj : Function.Injective (s195ι hk6) := Option.map_injective fun i i' h =>
    Fin.ext (by simpa using congrArg Fin.val h)
  have hb1 : ∀ l, l ≤ 2 → ∃ v ∈ V, v ∉ s195bS hk6 b l := by
    intro l hl
    have hne := (hy2 ⟨l, by omega⟩ (by intro h; have := congrArg Fin.val h; simp at this; omega)).2
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    refine ⟨some ⟨i.val, by omega⟩, (s195_memV _ _).2 ⟨_, rfl, i.isLt⟩, fun hm => hi ?_⟩
    exact (s195_mem_bS hk6 (by omega) i).1 hm
  have hb3 : ∀ l, l ≤ 2 → ∃ v ∈ V, ¬ (v ∈ s195bS hk6 b 3 ↔ v ∈ s195bS hk6 b l) := by
    intro l hl
    have hne := (hy2 ⟨l, by omega⟩ (by intro h; have := congrArg Fin.val h; simp at this; omega)).1
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    refine ⟨some ⟨i.val, by omega⟩, (s195_memV _ _).2 ⟨_, rfl, i.isLt⟩, fun hm => hi ?_⟩
    rw [s195_mem_bS hk6 (by norm_num) i, s195_mem_bS hk6 (by omega) i] at hm
    exact (Bool.coe_iff_coe.1 hm).symm
  have hE0 : ∀ i, 1 ≤ i → i ≤ s → ∀ v ∈ V, (R (s195sp k i) v ↔ v ∈ s195bS hk6 b 3) := by
    intro i hi1 his v hv
    obtain ⟨v', rfl, hv6⟩ := (s195_memV _ _).1 hv
    rw [s195sp_eq (by omega)]
    have := s195_mem_bS (b := b) (k := k) hk6 (l := 3) (by norm_num) ⟨v'.val, hv6⟩
    simp only at this
    rw [this]
    change e (_, v') = true ↔ _
    have h' := s195_F0_sp hΩ.1 (u := ⟨i + 5, by omega⟩) (by simp; omega) (by simp; omega)
      ⟨v'.val, hv6⟩ (by omega)
    simp only [Fin.eta] at h'
    rw [h']
    exact Iff.rfl
  have hE2 : ∀ j, 1 ≤ j → j ≤ s → ∀ c ∈ s195C R none V (s195sp k) h s (s195bS hk6 b)
      (s195cvP cv) j, ¬ R (s195sp k j) c := by
    intro j hj1 hjs c hc hR
    obtain ⟨c', rfl, hc'⟩ := (s195_memC hk e (mem_Icc.2 ⟨hj1, hjs⟩) c).1 hc
    obtain ⟨hcW, hin⟩ := mem_filter.1 hc'
    rw [s195sp_eq (by omega)] at hR
    have := (hΩ.2 c' hcW).1 ⟨j + 5, by omega⟩ (by simp; omega) (by simp; omega) (by simpa using hin)
    change e (_, c') = true at hR
    rw [this] at hR
    exact Bool.noConfusion hR
  have hE3' : ∀ j, 1 ≤ j → j ≤ s → (∃ c, c ∈ s195C R none V (s195sp k) h s (s195bS hk6 b)
      (s195cvP cv) j) ∧ ∀ w, w ≠ none → w ∉ V → w ≠ s195sp k j →
        ∃ c ∈ s195C R none V (s195sp k) h s (s195bS hk6 b) (s195cvP cv) j, R w c := by
    intro j hj1 hjs
    have hj := mem_Icc.2 ⟨hj1, hjs⟩
    obtain ⟨⟨c0, hc0⟩, hall⟩ := hE3 j hj
    refine ⟨⟨some c0, (s195_memC hk e hj _).2 ⟨c0, rfl, hc0⟩⟩, fun w hwx hwV hwj => ?_⟩
    obtain ⟨w', rfl⟩ := Option.ne_none_iff_exists'.1 hwx
    have hw6 : 6 ≤ w'.val := by
      by_contra h6; exact hwV ((s195_memV _ _).2 ⟨w', rfl, by omega⟩)
    have hwj' : w'.val ≠ j + 5 := by
      intro h'
      apply hwj
      rw [s195sp_eq (by omega)]
      exact congrArg some (Fin.ext h')
    obtain ⟨c, hc, hR⟩ := hall w' hw6 hwj'
    exact ⟨some c, (s195_memC hk e hj _).2 ⟨c, rfl, hc⟩, hR⟩
  obtain ⟨hV, hsp⟩ := S195a (R := R) (x := none) hG.1 hιinj rfl hRF hclosed hx hhs hb1 hb3 hE0
    (s195_meet hk hy hG hΩ) hE2 hE3' hc htwo
  intro v hv w hw
  by_cases h6 : v.val < 6
  · exact hV (some v) ((s195_memV _ _).2 ⟨v, rfl, h6⟩) w hw
  · have := hsp (v.val - 5) (by omega) (by omega) w
    rw [s195sp_eq (by omega)] at this
    have hv' : (⟨v.val - 5 + 5, by omega⟩ : Fin k) = v := Fin.ext (by simp; omega)
    rw [hv'] at this
    exact this hw

/-- **The frames of `ℬ` without a witness event are simple.** -/
theorem s195_simple (hk : h + 6 ≤ k) (hhs : h < s) (hs : s + 6 ≤ k)
    (hy : s195Hyp h s b cv) (hy2 : s195Hyp2 b) (hG : s195GHyp G)
    {e : Fin k × Fin k → Bool} (hΩ : s195Ω s b cv G hk e) (hE3 : s195E3 s b cv hk e)
    (hw : ¬ s199cWit (s + 6) (h + 6) e) : S225Simple (s198Frame e) none := by
  have hk6 : 6 ≤ k := by omega
  have hRF : ∀ a c, s198Frame e (s195ι hk6 a) (s195ι hk6 c) ↔ s198Frame (s195G G) a c := by
    rintro (_ | a) (_ | c)
    · exact Iff.rfl
    · exact Iff.rfl
    · exact Iff.rfl
    · change e (_, _) = true ↔ G a c = true
      rw [s195_F0_G hΩ.1 a c]
  have hclosed : ∀ a, a ≠ none → ∀ y, s198Frame e (s195ι hk6 a) y → ∃ c, s195ι hk6 c = y := by
    rintro (_ | a) ha (_ | y) hR
    · exact absurd rfl ha
    · exact absurd rfl ha
    · exact ⟨none, rfl⟩
    · by_cases hy6 : y.val < 6
      · exact ⟨some ⟨y.val, hy6⟩, rfl⟩
      · change e (_, y) = true at hR
        rw [s195_F0_out hΩ.1 (by simp) (by omega)] at hR
        exact Bool.noConfusion hR
  have hιinj : Function.Injective (s195ι hk6) := Option.map_injective fun i i' h =>
    Fin.ext (by simpa using congrArg Fin.val h)
  refine ⟨s195_noSink hG.1 hιinj rfl hRF hclosed ⟨some 0, by simp⟩, fun θ hθ => ?_⟩
  by_cases htot : ∀ u v, θ u v
  · exact Or.inl htot
  · right
    push Not at htot
    have hbl := S195a_labelled hk hhs hs hy hy2 hG hΩ hE3 hθ htot
    by_contra hnd
    push Not at hnd
    obtain ⟨a, c, hac, hne⟩ := hnd
    refine hw (s199c_wit_of_cong e θ hθ (fun i hi1 his w hwi => ?_) ⟨a, c, hac, hne⟩)
    rw [s199cSpP, dite_eq_left (by omega)] at hwi ⊢
    exact hbl ⟨i - 1, by omega⟩ (by simp; omega) w hwi

end Modal
