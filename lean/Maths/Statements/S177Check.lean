import Maths.Statements.S183
import Maths.Statements.S168

/-!
# S177, tools: a checked certificate for surjective p-morphisms between code frames

Used by `Maths/Statements/S177.lean` (monograph Proposition 10.15, `prop:no-axiom-extension`).

Frames by code (`s017codeFrame m c` on `Option (Fin m)`, central point `none`). On the indices
`0, …, m` (`m` is the central point; `s183Idx`, `s183Pt`, `s183Arr` of `S183`), a map is a list
`f` of natural numbers (`s177F f u = f.getD u 0`).

* `s177MapOK m c m' c' f`: a Boolean test that `f` maps `{0, …, m}` into `{0, …, m'}`, onto,
  preserves arrows (forth), and has the back condition. `s177_pmorph` (correctness): then
  `a ↦ s183Pt m' (f (s183Idx a))` is a surjective p-morphism from `s017codeFrame m c` onto
  `s017codeFrame m' c'`; `s177_mapsOnto`.
* `s177_mapsOnto_of_ker`: two surjective p-morphisms from the same frame with the same kernel
  give a surjective p-morphism between their targets.
* `s177_present_of_mapsOnto`: an image of a present frame is present.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Modal.Random

/-- The value of a map given as a list. -/
def s177F (f : List ℕ) (u : ℕ) : ℕ := f.getD u 0

/-- The test that `f` is a surjective p-morphism from code frame `(m, c)` onto `(m', c')`, on
the indices `0, …, m` and `0, …, m'`. -/
def s177MapOK (m c m' c' : ℕ) (f : List ℕ) : Bool :=
  (List.range (m + 1)).all (fun u => decide (s177F f u < m' + 1)) &&
  (List.range (m' + 1)).all (fun t => (List.range (m + 1)).any fun u => s177F f u == t) &&
  (List.range (m + 1)).all (fun u => (List.range (m + 1)).all fun v =>
    !(s183Arr m c u v) || s183Arr m' c' (s177F f u) (s177F f v)) &&
  (List.range (m + 1)).all (fun u => (List.range (m' + 1)).all fun t =>
    !(s183Arr m' c' (s177F f u) t) ||
      (List.range (m + 1)).any fun v => s183Arr m c u v && s177F f v == t)

lemma s177_idx_pt {m k : ℕ} (hk : k < m + 1) : s183Idx (s183Pt m k) = k := by
  unfold s183Pt
  split_ifs with h
  · rfl
  · simp [s183Idx]; omega

/-- The map of a list. -/
def s177Map (m m' : ℕ) (f : List ℕ) (a : Option (Fin m)) : Option (Fin m') :=
  s183Pt m' (s177F f (s183Idx a))

/-- The index of the image. -/
lemma s177_idx_map {m c m' c' : ℕ} {f : List ℕ} (h : s177MapOK m c m' c' f = true)
    (a : Option (Fin m)) : s183Idx (s177Map m m' f a) = s177F f (s183Idx a) := by
  simp only [s177MapOK, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  exact s177_idx_pt (h.1.1.1 _ (s183_idx_lt a))

/-- **Correctness of the test.** -/
theorem s177_pmorph {m c m' c' : ℕ} {f : List ℕ} (h : s177MapOK m c m' c' f = true) :
    Function.Surjective (s177Map m m' f) ∧
      IsPMorphism (s017codeFrame m c) (s017codeFrame m' c') (s177Map m m' f) := by
  simp only [s177MapOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    List.any_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hrange, hsurj⟩, hforth⟩, hback⟩ := h
  have hidx : ∀ a : Option (Fin m), s183Idx (s177Map m m' f a) = s177F f (s183Idx a) :=
    fun a => s177_idx_pt (hrange _ (s183_idx_lt a))
  refine ⟨fun t => ?_, ⟨fun a b hab => ?_, fun a t ht => ?_⟩⟩
  · obtain ⟨u, hu, hut⟩ := hsurj _ (s183_idx_lt t)
    refine ⟨s183Pt m u, ?_⟩
    apply s183_idx_inj
    rw [hidx, s177_idx_pt hu, hut]
  · rw [s183_arr] at hab ⊢
    rw [hidx, hidx]
    rcases hforth _ (s183_idx_lt a) _ (s183_idx_lt b) with h1 | h1
    · rw [h1] at hab; exact absurd hab (by simp)
    · exact h1
  · rw [s183_arr, hidx] at ht
    rcases hback _ (s183_idx_lt a) _ (s183_idx_lt t) with h1 | ⟨v, hv, h1, h2⟩
    · rw [h1] at ht; exact absurd ht (by simp)
    · refine ⟨s183Pt m v, ?_, ?_⟩
      · rw [s183_arr, s177_idx_pt hv]; exact h1
      · apply s183_idx_inj
        rw [hidx, s177_idx_pt hv, h2]

theorem s177_mapsOnto {m c m' c' : ℕ} {f : List ℕ} (h : s177MapOK m c m' c' f = true) :
    MapsOnto (s017codeFrame m c) (s017codeFrame m' c') :=
  ⟨_, (s177_pmorph h).1, (s177_pmorph h).2⟩

/-- Two surjective p-morphisms with the same kernel: the second target maps onto the first. -/
theorem s177_mapsOnto_of_ker {W G H : Type*} {R : W → W → Prop} {RG : G → G → Prop}
    {RH : H → H → Prop} {f : W → G} {g : W → H} (hfs : Function.Surjective f)
    (hf : IsPMorphism R RG f) (hgs : Function.Surjective g) (hg : IsPMorphism R RH g)
    (hker : ∀ u v, g u = g v ↔ f u = f v) : MapsOnto RH RG := by
  set s := Function.surjInv hgs with hs
  have hgs' : ∀ h, g (s h) = h := Function.surjInv_eq hgs
  have hφ : ∀ u, f (s (g u)) = f u := fun u => (hker _ _).1 (hgs' _)
  refine ⟨fun h => f (s h), fun t => ?_, ⟨fun a b hab => ?_, fun a t ht => ?_⟩⟩
  · obtain ⟨u, rfl⟩ := hfs t
    exact ⟨g u, hφ u⟩
  · have hab' : RH (g (s a)) (g (s b)) := by rw [hgs', hgs']; exact hab
    obtain ⟨v, hv, hgv⟩ := hg.back (s a) (g (s b)) hab'
    have := hf.forth _ _ hv
    rwa [(hker _ _).1 hgv] at this
  · obtain ⟨v, hv, rfl⟩ := hf.back (s a) t ht
    have := hg.forth _ _ hv
    rw [hgs'] at this
    exact ⟨g v, this, hφ v⟩

/-- An image of a present frame is present. -/
theorem s177_present_of_mapsOnto {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {S S' : Type*}
    {RH : S → S → Prop} {RG : S' → S' → Prop} (hP : Present p RH) (h : MapsOnto RH RG) :
    Present p RG :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le hP tendsto_const_nhds
    (fun _ => prob_mono hp0 hp1 fun _ hE => hE.trans h) (fun _ => prob_le_one hp0 hp1 _)

end Modal
