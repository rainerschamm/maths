import Maths.Statements.S177Check

/-!
# Axiom frames by a checked certificate (tools for S13, S20, S148, S151 and the TIE classes)

A generalisation of the positive part of `Maths/Statements/S177.lean` (`S177_29951_axiom`) to any
code frame `s017codeFrame m c`, with a smaller enumeration: the congruences are read as
"first-occurrence lists" (`l[u] ≤ u`, `l[l[u]] = l[u]`), of which there are as many as there are
partitions (203 for six points), instead of all lists of values.

* `saxPhis n`: all lists `l` of length `n` with `l[i] ≤ i` (`n!` of them).
* `saxAxOK m c T tab`: a Boolean test that (i) every entry `(j, g)` of `tab` is a surjective
  p-morphism `g` (in the sense of `s177MapOK`) from frame `(m, c)` onto the frame `T[j]`, and
  (ii) every idempotent first-occurrence list on `0, …, m` that is not the identity and whose
  kernel is a congruence of `(m, c)` has the same kernel as some `g` of `tab`.
  (`saxCong`, `saxSameKer` are copies of `s177Cong`, `s177SameKer` of `S177Data.lean`.)
* `sax_image` (correctness): if the test passes, every image of `(m, c)` on `Fin k`, `k < m + 1`,
  is an image of a frame of `T`.
* `sax_axiom`: if the test passes, frame `(m, c)` is absent at `p`, and no frame of `T` is absent
  at `p`, then `(m, c)` is an axiom frame at `p` (`s168Axiom`).
* `saxFin m c` (the frame on `Fin (m+1)`, `0` central) and `sax_independent`: with S12
  (`S012_axiom`), the formula of an axiom frame does not follow from `ML^r` and the
  characteristic formulae of the absent frames not isomorphic to it.

**Proof.** A surjective p-morphism `f` onto a frame on `Fin k` with `k < m + 1` is not injective;
`φ(u) = min {v : f(v) = f(u)}` is an idempotent first-occurrence list with the kernel of `f`, not
the identity, and its kernel is a congruence. So some `g` of `tab` has the kernel of `f`, the
frame `T[j]` maps onto the target of `f` (`s177_mapsOnto_of_ker`), and an image of a frame that
is not absent is not absent (`s097_absent_of_mapsOnto`).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Modal.Random

/-- All lists `l` of length `n` with `l[i] ≤ i`. -/
def saxPhis : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (saxPhis n).flatMap fun l => (List.range (n + 1)).map fun a => l ++ [a]

/-- `l` is idempotent on `0, …, n-1`. -/
def saxIdem (n : ℕ) (l : List ℕ) : Bool :=
  (List.range n).all fun u => s177F l (s177F l u) == s177F l u

/-- `l` is the identity on `0, …, n-1`. -/
def saxIsId (n : ℕ) (l : List ℕ) : Bool :=
  (List.range n).all fun u => s177F l u == u

/-- The kernel of `r` (on the indices `0 … m`) is a congruence of the code frame `(m, c)` (a copy
of `s177Cong` of `S177Data.lean`). -/
def saxCong (m c : ℕ) (r : List ℕ) : Bool :=
  (List.range (m + 1)).all fun u => (List.range (m + 1)).all fun u' =>
    (List.range (m + 1)).all fun v =>
      !(s177F r u == s177F r u') || !(s183Arr m c u v) ||
        (List.range (m + 1)).any fun v' => s183Arr m c u' v' && s177F r v == s177F r v'

/-- `g` and `r` have the same kernel on `0 … n-1` (a copy of `s177SameKer`). -/
def saxSameKer (n : ℕ) (g r : List ℕ) : Bool :=
  (List.range n).all fun u => (List.range n).all fun v =>
    (s177F g u == s177F g v) == (s177F r u == s177F r v)

/-- The test (see the module docstring). -/
def saxAxOK (m c : ℕ) (T : List (ℕ × ℕ)) (tab : List (ℕ × List ℕ)) : Bool :=
  tab.all (fun ent => match T[ent.1]? with
    | some H => s177MapOK m c H.1 H.2 ent.2
    | none => false) &&
  (saxPhis (m + 1)).all fun r =>
    !(saxIdem (m + 1) r) || saxIsId (m + 1) r || !(saxCong m c r) ||
      tab.any fun ent => saxSameKer (m + 1) ent.2 r

lemma sax_mem_phis (φ : ℕ → ℕ) :
    ∀ n, (∀ i < n, φ i ≤ i) → (List.range n).map φ ∈ saxPhis n
  | 0, _ => by simp [saxPhis]
  | n + 1, h => by
    rw [List.range_succ, List.map_append, saxPhis, List.mem_flatMap]
    refine ⟨(List.range n).map φ, sax_mem_phis φ n fun i hi => h i (by omega), ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_map, List.mem_range]
    exact ⟨φ n, by have := h n (by omega); omega, rfl⟩

lemma sax_F_map (φ : ℕ → ℕ) {n u : ℕ} (hu : u < n) :
    s177F ((List.range n).map φ) u = φ u := by
  simp [s177F, hu]

/-- **Correctness of the test**: every image of `(m, c)` on `Fin k`, `k < m + 1`, is an image of
a frame of `T`. -/
theorem sax_image {m c : ℕ} {T : List (ℕ × ℕ)} {tab : List (ℕ × List ℕ)}
    (hok : saxAxOK m c T tab = true) {k : ℕ} {G : Fin k → Fin k → Prop} (hk' : k < m + 1)
    (hon : MapsOnto (s017codeFrame m c) G) :
    ∃ H ∈ T, MapsOnto (s017codeFrame H.1 H.2) G := by
  classical
  obtain ⟨f, hfs, hf⟩ := hon
  -- the first-occurrence function
  let g : ℕ → Fin k := fun u => f (s183Pt m u)
  have hex : ∀ u, ∃ v, g v = g u := fun u => ⟨u, rfl⟩
  let φ : ℕ → ℕ := fun u => Nat.find (hex u)
  have hφle : ∀ u, φ u ≤ u := fun u => Nat.find_min' (hex u) rfl
  have hφspec : ∀ u, g (φ u) = g u := fun u => Nat.find_spec (hex u)
  have hφeq : ∀ u u', φ u = φ u' ↔ g u = g u' := by
    intro u u'
    constructor
    · intro h; rw [← hφspec u, ← hφspec u', h]
    · intro h
      apply le_antisymm
      · exact Nat.find_min' (hex u) (by rw [hφspec u', h])
      · exact Nat.find_min' (hex u') (by rw [hφspec u, h])
  have hφidem : ∀ u, φ (φ u) = φ u := fun u => (hφeq _ _).2 (hφspec u)
  set l := (List.range (m + 1)).map φ with hl
  have hlF : ∀ u < m + 1, s177F l u = φ u := fun u hu => sax_F_map φ hu
  have hgidx : ∀ a, g (s183Idx a) = f a := fun a => by simp [g, s183_pt_idx]
  -- membership, idempotence, not the identity, congruence
  have hmem : l ∈ saxPhis (m + 1) := sax_mem_phis φ _ fun i _ => hφle i
  have hidem : saxIdem (m + 1) l = true := by
    simp only [saxIdem, List.all_eq_true, List.mem_range, beq_iff_eq]
    intro u hu
    rw [hlF u hu, hlF _ (lt_of_le_of_lt (hφle u) hu), hφidem]
  have hnid : saxIsId (m + 1) l = false := by
    have hninj : ¬ Function.Injective f := fun hinj => by
      have := Fintype.card_le_of_injective f hinj
      simp only [Fintype.card_option, Fintype.card_fin] at this
      omega
    simp only [Function.Injective, not_forall] at hninj
    obtain ⟨a, b, hab, hne⟩ := hninj
    have hia := s183_idx_lt a
    have hib := s183_idx_lt b
    have hne' : s183Idx a ≠ s183Idx b := fun h => hne (s183_idx_inj h)
    have hgab : g (s183Idx a) = g (s183Idx b) := by rw [hgidx, hgidx, hab]
    have hφab := (hφeq _ _).2 hgab
    rw [Bool.eq_false_iff]
    intro hall
    simp only [saxIsId, List.all_eq_true, List.mem_range, beq_iff_eq] at hall
    have h1 := hall _ hia
    have h2 := hall _ hib
    rw [hlF _ hia] at h1
    rw [hlF _ hib] at h2
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · have := hφle (s183Idx a); omega
    · have := hφle (s183Idx b); omega
  have hcong : saxCong m c l = true := by
    simp only [saxCong, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    intro u hu u' hu' v hv
    by_cases huu : s177F l u = s177F l u'
    · by_cases hab : s183Arr m c u v = true
      · right
        have hu0 := s177_idx_pt (m := m) hu
        have hu0' := s177_idx_pt (m := m) hu'
        have hv0 := s177_idx_pt (m := m) hv
        have hfu : f (s183Pt m u) = f (s183Pt m u') := by
          rw [hlF u hu, hlF u' hu', hφeq] at huu; exact huu
        have hR : s017codeFrame m c (s183Pt m u) (s183Pt m v) := by
          rw [s183_arr, hu0, hv0]; exact hab
        have h1 := hf.forth _ _ hR
        rw [hfu] at h1
        obtain ⟨b, hb, hfb⟩ := hf.back _ _ h1
        refine ⟨s183Idx b, s183_idx_lt b, ?_, ?_⟩
        · rw [s183_arr, hu0'] at hb; exact hb
        · rw [hlF v hv, hlF _ (s183_idx_lt b), hφeq, hgidx]; exact hfb.symm
      · left; right; simpa using hab
    · left; left; exact huu
  -- the table
  simp only [saxAxOK, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨h1, h2⟩ := hok
  have h3 := h2 l hmem
  rw [hidem, hnid, hcong] at h3
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true] at h3
  obtain ⟨ent, hent, hsk⟩ := h3
  have hm := h1 ent hent
  rcases hH : T[ent.1]? with _ | H
  · rw [hH] at hm; exact absurd hm (by simp)
  rw [hH] at hm
  obtain ⟨hgs, hg⟩ := s177_pmorph hm
  have hker : ∀ a b, s177Map m H.1 ent.2 a = s177Map m H.1 ent.2 b ↔ f a = f b := by
    intro a b
    simp only [saxSameKer, List.all_eq_true, List.mem_range, beq_iff_eq] at hsk
    have hs := hsk _ (s183_idx_lt a) _ (s183_idx_lt b)
    rw [hlF _ (s183_idx_lt a), hlF _ (s183_idx_lt b)] at hs
    have hφf : (φ (s183Idx a) == φ (s183Idx b)) = decide (f a = f b) := by
      rw [← hgidx a, ← hgidx b]
      by_cases h : g (s183Idx a) = g (s183Idx b)
      · simp [h, (hφeq _ _).2 h]
      · have : φ (s183Idx a) ≠ φ (s183Idx b) := fun h' => h ((hφeq _ _).1 h')
        simp [h, this]
    rw [hφf] at hs
    constructor
    · intro hab
      have := congrArg s183Idx hab
      rw [s177_idx_map hm, s177_idx_map hm] at this
      have h' : (s177F ent.2 (s183Idx a) == s177F ent.2 (s183Idx b)) = true := by simpa using this
      rw [hs] at h'
      simpa using h'
    · intro hab
      apply s183_idx_inj
      rw [s177_idx_map hm, s177_idx_map hm]
      have h' : decide (f a = f b) = true := by simp [hab]
      rw [← hs] at h'
      simpa using h'
  exact ⟨H, List.mem_of_getElem? hH, s177_mapsOnto_of_ker hfs hf hgs hg hker⟩

/-- **The axiom-frame criterion**: if the test passes, `(m, c)` is absent and no frame of `T` is
absent, then `(m, c)` is an axiom frame. -/
theorem sax_axiom {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {m c : ℕ} {T : List (ℕ × ℕ)}
    {tab : List (ℕ × List ℕ)} (hok : saxAxOK m c T tab = true)
    (hT : ∀ H ∈ T, ¬ Absent p (s017codeFrame H.1 H.2)) (hA : Absent p (s017codeFrame m c)) :
    s168Axiom p (s017codeFrame m c) := by
  refine ⟨hA, fun k G hk hon hAG => ?_⟩
  have hk' : k < m + 1 := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] using hk
  obtain ⟨H, hH, hMO⟩ := sax_image hok hk' hon
  exact hT H hH (s097_absent_of_mapsOnto hp0 hp1 hMO hAG)

/-- The code frame `(m, c)` on `Fin (m+1)` (`0` is the central point). -/
def saxFin (m c : ℕ) : Fin (m + 1) → Fin (m + 1) → Prop :=
  fun i j => s017codeFrame m c (finSuccEquiv m i) (finSuccEquiv m j)

lemma saxFin_central (m c : ℕ) : IsCentral (saxFin m c) 0 := by
  refine ⟨by simp [saxFin, s017codeFrame, s017codeB], fun u => ?_⟩
  simp only [saxFin, finSuccEquiv_zero]
  exact (s017codeFrame_central m c).2 _

/-- **With S12**: for an axiom frame `(m, c)` with `0 < p < 1`, `χ` of the frame (on
`Fin (m+1)`) does not follow from `ML^r` and the characteristic formulae of the absent frames not
isomorphic to it. -/
theorem sax_independent {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {m c : ℕ}
    (h : s168Axiom p (s017codeFrame m c)) :
    ¬ Derives (s012Others p (saxFin m c)) (chiNat (saxFin m c)) := by
  refine S012_axiom (saxFin_central m c) ?_
  rw [← s168Axiom_fin_iff]
  exact h.of_iso hp0 hp1 (finSuccEquiv m).symm fun u v => by simp [saxFin]

end Modal
