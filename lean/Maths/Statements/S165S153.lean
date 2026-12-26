import Maths.Statements.S165Gen
import Maths.Statements.S153

/-!
# S165 (Corollary 165 = Corollary 7.48), the row 153 (class S)

**Statement (this row).** Let `p = 1/2` and `r ≥ 0`. A frame with `S153Hyp` (Theorem 153 in its
general Lean form; class 16121311) with `r` further complete points is present.

**Proof (the book's route, class S).** The partition of the Lean proof (`s153_map`) has the five
sets of the configuration as clusters and the rest central, so its non-central points lie in
`U`, `|U| = k + 2a + 2m ≤ 6L` (`s153_facts`). The second moment of the Lean proof (`s153_ratio`)
is reused unchanged, with the target `ℱ^{+r}` and the event `s165Ev r` added; Lemma 81
(`s165_plus_det`) gives the `ℱ^{+r}`-partition.

* `s165_153_map`: `s153_map` with the map exposed (a copy of its proof).
* `S165_153`.

**Not formalised.** Nothing of this row beyond the frames of `S153Hyp`.

Verified (AI session, 26 December 2026), not reviewed by a person.
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045 Modal.PatSM

variable {n : ℕ}

theorem s165_153_map {inv : Fin 5 → Fin 5} {RF : Option (Fin 5) → Option (Fin 5) → Prop}
    (H : S153Hyp inv RF) {k a m : ℕ} (hk : 1 ≤ k) (ha : 1 ≤ a) (hm : 1 ≤ m)
    {x : Fin n × Fin n → Bool} {ω : Fin 5 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s153S k a m)) (hG : s153Good ω x)
    (hE : s064Ev (k + 2 * a + 2 * m + 1) x) :
    ∃ f : Fin n → Option (Fin 5), Function.Surjective f ∧
      IsPMorphism (fun u v : Fin n => x (u, v) = true) RF f ∧
      ∀ z, f z ≠ none → z ∈ s062U ω := by
  classical
  have hdis : ∀ i j : Fin 5, i ≠ j → Disjoint (ω i) (ω j) := (s062_mem_cfg.1 hω).2
  set X' : Fin 5 → Finset (Fin n) := fun b => ω (inv b) with hX'
  have hX'd : ∀ i j, i ≠ j → Disjoint (X' i) (X' j) := fun i j h =>
    hdis _ _ fun h' => h (H.inv_inj h')
  have hmem : ∀ u (i : Fin 5), s059toF X' u = some i ↔ u ∈ X' i := fun u i =>
    s059toF_eq_some hX'd u i
  have hne : ∀ b, (ω b).Nonempty := by
    intro b
    rw [← Finset.card_pos, s153_card hω b]
    fin_cases b <;> simp [s153S] <;> omega
  -- a successor outside `U`
  have succA : ∀ u, ∃ v, v ∉ s062U ω ∧ x (u, v) = true := by
    intro u
    have h1 := (hE u u).1
    have hU : (s062U ω).card < k + 2 * a + 2 * m + 1 := by rw [s153_card_U hω]; omega
    obtain ⟨z, hz, hzU⟩ := s064_exists_out h1 hU
    exact ⟨z, hzU, (mem_filter.1 hz).2.2.1⟩
  have hout : ∀ v, v ∉ s062U ω → ∀ i, v ∉ X' i := fun v hv i h => hv (s062_sub_U ω _ h)
  -- the required arrows are present
  have hyes : ∀ u (b : Fin 5), (∀ c, u ∈ ω c → (c, b) ∉ s153Abs) →
      ∃ w ∈ ω b, x (u, w) = true := by
    intro u b hb
    by_cases hu : u ∈ s062U ω
    · obtain ⟨c, hc⟩ := s062_mem_U.1 hu
      rcases s153_abs_req c b (hb c hc) with ⟨rfl, rfl⟩ | ⟨r, hr, hrc⟩
      · exact ⟨u, hc, s153_loop1 hG hc⟩
      · obtain ⟨w, hw, -, hx⟩ := s153_to hG hr (Or.inl ⟨c, hc, hrc⟩)
        exact ⟨w, hw, hx⟩
    · obtain ⟨r, hr⟩ := s153_req_rq b
      obtain ⟨w, hw, -, hx⟩ := s153_to hG hr (Or.inr hu)
      exact ⟨w, hw, hx⟩
  have habs : ∀ a b : Fin 5, ¬ RF (some a) (some b) ↔ (inv a, inv b) ∈ s153Abs :=
    fun a b => by rw [H.arr, not_not]
  obtain ⟨s0, -⟩ := hne 0
  obtain ⟨v0, hv0, -⟩ := succA s0
  have hW : ∀ z, s059toF X' z ≠ none → z ∈ s062U ω := by
    intro z hz
    obtain ⟨i, -, hi⟩ :=
      mem_biUnion.1 (s165_toF_noncentral X' (mem_filter.2 ⟨mem_univ _, hz⟩))
    exact s062_mem_U.2 ⟨_, hi⟩
  refine (fun h => ⟨s059toF X', h.1, h.2, hW⟩)
    (s165_pm_toF RF x X' hX'd (fun i => hne _) ⟨v0, hout v0 hv0⟩ ?_ ?_)
  · intro u v hno'
    rcases hu : s059toF X' u with _ | a
    · rw [hu] at hno'; exact absurd (H.cen_out _) hno'
    rcases hv : s059toF X' v with _ | b
    · rw [hv] at hno'; exact absurd (H.cen_in _) hno'
    rw [hu, hv, habs] at hno'
    obtain ⟨e, he⟩ := s153_abs_forb _ _ hno'
    have hu' : u ∈ ω (s152P e).1 := by rw [he]; exact (hmem u a).1 hu
    have hv' : v ∈ ω (s152P e).2 := by rw [he]; exact (hmem v b).1 hv
    exact s153_forb hω hG e hu' hv'
  · intro u t ht
    rcases t with _ | j
    · obtain ⟨v, hv, hx⟩ := succA u
      exact ⟨v, s059toF_none (hout v hv), hx⟩
    have hj : ∀ c : Fin 5, u ∈ ω c → (c, inv j) ∉ s153Abs := by
      intro c huc hcj
      obtain ⟨b, hb⟩ : ∃ b, inv b = c := Finite.surjective_of_injective H.inv_inj c
      have hub : s059toF X' u = some b := (hmem u b).2 (by simp only [hX', hb]; exact huc)
      rw [hub, ← not_not (a := RF (some b) (some j)), habs, hb] at ht
      exact ht hcj
    obtain ⟨w, hw, hx⟩ := hyes u (inv j) hj
    exact ⟨w, (hmem w j).2 hw, hx⟩

open Filter Topology in
/-- **Corollary 165, row 153** (class S): a frame with `S153Hyp` (the general form of
Theorem 153; class 16121311) and `r` further complete points is present at `p = 1/2`. -/
theorem S165_153 {inv : Fin 5 → Fin 5} {RF : Option (Fin 5) → Option (Fin 5) → Prop}
    (H : S153Hyp inv RF) (r : ℕ) : Modal.Present (1 / 2) (Modal.s081Plus RF r) := by
  obtain ⟨G, hG1, hpos, hG⟩ := s153_ratio
  refine psm_present_half (Modal.s081Plus RF r)
    (fun n x => s064Ev (s153t n + 1) x ∧ s165Ev r n x) hG1 hpos hG ?_
    (s165_notEv_and (s153_pr_notEv_tendsto (fun n => s153t n + 1) ?_) r)
  · filter_upwards [s153_facts, s165_L_pow_le 1 6 (s165κ_pos r)] with n hf hL x ω hω hGx hE
    obtain ⟨f, hs, hpf, hW⟩ := s165_153_map H hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1 hω hGx hE.1
    have hc : IsCentral RF none := ⟨H.cen_out none, fun u => ⟨H.cen_out u, H.cen_in u⟩⟩
    refine s165_plus_det hc hE.2 f hs hpf _ hW ?_
    have hU : (s062U ω).card = s153t n := by
      rw [s062_card_U hω]
      show ∑ a, s153S (s153k n) (s153a n) (s153m n) a = _
      simp [s153S, s153t, Fin.sum_univ_five]
      ring
    have h6 := hf.2.2.2.2.2.2.2.1
    rw [hU]
    push_cast at h6
    simp only [pow_one] at hL
    linarith
  · filter_upwards [s153_facts] with n hf
    exact hf.2.2.2.2.2.2.2.1

end Modal.Random
