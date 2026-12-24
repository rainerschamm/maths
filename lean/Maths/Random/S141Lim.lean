import Maths.Random.S141Ev
import Maths.Random.S141Frame

/-!
# S141, part 5: Theorem 141 at `p = 1/2`

`s141_present`: under `S141Hyp` the frame is present. The second moment of `W` (the number of
configurations with `G_ω` and stage (d3)) is Theorem 79's generic `s079_present_half` with the
data `s141Dn σ` and **every pair of configurations declared far**: the bound
`2^{|A ∩ A'|} ≤ θ^{|U ∩ U'|}` holds for all pairs (`s141_Lam`, the book's (1) with Claim 0), so
there are no near pairs, the close term is `0`, and only `E_low > 0` is needed. This is the
book's step 2, which also treats every pair by the one inequality.

`W > 0` and the event `s141Ev` of step 3 (`S141Ev.lean`) give a partition (`s141_partition`).
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

lemma s141_valid (σ : S141Sig) (n : ℕ) : S079Valid (s141Dn σ n) where
  rq_inj := s141_rq_inj
  A_sub := s141_A_sub σ (s141q n)
  good_A := fun _ _ _ hG i hi => hG.1.1 i hi
  good_E := fun _ _ _ hG _ hv => s141_good_E hG.1 hv

lemma s141_sum_s (σ : S141Sig) (n : ℕ) : ∑ i, (s141Dn σ n).s i = s141t n := by
  simp [s141Dn, s141D, s141t, Fin.sum_univ_two]; ring

/-- **The probability of one configuration.** -/
lemma s141_pi (σ : S141Sig) : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s141Dn σ n).s,
    (1 - 1 / 2 : ℝ) ^ s141αn σ n * s141ι n *
      s062e0 (1 - 1 / 2) (s141Dn σ n).s (s141Dn σ n).rq ^ (n - ∑ i, (s141Dn σ n).s i) ≤
        pr (1 / 2) ((s141Dn σ n).Good ω) := by
  filter_upwards [s141_eps, s141_small] with n hε hsm
  obtain ⟨hx0, hx1, -, -, -⟩ := hsm
  intro ω hω
  have h := s141_pr_ge (σ := σ) (r := s141r n) (q := s141q n) (s := s141s n) hω
    (fun r => hε r) hx0 hx1
  rw [s141_sum_s]
  refine le_trans (le_of_eq ?_) h
  have hs : (s141Dn σ n).s = ![s141r n, s141q n + s141s n] := rfl
  have hrq : (s141Dn σ n).rq = s141rq := rfl
  rw [hs, hrq]
  unfold s141ι s141αn s141t
  ring

/-- A good configuration and the event of step 3 give a partition. -/
lemma s141_map {X : Type*} {RF : X → X → Prop} {cx cr cq cs c1 c2 : X} {σ : S141Sig}
    (H : S141Hyp RF cx cr cq cs c1 c2 σ) : ∀ᶠ n : ℕ in atTop, ∀ x,
    ∀ ω ∈ s062Cfg n (s141Dn σ n).s, (s141Dn σ n).Good ω x →
      s141Ev (s141q n) (s141s n) (s141r n) x →
      Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RF := by
  filter_upwards [s141_sizes, s059_tendsto_L.eventually_ge_atTop 16] with n hs hL
  obtain ⟨r1, -, -, -, -, s1, -, hq1, -⟩ := hs
  intro x ω hω hG hE
  have hω2 : ω ∈ s062Cfg n ![s141r n, s141q n + s141s n] := hω
  obtain ⟨c0, c1', c2', hd, hU⟩ := s141_X_facts hω2
  have hs1 : 1 ≤ s141s n := by
    have : (1 : ℝ) ≤ s141s n := by linarith
    exact_mod_cast this
  have hne : ∀ i, (s141X (s141q n) ω i).Nonempty := by
    have h0 : (s141X (s141q n) ω 0).Nonempty := Finset.card_pos.1 (by rw [c0]; omega)
    have h1 : (s141X (s141q n) ω 1).Nonempty := Finset.card_pos.1 (by rw [c1']; omega)
    have h2 : (s141X (s141q n) ω 2).Nonempty := Finset.card_pos.1 (by rw [c2']; omega)
    intro i; fin_cases i
    exacts [h0, h1, h2]
  -- successors outside the configuration with a given pattern
  have hout : ∀ u (a₁ a₂ : Bool), (a₁ || a₂) = true → ∃ v, v ∉ s062U ω ∧
      s141Ok x (s141X (s141q n) ω 1) (s141X (s141q n) ω 2) a₁ a₂ v ∧ x (u, v) = true := by
    intro u a₁ a₂ ha
    have h := hE _ _ c1' c2' (hd 1 2 (by decide)) u a₁ a₂ ha
    set F := (univ \ (s141X (s141q n) ω 1 ∪ s141X (s141q n) ω 2)).filter
      (fun v => s141Ok x (s141X (s141q n) ω 1) (s141X (s141q n) ω 2) a₁ a₂ v ∧ x (u, v) = true)
    by_contra hno
    push Not at hno
    have hsub : F ⊆ s141X (s141q n) ω 0 := by
      intro v hv
      obtain ⟨hv1, hok, hx⟩ := mem_filter.1 hv
      have h1 : v ∉ s141X (s141q n) ω 1 := fun h => (mem_sdiff.1 hv1).2 (mem_union_left _ h)
      have h2 : v ∉ s141X (s141q n) ω 2 := fun h => (mem_sdiff.1 hv1).2 (mem_union_right _ h)
      by_contra h0
      have hvU : v ∉ s062U ω := by
        rw [hU]; rintro (h | h | h)
        exacts [h0 h, h1 h, h2 h]
      exact hno v hvU hok hx
    have := card_le_card hsub
    rw [c0] at this
    omega
  refine s141_partition H hω2 hne hG ?_ ?_ ?_
  · intro u
    obtain ⟨v, hv, hok, hx⟩ := hout u false true rfl
    exact ⟨v, hv, hok.1.2 rfl, hx⟩
  · intro u
    obtain ⟨v, hv, hok, hx⟩ := hout u true false rfl
    exact ⟨v, hv, hok.2.2 rfl, hx⟩
  · intro u
    obtain ⟨v, hv, hok, hx⟩ := hout u true true rfl
    have e1 : ∃ w ∈ s141X (s141q n) ω 1, x (v, w) = true := by
      by_contra h; push Not at h
      exact absurd (hok.1.1 fun w hw => by simpa using h w hw) (by decide)
    have e2 : ∃ w ∈ s141X (s141q n) ω 2, x (v, w) = true := by
      by_contra h; push Not at h
      exact absurd (hok.2.1 fun w hw => by simpa using h w hw) (by decide)
    exact ⟨v, hv, e1, e2, hx⟩

/-! ## Theorem 141 -/

/-- **Theorem 141**: under `S141Hyp`, the frame is present at `p = 1/2`. -/
theorem s141_present {X : Type*} {RF : X → X → Prop} {cx cr cq cs c1 c2 : X} {σ : S141Sig}
    (H : S141Hyp RF cx cr cq cs c1 c2 σ) : Modal.Present (1 / 2) RF := by
  refine s079_present_half (m := 2) (R := 2) RF (s141Dn σ)
    (fun n x => s141Ev (s141q n) (s141s n) (s141r n) x)
    (s141αn σ) s141ι (fun _ => 0) (fun _ _ _ => True) (K := 3) (by norm_num)
    (Eventually.of_forall (s141_valid σ)) ?_
    (s141_ι_half.mono fun n h => by linarith) s141_ι_tendsto (s141_pi σ) ?_ ?_
    (s141_Lam H.sig) (Eventually.of_forall fun _ => le_rfl) ?_ (s141_Elow_pos σ) ?_
    (s141_map H) s141_notEv_tendsto
  · exact Eventually.of_forall fun n ω hω => s141_card_A hω
  · filter_upwards [s141_sizes] with n hs
    rw [s141_sum_s]
    exact hs.2.2.2.2.2.2.2.2
  · filter_upwards [s141_eps] with n hε r
    exact (hε r)
  · exact Eventually.of_forall fun n ω _ => by
      simp only [not_true_eq_false, Finset.filter_false, sum_empty, mul_zero, le_refl]
  · simp

end Modal.Random
