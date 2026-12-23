import Maths.Random.S187DClose

/-!
# S187D, part 6: the same seed, with the tiny cluster

`s187d_same_part`: for a configuration `ω` with the tiny cluster, the sum over the
configurations `ω'` with the same seed of `Pr(G⁺_ω ∧ G⁺_ω')` is at most

* (near choices, `|c \ c'| ≤ m₀`) `N_cl · q^{α⁺} e₀^{n-T⁺}`, by `s187d_uniq` (the seed and the
  chosen cluster determine the configuration, `P_t` included) and `s187d_pr_le`;
* (far choices) `q^{|E|} e₀^{-2j}` times the old far bound `s186g_same_far_sum` on the old
  clusters: `s187d_det` forces the same `P_t` and the same non-sub clusters (`Y` among them), so
  `s187d_PB_same` applies, and `ω' ↦ res ω'` is injective on these configurations.
-/

namespace Modal.GenSM

open Finset Modal.Random Modal.S045

variable {m n : ℕ}
variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {ch : S186gScheme m}
variable {Y : Fin m} {lp : Bool}

lemma s187d_res_inj {ω ω' : Fin (m + 1 + 1) → Finset (Fin n)} (h : s187cRes ω = s187cRes ω')
    (hP : s187dP ω = s187dP ω') : ω = ω' := by
  funext a
  induction a using Fin.lastCases with
  | last => exact hP
  | cast a => exact congrFun h a

lemma s187d_PB_nonneg {k : Fin (m + 1) → ℕ} (_hk : 0 ≤ s186gE ch (1 - 1 / 2) k)
    (ω ω' : Fin (m + 1) → Finset (Fin n)) : 0 ≤ s186gPB RF ch k ω ω' := by
  unfold s186gPB
  refine mul_nonneg (by positivity) (Finset.prod_nonneg fun v _ => ?_)
  have := Finset.sum_nonneg fun r (_ : r ∈ s186gAct ch) =>
    Finset.sum_nonneg fun r' (_ : r' ∈ s186gAct ch) =>
    (by positivity : (0 : ℝ) ≤ (1 - 1 / 2 : ℝ) ^
      (((s186gSpec RF ch ω).req r).H v ∪ ((s186gSpec RF ch ω').req r').H v).card)
  positivity

/-- **The same seed, with the tiny cluster.** -/
theorem s187d_same_part (hsc : S186gIs RF ch) (hYn : ¬ ch.InSub Y) (hYZ : ¬ ch.sc.HasZ Y)
    {k : Fin (m + 1 + 1) → ℕ} {ω : Fin (m + 1 + 1) → Finset (Fin n)} (hω : ω ∈ s062Cfg n k)
    (hQ : ch.u = none ∨ k (Fin.last m).castSucc = 0) {m₀ : ℕ} {ε η δ : ℝ} (hε0 : 0 ≤ ε)
    (hη0 : 0 ≤ η)
    (hε : ∀ t : Fin m, (1 - 1 / 2 : ℝ) ^ k t.castSucc.castSucc ≤ ε)
    (hη : ∀ t : Fin m, ch.InSub t → t ≠ ch.c → (1 - 1 / 2 : ℝ) ^ k t.castSucc.castSucc ≤ η)
    (hδ : ∑ r ∈ s186gAct ch, (if s186gCl (finSumFinEquiv.symm r) = ch.c then
          (1 - 1 / 2 : ℝ) ^ (k ch.c.castSucc.castSucc + m₀ + 1)
        else (1 - 1 / 2 : ℝ) ^ k (s186gCl (finSumFinEquiv.symm r)).castSucc.castSucc) +
        ((m + m : ℕ) : ℝ) ^ 2 * (ε ^ 2 + η) ≤ δ)
    (he0 : 0 < s187dE0 ch k) :
    ∑ ω' ∈ (s062Cfg n k).filter
        (fun ω' => ω' ch.sc.s.castSucc.castSucc = ω ch.sc.s.castSucc.castSucc),
        pr (1 / 2) (fun x => s187dG RF ch Y lp ω x ∧ s187dG RF ch Y lp ω' x) ≤
      s077bNcl (k ch.c.castSucc.castSucc) (k ch.c.castSucc.castSucc + k (s186gRi ch).castSucc) m₀ *
        ((1 - 1 / 2 : ℝ) ^ s187dAl RF ch Y lp k * s187dE0 ch k ^ (n - ∑ a, k a)) +
      (1 - 1 / 2 : ℝ) ^ s187dEn Y lp k / s187dE0 ch k ^ (2 * k (Fin.last (m + 1))) *
      ((1 - 1 / 2 : ℝ) ^ (2 * s186gAl RF ch (s187dKo k)) *
        2 ^ (s186gAl RF ch (s187dKo k) - s186gAlc ch (s187dKo k)) *
        (s187dE0 ch k ^ (2 * (n - (∑ a, s187dKo k a) - ∑ t ∈ s186gCh ch, s187dKo k t.castSucc)) *
          (1 + δ / s187dE0 ch k ^ 2) ^ n) *
        ((s187dKo k ch.c.castSucc + s187dKo k (s186gRi ch)).choose (s187dKo k ch.c.castSucc) : ℝ) *
        ∏ t ∈ s186gCh ch, s186gSigD n (s187dKo k t.castSucc)
          (s187dKo k ch.c.castSucc - (m₀ + 1))) := by
  classical
  set Cf := s062Cfg n k
  set C0 := Cf.filter fun ω' => ω' ch.sc.s.castSucc.castSucc = ω ch.sc.s.castSucc.castSucc
  set P : (Fin (m + 1 + 1) → Finset (Fin n)) → Prop := fun ω' =>
    (∀ t, ¬ ch.InSub t → ω t.castSucc.castSucc = ω' t.castSucc.castSucc) ∧
      s186gX ch (s187cRes ω) = s186gX ch (s187cRes ω') ∧ s187dP ω = s187dP ω'
  have hr := s187c_res_mem hω
  have hQ' : ch.u = none ∨ s187dKo k (Fin.last m) = 0 := hQ
  rw [← Finset.sum_filter_add_sum_filter_not C0 P]
  have hzero : ∑ ω' ∈ C0.filter (fun ω' => ¬ P ω'),
      pr (1 / 2) (fun x => s187dG RF ch Y lp ω x ∧ s187dG RF ch Y lp ω' x) = 0 := by
    refine Finset.sum_eq_zero fun ω' h => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 h
    obtain ⟨hc, h0⟩ := mem_filter.1 h1
    refine le_antisymm ?_ (pr_nonneg (by norm_num) (by norm_num) _)
    refine (pr_mono (by norm_num) (by norm_num) (B := fun _ => False) fun x ⟨g, g'⟩ => ?_).trans
      (le_of_eq (by unfold pr; simp))
    exact h2 (s187d_det hsc hYn hYZ hω hc hQ g g' h0.symm)
  rw [hzero, add_zero]
  set C1 := C0.filter P
  rw [← Finset.sum_filter_add_sum_filter_not C1
    (fun ω' => (ω ch.c.castSucc.castSucc \ ω' ch.c.castSucc.castSucc).card ≤ m₀)]
  refine add_le_add ?_ ?_
  · -- near choices
    set N := (powersetCard (k ch.c.castSucc.castSucc) (s186gX ch (s187cRes ω))).filter
      fun P' => (ω ch.c.castSucc.castSucc \ P').card ≤ m₀
    have h := gsm_close_le (p := 1 / 2) (by norm_num) (by norm_num) C0 (fun _ => (1 : ℝ))
      (s187dG RF ch Y lp) (fun ω' => ω' ch.c.castSucc.castSucc) N (fun _ => ((1 : ℕ) : ℝ))
      (fun _ _ => True) (s187dG RF ch Y lp ω)
      (C1.filter fun ω' => (ω ch.c.castSucc.castSucc \ ω' ch.c.castSucc.castSucc).card ≤ m₀)
      ((filter_subset _ _).trans (filter_subset _ _))
      (fun ω' hω' => by
        obtain ⟨h1, hm⟩ := mem_filter.1 hω'
        obtain ⟨h2, -, hX, -⟩ := mem_filter.1 h1
        obtain ⟨hc, -⟩ := mem_filter.1 h2
        refine mem_filter.2 ⟨mem_powersetCard.2 ⟨fun v hv => ?_, (s062_mem_cfg.1 hc).1 _⟩, hm⟩
        rw [hX]; unfold s186gX; exact mem_union_left _ (mem_union_left _ hv))
      (fun _ _ => zero_le_one)
      (fun κ _ x => gsm_mult_of_unique C0 (s187dG RF ch Y lp)
        (fun ω' => ω' ch.c.castSucc.castSucc) κ
        (fun _ => True) (fun _ _ _ _ _ => trivial)
        (fun ω₁ h₁ ω₂ h₂ x e₁ e₂ g₁ g₂ => s187d_uniq hsc hYn hYZ (mem_filter.1 h₁).1
          (mem_filter.1 h₂).1 hQ g₁ g₂ ((mem_filter.1 h₁).2.trans (mem_filter.1 h₂).2.symm)
          (e₁.trans e₂.symm)) x)
    simp only [one_mul, Nat.cast_one] at h
    refine h.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hN := s077b_card_near (ω ch.c.castSucc.castSucc) (s186gX ch (s187cRes ω))
      (fun v hv => by unfold s186gX; exact mem_union_left _ (mem_union_left _ hv))
      ((s062_mem_cfg.1 hω).1 _) (s186g_card_X hsc hr hQ') m₀
    have hG : pr (1 / 2) (fun x => s187dG RF ch Y lp ω x ∧ True) ≤
        (1 - 1 / 2 : ℝ) ^ s187dAl RF ch Y lp k * s187dE0 ch k ^ (n - ∑ a, k a) :=
      (pr_mono (by norm_num) (by norm_num) fun x h => h.1).trans (s187d_pr_le hω)
    exact mul_le_mul hN hG (pr_nonneg (by norm_num) (by norm_num) _) (s077b_Ncl_nonneg _ _ _)
  · -- far choices
    set Tp := C1.filter fun ω' =>
      ¬ (ω ch.c.castSucc.castSucc \ ω' ch.c.castSucc.castSucc).card ≤ m₀
    set To := (s062Cfg n (s187dKo k)).filter (fun ρ =>
      (∀ t, ¬ ch.InSub t → s187cRes ω t.castSucc = ρ t.castSucc) ∧
        s186gX ch (s187cRes ω) = s186gX ch ρ ∧
        m₀ < (s187cRes ω ch.c.castSucc \ ρ ch.c.castSucc).card)
    have hold := s186g_same_far_sum (RF := RF) hsc hr hQ' (m₀ := m₀) hε0 hη0 hε hη hδ he0
    set c0 := (1 - 1 / 2 : ℝ) ^ s187dEn Y lp k / s187dE0 ch k ^ (2 * k (Fin.last (m + 1)))
    have hc0 : 0 ≤ c0 := by have := he0.le; positivity
    have hinj : Set.InjOn (s187cRes (k := m + 1) (n := n)) (Tp : Set _) := by
      intro a ha b hb hab
      have ha' := (mem_filter.1 (mem_filter.1 ha).1).2.2.2
      have hb' := (mem_filter.1 (mem_filter.1 hb).1).2.2.2
      exact s187d_res_inj hab (ha'.symm.trans hb')
    calc ∑ ω' ∈ Tp, pr (1 / 2) (fun x => s187dG RF ch Y lp ω x ∧ s187dG RF ch Y lp ω' x)
        ≤ ∑ ω' ∈ Tp, c0 * s186gPB RF ch (s187dKo k) (s187cRes ω) (s187cRes ω') := by
          refine Finset.sum_le_sum fun ω' h => ?_
          obtain ⟨h1, hm⟩ := mem_filter.1 h
          obtain ⟨h2, hdet, hX, hPP⟩ := mem_filter.1 h1
          obtain ⟨hc, -⟩ := mem_filter.1 h2
          exact (s187d_pair_le hω hc).trans
            (s187d_PB_same hω hc hPP (hdet Y hYn) he0)
      _ = c0 * ∑ ρ ∈ Tp.image s187cRes, s186gPB RF ch (s187dKo k) (s187cRes ω) ρ := by
          rw [Finset.sum_image hinj, Finset.mul_sum]
      _ ≤ c0 * ∑ ρ ∈ To, s186gPB RF ch (s187dKo k) (s187cRes ω) ρ := by
          refine mul_le_mul_of_nonneg_left ?_ hc0
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun ρ h => ?_) fun ρ _ _ =>
            s187d_PB_nonneg he0.le _ _
          obtain ⟨ω', hT, rfl⟩ := mem_image.1 h
          obtain ⟨h1, hm⟩ := mem_filter.1 hT
          obtain ⟨h2, hdet, hX, -⟩ := mem_filter.1 h1
          obtain ⟨hc, -⟩ := mem_filter.1 h2
          exact mem_filter.2 ⟨s187c_res_mem hc, fun t ht => hdet t ht, hX, by
            simp only [s187cRes]; omega⟩
      _ ≤ _ := mul_le_mul_of_nonneg_left hold hc0

end Modal.GenSM
