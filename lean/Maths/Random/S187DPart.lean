import Maths.Random.S187DGen
import Maths.Statements.S187C

/-!
# S187D, part 12: the partition with the tiny cluster over Theorem 186

`s187d_mapsOnto`: a good configuration of `s187dSpec` (the scheme with one choice of
`ℱ \ {t, hosts}` and the tiny cluster `P_t`) and the events of `S187C` (`s187cEv`, for all
`j`-sets) give a partition onto `ℱ`. It is `s187c_mapsOnto_abs` with `X` the clusters of the
points of `ℱ \ {t, hosts}`, `B = P_t`; the cluster `Q` of Theorem 186 goes, as there, to the
central point (or to a host: the abstract lemma does not look at it). `s187d_ev_map`: the
events fail rarely (`s187c_Ev_tendsto`).
-/

namespace Modal.GenSM

open Finset Filter Topology Modal.Random Modal.S045

variable {M m r : ℕ}

/-- **The partition** from a good configuration with the tiny cluster and the two events. -/
theorem s187d_mapsOnto {RG : Option (Fin M) → Option (Fin M) → Prop} [DecidableRel RG]
    {t : Fin M} (hs : Fin r → Fin M) (e : Fin m → Fin M) (Y : Fin m) (lp : Bool)
    (hc : ∀ a, RG none a ∧ RG a none)
    (hcov : ∀ u, u = t ∨ (∃ l, hs l = u) ∨ ∃ i, e i = u)
    (hhost : ∀ l, ¬ RG (some (hs l)) (some t) ∧ (∀ u, u ≠ t → RG (some (hs l)) (some u)) ∧
      ∀ u, RG (some u) (some (hs l)))
    (ht : ∀ u, u ≠ t → u ≠ e Y → RG (some t) (some u)) (htY : ¬ RG (some t) (some (e Y)))
    (he : ∀ i, e i ≠ t ∧ RG (some (e i)) (some t)) (hinj : Function.Injective e)
    (hlp : lp = true ↔ RG (some t) (some t))
    (ch : S186gScheme m) {kk : Fin (m + 1) → ℕ} (hk1 : ∀ c : Fin m, 1 ≤ kk c.castSucc)
    {j : ℕ} (hj : 1 ≤ j) {n : ℕ} {ω : Fin (m + 1 + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s187cS j kk)) {x : Fin n × Fin n → Bool}
    (hG : s187dG (s187bRed RG e) ch Y lp ω x) (hr : 0 < r)
    (hEv : s187cEv j (∑ c, kk c) r x) :
    Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RG := by
  classical
  obtain ⟨hc1, hd⟩ := s062_mem_cfg.1 hω
  have hres := s187c_res_mem (s187c_res_mem hω)
  simp only [s187cS_cs] at hres
  have hUc : (s062U (s187cRes (s187cRes ω))).card = ∑ c : Fin m, kk c.castSucc :=
    s062_card_U hres
  have hBc : (s187dP ω).card = j := by
    show (ω (Fin.last (m + 1))).card = j
    rw [hc1]; simp
  have hBP : s187dP ω ∈ powersetCard j (univ : Finset (Fin n)) :=
    mem_powersetCard.2 ⟨subset_univ _, hBc⟩
  have hUM : (s062U (s187cRes (s187cRes ω))).card ≤ ∑ c, kk c := by
    rw [hUc, Fin.sum_univ_castSucc]; exact Nat.le_add_right _ _
  have hBU : Disjoint (s187dP ω) (s062U (s187cRes (s187cRes ω))) := by
    refine Finset.disjoint_left.2 fun v hv hvU => ?_
    obtain ⟨c, hcv⟩ := s062_mem_U.1 hvU
    exact Finset.disjoint_left.1
      (hd _ _ (Fin.castSucc_ne_last c.castSucc).symm) hv hcv
  have hsubU : ∀ u ∈ s062U (s187cRes (s187cRes ω)), u ∈ s062U (s187cRes ω) := by
    intro u hu
    obtain ⟨c, hcu⟩ := s062_mem_U.1 hu
    exact s062_sub_U (s187cRes ω) c.castSucc hcu
  refine s187c_mapsOnto_abs hs e hc hcov hhost he (X := s187cRes (s187cRes ω))
    (s062_mem_cfg.1 hres).2
    (fun c => Finset.card_pos.1 (by rw [(s062_mem_cfg.1 hres).1 c]; exact hk1 c))
    (B := s187dP ω) (Finset.card_pos.1 (by omega)) hBU hUM ?_ ?_ ?_ ?_ ?_ ?_
    (fun v l hl => hEv.1 _ hBP v l hl) (fun v => hEv.2 _ hBP v) hr
  · intro a b u v hu hv hab
    exact s187d_negA hG (s184_mem_A.2 ⟨a.castSucc, b.castSucc, by simpa using hab, hu, hv⟩)
  · intro b u v hu hv hab
    have hb : b = Y := by
      by_contra hb
      exact hab (ht _ (he b).1 fun h => hb (hinj h))
    subst hb
    exact s187d_negPY hG hu hv
  · intro hl u hu v hv
    have hlp' : lp = false := by
      cases lp
      · rfl
      · exact absurd (hlp.1 rfl) hl
    exact s187d_negPP hG hlp' hu hv
  · intro u c hX hB
    refine s187d_R2 hG c u ?_ ?_
    · rw [s186g_mem_Nin]
      rintro ⟨a, ha, hua⟩
      rcases s186g_cases a with ⟨a', rfl⟩ | rfl
      · exact ha (by simpa using hX a' hua)
      · exact ha (s186g_rf_Q _)
    · rintro rfl huP
      exact htY (hB huP)
  · intro u hu
    exact s187d_hit hG (hsubU u hu)
  · intro hl u hu
    exact s187d_loop hG (hlp.2 hl) hu

/-- The events and the partition, for any window starts. -/
lemma s187d_ev_map {RG : Option (Fin M) → Option (Fin M) → Prop} [DecidableRel RG]
    {t : Fin M} (hs : Fin r → Fin M) (e : Fin m → Fin M) (Y : Fin m) (lp : Bool)
    (hc : ∀ a, RG none a ∧ RG a none)
    (hcov : ∀ u, u = t ∨ (∃ l, hs l = u) ∨ ∃ i, e i = u)
    (hhost : ∀ l, ¬ RG (some (hs l)) (some t) ∧ (∀ u, u ≠ t → RG (some (hs l)) (some u)) ∧
      ∀ u, RG (some u) (some (hs l)))
    (ht : ∀ u, u ≠ t → u ≠ e Y → RG (some t) (some u)) (htY : ¬ RG (some t) (some (e Y)))
    (he : ∀ i, e i ≠ t ∧ RG (some (e i)) (some t)) (hinj : Function.Injective e)
    (hlp : lp = true ↔ RG (some t) (some t)) (hr : 0 < r)
    (ch : S186gScheme m) (hsc : S186gIs (s187bRed RG e) ch) (hcc : ch.sc.Crit ch.c)
    (a : Fin m → ℝ) {ξ : ℝ} (hξ : 1 < ξ) (hξ2 : ch.u ≠ none → 2 ≤ ξ) :
    ∃ Ev : (n : ℕ) → (Fin n × Fin n → Bool) → Prop,
      Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ Ev n x)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ x, ∀ ω ∈ s062Cfg n (s187cS (s187bJ n) (s186gk ch a ξ n)),
        s187dG (s187bRed RG e) ch Y lp ω x → Ev n x →
          Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RG := by
  have hKt := s186g_Kt_pos (m := m) (a := a) hξ
  refine ⟨fun n x => s187cEv (s187bJ n) (∑ c, s186gk ch a ξ n c) r x,
    s187c_Ev_tendsto hKt _ ?_ hr, ?_⟩
  · filter_upwards [s186g_facts (a := a) hcc hξ hξ2] with n F
    exact s186g_T_le F hξ
  · filter_upwards [s186g_facts (a := a) hcc hξ hξ2, s187b_J_facts] with n F hJ x ω hω hG hEv
    refine s187d_mapsOnto hs e Y lp hc hcov hhost ht htY he hinj hlp ch (fun c => ?_) hJ.1 hω
      hG hr hEv
    by_cases hut : ch.u = some c
    · simp only [s186g_k_cs, hut, ↓reduceIte]; have := F.kcb; omega
    · rw [s186g_k_t hsc hut]; exact F.F.k1 c

end Modal.GenSM
