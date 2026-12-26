import Maths.Statements.S165Gen2
import Maths.Statements.S143Full

/-!
# S165 (Corollary 165 = Corollary 7.48), the row 143 (class S)

**Statement (this row).** Let `p = 1/2` and `r ≥ 0`. If `ℱ` satisfies `s143Hyp` (Theorem 143:
frame 215 with a complete point and a thin anchor; any labelling, all six cases, either loop),
then `ℱ^{+r}` is present.

**Proof (class S for the Lean partition).** The partition of the Lean proof
(`s143_mapsOnto_abs`) sends the clusters of frame 215 (`|U| = ∑ k_c ≤ KL`) to `P, S, C`, the
thin anchor `B` (`|B| = j = s187bJ n`, `2^{-j} L² ≤ 1`, so `j → ∞`) to `y`, the points
outside `U ∪ B` without an arrow into `B` to the host `K`, and the rest to the central point.
So the non-central points lie in `B ∪ U ∪ Z(B)`, which has `o(n)` points on the event of
Lemma 162. The second moment of the Lean proof (`s143_present_of`, through `s143_S184_gen`) is
rerun with the target `ℱ^{+r}` and the event `s165Ev r` added; Lemma 81 (`s165_plus_det`)
gives the `ℱ^{+r}`-partition. The book's extra event (E2) is not needed in this form: the
Lean partition already sends every point outside `B ∪ U ∪ Z(B)` to the central point.

* `s165_143_mapsOnto_abs`, `s165_143_mapsOnto`, `s165_143_present_of`: copies of
  `s143_mapsOnto_abs`, `s143_mapsOnto`, `s143_present_of` with the map exposed resp. for
  `ℱ^{+r}`.
* `S165_143`: a copy of `S143` (the reduction to `s143_present_of`) for `ℱ^{+r}`.

**Not formalised.** Nothing for this row: it is class S, as in the book's table; the event (E2)
is not needed, since the cluster in Z(B) is bounded by Lemma 162.

Verified (AI session, 26 December 2026), not reviewed by a person.
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

variable {n : ℕ}

section part

variable {m k : ℕ} {RG : Option (Fin m) → Option (Fin m) → Prop}

theorem s165_143_mapsOnto_abs {t h : Fin m} (e : Fin k → Fin m)
    (hc : ∀ a, RG none a ∧ RG a none)
    (hcov : ∀ u, u = t ∨ u = h ∨ ∃ i, e i = u)
    (hhost : ¬ RG (some h) (some t) ∧ (∀ u, u ≠ t → RG (some h) (some u)) ∧
      ∀ u, RG (some u) (some h))
    (he : ∀ i, e i ≠ t)
    {X : Fin k → Finset (Fin n)} (hX : ∀ a b, a ≠ b → Disjoint (X a) (X b))
    (hXne : ∀ a, (X a).Nonempty) {B : Finset (Fin n)} (hBne : B.Nonempty)
    (hBU : Disjoint B (s062U X)) {M : ℕ} (hUM : (s062U X).card ≤ M)
    {x : Fin n × Fin n → Bool}
    (hforth : ∀ a b u v, u ∈ X a → v ∈ X b → ¬ s187bRed RG e (some a) (some b) →
      x (u, v) = false)
    (hforthB : ∀ b u v, u ∈ B → v ∈ X b → ¬ RG (some t) (some (e b)) → x (u, v) = false)
    (hforthX : ∀ a u v, u ∈ X a → v ∈ B → ¬ RG (some (e a)) (some t) → x (u, v) = false)
    (hBB : ¬ RG (some t) (some t) → ∀ u ∈ B, ∀ v ∈ B, x (u, v) = false)
    (hback : ∀ u c, (∀ a, u ∈ X a → s187bRed RG e (some a) (some c)) →
      (u ∈ B → RG (some t) (some (e c))) → ∃ w ∈ X c, x (u, w) = true)
    (hhits : ∀ a, RG (some (e a)) (some t) → ∀ u ∈ X a, ∃ w ∈ B, x (u, w) = true)
    (hloop : RG (some t) (some t) → ∀ u ∈ B, ∃ w ∈ B, x (u, w) = true)
    (hH : ∀ v : Fin n, M + 1 ≤ (s147pool (univ \ B) (fun w => s187bEB B v w) x).card)
    (hC : ∀ v : Fin n, M + 1 ≤ (s147pool (univ \ B) (fun w => s187bCen B v w) x).card) :
    ∃ f : Fin n → Option (Fin m), Function.Surjective f ∧
      IsPMorphism (fun u v : Fin n => x (u, v) = true) RG f ∧
      ∀ z, f z ≠ none → z ∈ B ∪ s062U X ∪ s162Z x B := by
  classical
  set U := s062U X with hUdef
  set Z := s187bZ B x with hZdef
  have hht : h ≠ t := by
    intro e'; have h1 := hhost.1; have h2 := hhost.2.2 h; rw [e'] at h1 h2; exact h1 h2
  -- the clusters
  let f : Fin n → Option (Fin m) := fun v =>
    if v ∈ B then some t else if v ∈ U then (s059toF X v).map e
    else if v ∈ Z then some h else none
  have hBU' : ∀ v ∈ U, v ∉ B := fun v hv hb => Finset.disjoint_left.1 hBU hb hv
  have fB : ∀ v ∈ B, f v = some t := fun v hv => by simp only [f, hv, ↓reduceIte]
  have fω : ∀ c, ∀ v ∈ X c, f v = some (e c) := fun c v hv => by
    have hU : v ∈ U := s062_sub_U X c hv
    simp only [f, hBU' v hU, hU, ↓reduceIte, s059toF_some hX hv, Option.map_some]
  have fZ : ∀ v ∈ Z, v ∉ U → f v = some h := fun v hv hU => by
    have : v ∉ B := (s187b_mem_Z.1 hv).1
    simp only [f, this, hU, hv, ↓reduceIte]
  have fnone : ∀ v, v ∉ B → v ∉ Z → v ∉ U → f v = none := fun v h1 h2 h3 => by
    simp only [f, h1, h2, h3, ↓reduceIte]
  have hcls : ∀ v, (v ∈ B ∧ f v = some t) ∨ (∃ c, v ∈ X c ∧ f v = some (e c)) ∨
      (v ∈ Z ∧ v ∉ U ∧ f v = some h) ∨ (v ∉ B ∧ v ∉ Z ∧ v ∉ U ∧ f v = none) := by
    intro v
    by_cases h1 : v ∈ B
    · exact Or.inl ⟨h1, fB v h1⟩
    by_cases h3 : v ∈ U
    · obtain ⟨c, hc⟩ := s062_mem_U.1 h3
      exact Or.inr (Or.inl ⟨c, hc, fω c v hc⟩)
    by_cases h2 : v ∈ Z
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h3, fZ v h2 h3⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, fnone v h1 h2 h3⟩))
  -- a central successor
  have hcen : ∀ u, ∃ w, x (u, w) = true ∧ f w = none := by
    intro u
    obtain ⟨w, hw, hwU⟩ : ∃ w ∈ s147pool (univ \ B) (fun w => s187bCen B u w) x, w ∉ U := by
      by_contra hno
      push Not at hno
      have := card_le_card (show s147pool (univ \ B) (fun w => s187bCen B u w) x ⊆ U from hno)
      have := hC u
      omega
    simp only [s147pool, mem_filter, Finset.mem_sdiff, mem_univ, true_and] at hw
    obtain ⟨hwB, ⟨w', hw', hx'⟩, hx⟩ := hw
    have hwZ : w ∉ Z := fun hz => by
      rw [(s187b_mem_Z.1 hz).2 w' hw'] at hx'; exact Bool.false_ne_true hx'
    exact ⟨w, hx, fnone w hwB hwZ hwU⟩
  -- a successor in the host's cluster
  have hhs : ∀ u, ∃ w, x (u, w) = true ∧ f w = some h := by
    intro u
    obtain ⟨w, hw, hwU⟩ : ∃ w ∈ s147pool (univ \ B) (fun w => s187bEB B u w) x, w ∉ U := by
      by_contra hno
      push Not at hno
      have := card_le_card (show s147pool (univ \ B) (fun w => s187bEB B u w) x ⊆ U from hno)
      have := hH u
      omega
    simp only [s147pool, mem_filter, Finset.mem_sdiff, mem_univ, true_and] at hw
    obtain ⟨hwB, hz, hx⟩ := hw
    have hwZ : w ∈ Z := s187b_mem_Z.2 ⟨hwB, hz⟩
    exact ⟨w, hx, fZ w hwZ hwU⟩
  have hW : ∀ z, f z ≠ none → z ∈ B ∪ s062U X ∪ s162Z x B := by
    intro z hz
    rcases hcls z with ⟨hzB, -⟩ | ⟨c, hzc, -⟩ | ⟨hzZ, -, -⟩ | ⟨-, -, -, fz⟩
    · exact mem_union_left _ (mem_union_left _ hzB)
    · exact mem_union_left _ (mem_union_right _ (s062_sub_U X c hzc))
    · exact mem_union_right _ (by simpa [s162Z] using (s187b_mem_Z.1 hzZ).2)
    · exact absurd fz hz
  refine ⟨f, ?_, ⟨fun u v huv => ?_, fun u τ hτ => ?_⟩, hW⟩
  · -- surjective
    intro τ
    rcases τ with _ | u
    · obtain ⟨v, -⟩ := hBne
      obtain ⟨w, -, hw⟩ := hcen v
      exact ⟨w, hw⟩
    rcases hcov u with rfl | rfl | ⟨c, rfl⟩
    · obtain ⟨v, hv⟩ := hBne
      exact ⟨v, fB v hv⟩
    · obtain ⟨v, -⟩ := hBne
      obtain ⟨w, -, hw⟩ := hhs v
      exact ⟨w, hw⟩
    · obtain ⟨v, hv⟩ := hXne c
      exact ⟨v, fω c v hv⟩
  · -- forth
    rcases hcls u with ⟨hu, fu⟩ | ⟨a, hu, fu⟩ | ⟨hu, hu', fu⟩ | ⟨-, -, -, fu⟩ <;>
    rcases hcls v with ⟨hv, fv⟩ | ⟨b, hv, fv⟩ | ⟨hv, hv', fv⟩ | ⟨-, -, -, fv⟩ <;>
    rw [fu, fv] <;> try exact (hc _).1
    all_goals try exact (hc _).2
    · by_contra hl
      rw [hBB hl u hu v hv] at huv; exact Bool.false_ne_true huv
    · by_contra hl
      rw [hforthB b u v hu hv hl] at huv; exact Bool.false_ne_true huv
    · exact hhost.2.2 _
    · by_contra hl
      rw [hforthX a u v hu hv hl] at huv; exact Bool.false_ne_true huv
    · by_contra hab
      rw [hforth a b u v hu hv hab] at huv; exact Bool.false_ne_true huv
    · exact hhost.2.2 _
    · rw [(s187b_mem_Z.1 hu).2 v hv] at huv; exact (Bool.false_ne_true huv).elim
    · exact hhost.2.1 _ (he b)
    · exact hhost.2.2 _
  · -- back
    rcases τ with _ | τ
    · obtain ⟨w, hx, hw⟩ := hcen u
      exact ⟨w, hx, hw⟩
    rcases hcov τ with rfl | rfl | ⟨c, rfl⟩
    · -- into `P_y`
      rcases hcls u with ⟨hu, fu⟩ | ⟨a, hu, fu⟩ | ⟨hu, hU, fu⟩ | ⟨hu, hz, hU, fu⟩
      · rw [fu] at hτ
        obtain ⟨w, hw, hx⟩ := hloop hτ u hu
        exact ⟨w, hx, fB w hw⟩
      · rw [fu] at hτ
        obtain ⟨w, hw, hx⟩ := hhits a hτ u hu
        exact ⟨w, hx, fB w hw⟩
      · rw [fu] at hτ; exact absurd hτ hhost.1
      · have : ¬ (∀ w ∈ B, x (u, w) = false) := fun h' => hz (s187b_mem_Z.2 ⟨hu, h'⟩)
        push Not at this
        obtain ⟨w, hw, hx⟩ := this
        exact ⟨w, by simpa using hx, fB w hw⟩
    · obtain ⟨w, hx, hw⟩ := hhs u
      exact ⟨w, hx, hw⟩
    · -- into a small cluster
      have hu : ∀ a, u ∈ X a → s187bRed RG e (some a) (some c) := by
        intro a ha
        rcases hcls u with ⟨hu, -⟩ | ⟨a', ha', fu⟩ | ⟨-, hU, -⟩ | ⟨-, -, hU, -⟩
        · exact absurd hu (hBU' u (s062_sub_U X a ha))
        · have : a = a' := by
            by_contra hne; exact Finset.disjoint_left.1 (hX a a' hne) ha ha'
          subst this
          rw [fu] at hτ; exact hτ
        · exact absurd (s062_sub_U X a ha) hU
        · exact absurd (s062_sub_U X a ha) hU
      have huB : u ∈ B → RG (some t) (some (e c)) := by
        intro hb
        rw [fB u hb] at hτ; exact hτ
      obtain ⟨w, hw, hx⟩ := hback u c hu huB
      exact ⟨w, hx, fω c w hw⟩

end part

variable {m : ℕ} {RG : Option (Fin m) → Option (Fin m) → Prop}

theorem s165_143_mapsOnto {t h : Fin m} (e : Fin 3 → Fin m) {cs : Fin 6} {lp : Bool}
    (hRP : ∀ a b, s187bRed RG (s187cE t e) a b ↔ S143RP cs lp a b)
    (hc : ∀ a, RG none a ∧ RG a none)
    (hcov : ∀ u, u = t ∨ u = h ∨ ∃ i, e i = u)
    (hhost : ¬ RG (some h) (some t) ∧ (∀ u, u ≠ t → RG (some h) (some u)) ∧
      ∀ u, RG (some u) (some h))
    (he : ∀ i, e i ≠ t) {kk : Fin 3 → ℕ} (hk1 : ∀ c, 1 ≤ kk c) {j : ℕ} (hj : 1 ≤ j)
    {n : ℕ} {ω : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s187cS j kk))
    {x : Fin n × Fin n → Bool} (hG : s187cGood (S143RP cs lp) s187csc16976443359 ω x)
    (hEv : s143Ev j (∑ c, kk c) x) (hZ : s162Ev (1 / 2) n x) :
    ∃ f : Fin n → Option (Fin m), Function.Surjective f ∧
      IsPMorphism (fun u v : Fin n => x (u, v) = true) RG f ∧
      ∃ W : Finset (Fin n), (∀ z, f z ≠ none → z ∈ W) ∧
        (W.card : ℝ) ≤ j + ∑ c, kk c +
          (2 * n * (1 / 2 : ℝ) ^ (min j ⌈s059L n⌉₊) + s059L n ^ 3) := by
  classical
  obtain ⟨hc1, hd⟩ := s062_mem_cfg.1 hω
  have hres := s187c_res_mem hω
  simp only [s187cS_cs] at hres
  have hUc : (s062U (s187cRes ω)).card = ∑ c, kk c := s062_card_U hres
  have hBc : (ω (Fin.last 3)).card = j := by rw [hc1]; exact s187cS_last _ _
  have hE3 : s187cE t e 3 = t := s187cE_last t e
  have hBP : ω (Fin.last 3) ∈ powersetCard j (univ : Finset (Fin n)) :=
    mem_powersetCard.2 ⟨subset_univ _, hBc⟩
  have hA : ∀ a b u v, u ∈ ω a → v ∈ ω b →
      ¬ s187bRed RG (s187cE t e) (some a) (some b) → x (u, v) = false :=
    fun a b u v hu hv hab => hG.1 _ (s184_mem_A.2 ⟨a, b, mt (hRP _ _).2 hab, hu, hv⟩)
  have hBne : (ω (Fin.last 3)).Nonempty := Finset.card_pos.1 (by omega)
  have hWc : (((ω (Fin.last 3) ∪ s062U (s187cRes ω) ∪ s162Z x (ω (Fin.last 3))).card : ℕ) : ℝ) ≤
      j + ∑ c, kk c + (2 * n * (1 / 2 : ℝ) ^ (min j ⌈s059L n⌉₊) + s059L n ^ 3) := by
    have h1 := card_union_le (ω (Fin.last 3) ∪ s062U (s187cRes ω)) (s162Z x (ω (Fin.last 3)))
    have h2 := card_union_le (ω (Fin.last 3)) (s062U (s187cRes ω))
    have h3 := s165_Z_card hZ hBne
    rw [hBc] at h3
    have h4 : (((ω (Fin.last 3) ∪ s062U (s187cRes ω) ∪ s162Z x (ω (Fin.last 3))).card : ℕ) : ℝ)
        ≤ (ω (Fin.last 3)).card + (s062U (s187cRes ω)).card +
          (s162Z x (ω (Fin.last 3))).card := by exact_mod_cast h1.trans (by omega)
    rw [hBc, hUc, Nat.cast_sum] at h4
    rw [Nat.cast_sum]
    linarith
  refine (fun h => ?_) (s165_143_mapsOnto_abs e hc hcov hhost he (X := s187cRes ω)
    (s062_mem_cfg.1 hres).2
    (fun c => Finset.card_pos.1 (by rw [(s062_mem_cfg.1 hres).1 c]; exact hk1 c))
    (B := ω (Fin.last 3)) (Finset.card_pos.1 (by omega))
    (Finset.disjoint_left.2 fun v hv hvU => by
      obtain ⟨c, hc⟩ := s062_mem_U.1 hvU
      exact Finset.disjoint_left.1 (hd _ _ (Fin.castSucc_ne_last c).symm) hv hc)
    hUc.le ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun v => hEv.1 _ hBP v) (fun v => hEv.2 _ hBP v))
  · obtain ⟨f, hsf, hpf, hW⟩ := h
    exact ⟨f, hsf, hpf, _, hW, hWc⟩
  · intro a b u v hu hv hab
    exact hA a.castSucc b.castSucc u v hu hv (by simpa [s187bRed, hE3] using hab)
  · intro b u v hu hv hab
    exact hA (Fin.last 3) b.castSucc u v hu hv (by simpa [s187bRed, hE3] using hab)
  · intro a u v hu hv hab
    exact hA a.castSucc (Fin.last 3) u v hu hv (by simpa [s187bRed, hE3] using hab)
  · intro hl u hu v hv
    exact hA (Fin.last 3) (Fin.last 3) u v hu hv (by simpa [s187bRed, hE3] using hl)
  · intro u c hX hB
    obtain ⟨r', hr'⟩ := s187c_rq_surj s187csc16976443359 (tb := (c, true)) (Or.inl rfl)
    have happ : s184App (S143RP cs lp) ω u (s187cRq s187csc16976443359 r') := by
      intro d hd
      rw [hr']
      simp only [↓reduceIte]
      refine (hRP _ _).1 ?_
      induction d using Fin.lastCases with
      | last => simpa [s187bRed, hE3] using hB hd
      | cast d => simpa [s187bRed, hE3] using hX d hd
    obtain ⟨i, hi, hx⟩ := hG.2.1 u r' happ
    simp only [s062H, hr', ↓reduceIte, mem_product, mem_singleton] at hi
    refine ⟨i.2, hi.2, ?_⟩
    rw [show (u, i.2) = i from Prod.ext hi.1.symm rfl]; exact hx
  · intro a ha u hu
    exact hG.2.2 a.castSucc ((hRP _ _).1 (by simpa [s187bRed, hE3] using ha)) u hu
  · intro hl u hu
    exact hG.2.2 (Fin.last 3) ((hRP _ _).1 (by simpa [s187bRed, hE3] using hl)) u hu

theorem s165_143_present_of (RG : Option (Fin m) → Option (Fin m) → Prop)
    (t h : Fin m) (e : Fin 3 → Fin m) (cs : Fin 6) (lp : Bool)
    (hRP : ∀ a b, s187bRed RG (s187cE t e) a b ↔ S143RP cs lp a b)
    (hc : ∀ a, RG none a ∧ RG a none)
    (hcov : ∀ u, u = t ∨ u = h ∨ ∃ i, e i = u)
    (hhost : ¬ RG (some h) (some t) ∧ (∀ u, u ≠ t → RG (some h) (some u)) ∧
      ∀ u, RG (some u) (some h))
    (he : ∀ i, e i ≠ t) (r : ℕ) : Modal.Present (1 / 2) (Modal.s081Plus RG r) := by
  classical
  set sc := s187csc16976443359 with hscdef
  set a := s143a with hadef
  obtain ⟨K, hK, hM⟩ := s187b_size sc a
  set T₁ : ℕ → ℕ := fun n => ∑ b, s187cS (s187bJ n) (s184k sc a n) b with hT₁
  set Qf : (n : ℕ) → Finset (Fin n) → (Fin n × Fin n → Bool) → Finset (Fin n) :=
    fun n S x => s143Qf cs (T₁ n + s143capN n) x S with hQf
  refine s143_S184_gen S143R215 (S143RP cs lp) (s143X cs) (s143_ext cs lp) sc s143_sc a
    (s143_Xk cs) (φ₀ := ((251 / 500 : ℚ) : ℝ)) (by norm_num) s143_Phi (τ := (2 : ℕ) / (3 : ℕ))
    (by positivity) (by norm_num) s143_overlap Qf (Kq := K + 3) ?_ ?_ (Modal.s081Plus RG r)
    (fun n x => s143Ev (s187bJ n) (∑ c, s184k sc a n c) x ∧ s165Ev r n x)
    (s165_notEv_and (s143_Ev_tendsto hK _ hM) r) ?_
  · filter_upwards with n ω hω x hG
    obtain ⟨h1, h2⟩ := s143_Q hω hG
    have e1 : (Fin.last 3 : Fin 4) = 3 := rfl
    have e2 : sc.s.castSucc = (1 : Fin 4) := rfl
    rw [e1, e2]
    simp only [hQf, s143Qf]
    split_ifs with hh
    · exact h1
    · exact absurd h2 hh
  · filter_upwards [hM, s187b_J_facts, s184_facts sc a] with n hMn hJ F S x
    obtain ⟨-, hjj, -⟩ := hJ
    have hL1 : 1 ≤ s059L n := by linarith [F.L2]
    have hb := s143_card_Qf cs (T₁ n + s143capN n) x S
    have hT : (T₁ n : ℝ) ≤ K * s059L n + s059L n := by
      have e := s187c_sum_S (s187bJ n) (s184k sc a n)
      simp only [hT₁, e]
      rw [Nat.cast_add]
      have hj1 : (s187bJ n : ℝ) ≤ s059L n := by
        have : (0 : ℝ) ≤ s187bJ n := Nat.cast_nonneg _
        nlinarith
      linarith
    have hcap : (s143capN n : ℝ) ≤ s059L n ^ 2 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hcast : ((Qf n S x).card : ℝ) ≤ (T₁ n : ℝ) + s143capN n := by exact_mod_cast hb
    have hK0 : 0 ≤ K := hK.le
    nlinarith
  · have hj : Tendsto s187bJ atTop atTop := by
      refine s165_tendsto_of_pow s187bJ ?_
      filter_upwards [s187b_J_facts, s059_tendsto_L.eventually_ge_atTop 1] with n hJ hL
      rw [le_div_iff₀ (by positivity)]
      linarith [hJ.2.2]
    filter_upwards [s184_facts sc a, s187b_J_facts, hM,
      s165_sizeS2 s187bJ s187bJ hj hj (K + 1) (s165κ_pos r)] with n F hJ hMn hsz x ω hω hG hEv
    obtain ⟨f, hsf, hpf, W, hW, hWc⟩ :=
      s165_143_mapsOnto e hRP hc hcov hhost he F.k1 hJ.1 hω hG hEv.1 hEv.2.2
    refine s165_plus_det ⟨(hc none).1, fun u => ⟨(hc u).1, (hc u).2⟩⟩ hEv.2 f hsf hpf W hW ?_
    have hL1 : 1 ≤ s059L n := by linarith [F.L2]
    have hj1 : (s187bJ n : ℝ) ≤ s059L n := by
      have : (0 : ℝ) ≤ s187bJ n := Nat.cast_nonneg _
      nlinarith [hJ.2.1]
    have hp : 0 ≤ 2 * n * (1 / 2 : ℝ) ^ (min (s187bJ n) ⌈s059L n⌉₊) + s059L n ^ 3 := by
      have := s165_L_nonneg n
      positivity
    have hK0 : 0 ≤ K := hK.le
    nlinarith

/-- **Corollary 165, row 143** (class S): a frame with `s143Hyp` (any labelling, all six cases,
either loop at `y`) and `r` further complete points is present at `p = 1/2`. -/
theorem S165_143 (RF : Option (Fin 5) → Option (Fin 5) → Prop) [DecidableRel RF]
    (K S C P y : Fin 5) (hyp : s143Hyp RF K S C P y) (r : ℕ) :
    Modal.Present (1 / 2) (Modal.s081Plus RF r) := by
  classical
  obtain ⟨hnd, hc, h1, hKy, hyK, hcnt⟩ := hyp
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil] at hnd'
  obtain ⟨⟨hKS, hKC, hKP, hKy', -⟩, ⟨hSC, hSP, hSy, -⟩, ⟨hCP, hCy, -⟩, ⟨hPy, -⟩, -⟩ := hnd'
  have hSK := Ne.symm hKS; have hCK := Ne.symm hKC; have hPK := Ne.symm hKP
  have hCS := Ne.symm hSC; have hPS := Ne.symm hSP; have hPC := Ne.symm hCP
  have hyS := Ne.symm hSy; have hyC := Ne.symm hCy; have hyP := Ne.symm hPy
  have hyK' := Ne.symm hKy'
  -- the arrows among `K, S, C, P`
  have pres : ∀ a ∈ [K, S, C, P], ∀ b ∈ [K, S, C, P], (a, b) ∉ [(S, S), (C, S), (C, P)] →
      RF (some a) (some b) := fun a ha b hb hn => by
    by_contra hh; exact hn ((h1 a ha b hb).1 hh)
  have abs : ∀ a ∈ [K, S, C, P], ∀ b ∈ [K, S, C, P], (a, b) ∈ [(S, S), (C, S), (C, P)] →
      ¬ RF (some a) (some b) := fun a ha b hb hn => (h1 a ha b hb).2 hn
  -- covering
  have hcov : ∀ u, u = y ∨ u = K ∨ ∃ i, ![P, S, C] i = u := by
    have hcard : [K, S, C, P, y].toFinset.card = 5 := List.toFinset_card_of_nodup hnd
    have huniv : [K, S, C, P, y].toFinset = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hcard]; simp)
    intro u
    have hu : u ∈ [K, S, C, P, y].toFinset := by rw [huniv]; exact Finset.mem_univ _
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨1, rfl⟩)
    · exact Or.inr (Or.inr ⟨2, rfl⟩)
    · exact Or.inr (Or.inr ⟨0, rfl⟩)
    · exact Or.inl rfl
  -- the host
  have hhost : ¬ RF (some K) (some y) ∧ (∀ u, u ≠ y → RF (some K) (some u)) ∧
      ∀ u, RF (some u) (some K) := by
    refine ⟨hKy, fun u hu => ?_, fun u => ?_⟩
    · rcases hcov u with rfl | rfl | ⟨i, rfl⟩
      · exact absurd rfl hu
      · exact pres _ (by simp) _ (by simp) (by simp [hKS, hKC, hKP])
      · fin_cases i <;> exact pres _ (by simp) _ (by simp) (by simp [hKS, hKC])
    · rcases hcov u with rfl | rfl | ⟨i, rfl⟩
      · exact hyK
      · exact pres _ (by simp) _ (by simp) (by simp [hKS, hKC, hKP])
      · fin_cases i <;> exact pres _ (by simp) _ (by simp) (by simp [hKS, hKP])
  have he : ∀ i, ![P, S, C] i ≠ y := fun i => by
    fin_cases i
    · exact hPy
    · exact hSy
    · exact hCy
  -- the case
  have hcnt' : [decide (RF (some S) (some y)), decide (RF (some C) (some y)),
      decide (RF (some P) (some y)), decide (RF (some y) (some S)),
      decide (RF (some y) (some C)), decide (RF (some y) (some P))].countP (fun b => !b) = 1 :=
    hcnt
  obtain ⟨cs, g0, g1, g2, g3, g4, g5⟩ := s143_one_false _ _ _ _ _ _ hcnt'
  have hE : ∀ a : Fin 4, s187cE y ![P, S, C] a = ![P, S, C, y] a := fun a => by
    fin_cases a <;> rfl
  -- the old arrows
  have fPP := pres P (by simp) P (by simp) (by simp [hPS, hPC])
  have fPS := pres P (by simp) S (by simp) (by simp [hPS, hPC])
  have fPC := pres P (by simp) C (by simp) (by simp [hPS, hPC])
  have fSP := pres S (by simp) P (by simp) (by simp [hSC, hPS])
  have fSC := pres S (by simp) C (by simp) (by simp [hSC, hCS])
  have fCC := pres C (by simp) C (by simp) (by simp [hCS, hCP])
  have fSS := abs S (by simp) S (by simp) (by simp)
  have fCS := abs C (by simp) S (by simp) (by simp)
  have fCP := abs C (by simp) P (by simp) (by simp)
  have hRP : ∀ a b, s187bRed RF (s187cE y ![P, S, C]) a b ↔
      S143RP cs (decide (RF (some y) (some y))) a b := by
    intro a b
    rcases a with _ | a <;> rcases b with _ | b
    · simp [s187bRed, S143RP, s143bP, hc]
    · simp [s187bRed, S143RP, s143bP, hc]
    · simp [s187bRed, S143RP, s143bP, hc]
    · simp only [s187bRed, Option.map_some, hE, S143RP]
      fin_cases cs <;> simp at g0 g1 g2 g3 g4 g5 <;> fin_cases a <;> fin_cases b <;>
        simp [s143bP, s143Arr, g0, g1, g2, g3, g4, g5, fPP, fPS, fPC, fSP, fSC, fCC, fSS, fCS,
          fCP]
  exact s165_143_present_of RF y K ![P, S, C] cs _ hRP hc hcov hhost he r

end Modal.Random
