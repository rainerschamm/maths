import Maths.Random.S187BAsym
import Maths.Random.S187BGen186
import Maths.Random.S187BGen185
import Maths.Statements.S187

/-!
# S187B = Theorem 187 (a tiny hosted point in a determined scheme), the case without a source

Source: `thesis/statements/187-tiny-hosted-points.md`, monograph chapter 6 (`\stno{187}`),
checker `thesis/scripts/thm187_check.py`. Definitions and the first half of the uniform
property: `Maths/Statements/S187.lean`.

**Theorem 187** (book). Let `p = 1/2`. Suppose `ℱ` has a tiny-hosted point `t` such that
`ℱ' = ℱ \ t` satisfies the hypotheses of Theorem 185 or 186 with a scheme compatible with `t`.
Then `ℱ` is present.

## The Lean statements

`RG` on `Option (Fin m)`, central `none`; `t` tiny-hosted (`s187TinyHosted`) **without a source**
(`s187Src RG t = ∅`); its hosts are `hs l` (`l : Fin r`, `s187Hosts RG t` = the range of `hs`),
its other points `e i` (`i : Fin k`, `e` onto the rest, no restriction otherwise). Let
`ℱ \ {t, hosts}` be `s187bRed RG e`. Then `RG` is present at `p = 1/2` if `ℱ \ {t, hosts}`
satisfies
* **Theorem 184** (`S187B`; `S184`'s hypotheses: a plain determined scheme with `G = ∅`,
  `Φ(β(n)) ≥ φ₀ > 0` eventually, overlap constant `τ < 1`);
* **Theorem 186** (`S187B_186`; `S186`'s hypotheses: a scheme with one choice, without leaf
  groups or large points, (C1)–(C3), `τ < 1`);
* **Theorem 185** (`S187B_185`; `S185`'s hypotheses: leaf groups, merged frame `RF` with `π`,
  `idx`, group sizes `rg`, the restriction `rg_g < 2^{a_Y}` at every group source).
`s187b_present_data`, `s187b_present_data186`, `s187b_present_data185`: the same with closed
decidable data (as `s184r_present_of_data`, `s186g_present_of_data`, `s185r_present_of_data`).
Applications: `S187B_classes` (`Maths/Random/S187BAll.lean`), all **22** seven-point classes of
the statement file without a source (18 over 184, 3 over 186, 1 over 185); `S187B_codes`: these
are exactly the source-free entries of `s187Classes`.

Relation to the book: a scheme of `ℱ'` compatible with `t` has the hosts among its large
points; restricted to `ℱ \ {t, hosts}` it is a scheme of that frame. Lean's Theorems 184–186
have no large points, so here **all** large points of `ℱ'` are hosts of `t`; the restrictions
of `S185` (`r < 2^{a_Y}`) and `S186` (no leaf groups) are inherited. **Not covered: the case
with a source `Y`** (10 of the 32 classes: 16975921119, 16976437215, 16976443359, 16976443387,
16978018143, 17045519229, 17045519741, 17170431613, 17171348414, 17171406782). There `P_t ⊆
Z(P_Y)` changes the configurations, (R2) for `Y`, the first moment (the Poisson factor for
`|Z(P_Y)| = j`) and Lemmas C, D, E of the second moment, as the book says; that is not done.

## Approach (differs from the book)

Without a source the tiny point does not change the configurations, the first or the second
moment at all: `P_t` is chosen after the configuration. The second moment of Theorem 184 is
run unchanged for `ℱ \ {t, hosts}` (`s187b_S184_gen`: Theorem 184 with any target frame), and
the partition onto `ℱ` (`s187b_mapsOnto`) uses three events about fixed blocks of
`j = 2⌊log₂⌊log₂ n⌋⌋ + 2` consecutive points (`s187bEv`, probability → 1 by
`s187b_Ev_tendsto`): (A) for every set `U` of `|ω|` points some block avoids `U`, is independent
(or all loops, if `t` has a loop) and receives an arrow from every point of `U`; (B) every point
has a successor in each residue class mod `r` of the points outside a block that send no arrow
into it (these are the hosts' clusters); (C) every point has more than `|ω|` successors outside
a block that send an arrow into it (so one of them is central). This replaces the book's
reserved set `R`, its conditioning, the changes to Lemmas C, D, E and the uniform property with
its union over the sets `D`. The book's own route (with `P_t` inside the configuration) is
needed only when `t` has a source. For Theorems 185 and 186 the same events and the same
abstract partition lemma (`s187b_mapsOnto_abs`: any family of clusters of `ℱ \ {t, hosts}` with
no arrow where the frame has none and the arrows (R2) asks for) apply; in Theorem 186 the bulk
set `Q` is not a cluster, and its points go to the hosts' or the central cluster (as the book
says). The second moments are copied verbatim (`s187b_S184_gen`, `s187b_S186_gen`,
`s187b_S185_gen`), with only the final partition step replaced.

Verified 16 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Finset Filter Topology

variable {m k r : ℕ}

/-- The frame conditions used by the partition, from the book's definition. -/
lemma s187b_frame {RG : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RG] {t : Fin m}
    (hs : Fin r → Fin m) (e : Fin k → Fin m) (hT : s187TinyHosted RG t)
    (hY : s187Src RG t = ∅) (hH : ∀ h, h ∈ s187Hosts RG t ↔ ∃ l, hs l = h)
    (hcov : ∀ u, u ≠ t → u ∉ s187Hosts RG t → ∃ i, e i = u)
    (he : ∀ i, e i ≠ t ∧ e i ∉ s187Hosts RG t) :
    0 < r ∧ (∀ u, u = t ∨ (∃ l, hs l = u) ∨ ∃ i, e i = u) ∧
    (∀ l, ¬ RG (some (hs l)) (some t) ∧ (∀ u, u ≠ t → RG (some (hs l)) (some u)) ∧
      ∀ u, RG (some u) (some (hs l))) ∧
    (∀ u, u ≠ t → RG (some t) (some u)) ∧ (∀ i, e i ≠ t ∧ RG (some (e i)) (some t)) := by
  have hhost : ∀ h, s017IsHost RG none (some h) (some t) ↔ h ∈ s187Hosts RG t := fun h => by
    simp [s187Hosts]
  refine ⟨?_, fun u => ?_, fun l => ?_, fun u hu => ?_, fun i => ⟨(he i).1, ?_⟩⟩
  · obtain ⟨h, hh⟩ := hT.1
    obtain ⟨l, -⟩ := (hH h).1 ((hhost h).1 hh)
    exact Fin.pos l
  · by_cases h1 : u = t
    · exact Or.inl h1
    by_cases h2 : u ∈ s187Hosts RG t
    · exact Or.inr (Or.inl ((hH u).1 h2))
    · exact Or.inr (Or.inr (hcov u h1 h2))
  · have h := (hhost (hs l)).2 ((hH (hs l)).2 ⟨l, rfl⟩)
    obtain ⟨-, -, -, h1, h2, h3⟩ := h
    exact ⟨h1, fun u hu => h2 (some u) (by simp) (by simpa using hu),
      fun u => h3 (some u) (by simp)⟩
  · by_contra h
    have : u ∈ s187Src RG t := by simp [s187Src, hu, h]
    rw [hY] at this; exact absurd this (Finset.notMem_empty u)
  · by_contra h
    exact (he i).2 ((hhost (e i)).1 (hT.2.1 (e i) (he i).1 h))

/-- The total size of the configuration is at most `K L`. -/
lemma s187b_size (sc : S184Scheme k) (a : Fin k → ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ((∑ c, s184k sc a n c : ℕ) : ℝ) ≤ K * s059L n := by
  refine ⟨2 * (k + 1) * (2 : ℝ) ^ s184Aa a, by positivity, ?_⟩
  filter_upwards [s184_facts sc a] with n F
  have hL1 : 1 ≤ s059L n := by linarith [F.L2]
  have hA : (0 : ℝ) ≤ (2 : ℝ) ^ s184Aa a := by positivity
  push_cast
  calc ∑ c, (s184k sc a n c : ℝ) ≤ ∑ _c : Fin k, (2 : ℝ) ^ s184Aa a * (s059L n + 1) :=
        Finset.sum_le_sum fun c _ => F.kK c
    _ = k * ((2 : ℝ) ^ s184Aa a * (s059L n + 1)) := by simp
    _ ≤ 2 * (k + 1) * (2 : ℝ) ^ s184Aa a * s059L n := by
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
        have h1 : (k : ℝ) * (s059L n + 1) ≤ 2 * (k + 1) * s059L n := by nlinarith
        have h2 := mul_le_mul_of_nonneg_left h1 hA
        linarith

/-- The events and the partition, for any window starts. -/
lemma s187b_ev_map {RG : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RG] {t : Fin m}
    (hs : Fin r → Fin m) (e : Fin k → Fin m) (hT : s187TinyHosted RG t)
    (hY : s187Src RG t = ∅) (hH : ∀ h, h ∈ s187Hosts RG t ↔ ∃ l, hs l = h)
    (hcov : ∀ u, u ≠ t → u ∉ s187Hosts RG t → ∃ i, e i = u)
    (he : ∀ i, e i ≠ t ∧ e i ∉ s187Hosts RG t) (hc : ∀ a, RG none a ∧ RG a none)
    (sc : S184Scheme k) (a : Fin k → ℝ) :
    ∃ Ev : (n : ℕ) → (Fin n × Fin n → Bool) → Prop,
      Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ Ev n x)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ x, ∀ ω ∈ s062Cfg n (s184k sc a n), s184Good (s187bRed RG e) sc ω x →
        Ev n x → Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RG := by
  classical
  obtain ⟨hr, hcov', hhost, ht, he'⟩ := s187b_frame hs e hT hY hH hcov he
  obtain ⟨K, hK, hM⟩ := s187b_size sc a
  refine ⟨fun n x => s187bEv (s187bJ n) (∑ c, s184k sc a n c) r
    (decide (RG (some t) (some t))) x, s187b_Ev_tendsto hK _ hM hr _, ?_⟩
  filter_upwards [s184_facts sc a, s187b_J_facts] with n F hJ x ω hω hG hEv
  exact s187b_mapsOnto hs e hc hcov' hhost ht he' F.k1 hω hG hJ.1 hr hEv

/-- **Theorem 187 without a source, over Theorem 184** (`p = 1/2`). -/
theorem S187B (RG : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RG] (t : Fin m)
    (hs : Fin r → Fin m) (e : Fin k → Fin m) (hT : s187TinyHosted RG t)
    (hY : s187Src RG t = ∅) (hH : ∀ h, h ∈ s187Hosts RG t ↔ ∃ l, hs l = h)
    (hcov : ∀ u, u ≠ t → u ∉ s187Hosts RG t → ∃ i, e i = u)
    (he : ∀ i, e i ≠ t ∧ e i ∉ s187Hosts RG t) (hc : ∀ a, RG none a ∧ RG a none)
    (sc : S184Scheme k) (hsc : S184IsScheme (s187bRed RG e) sc) (a : Fin k → ℝ) {φ₀ : ℝ}
    (hφ₀ : 0 < φ₀) (hΦ : ∀ᶠ n in atTop, φ₀ ≤ s184Phi sc (fun c => s184β a c n)) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hτ : S184Overlap (s187bRed RG e) sc.s (s184κ sc a) τ) :
    Modal.Present (1 / 2) RG := by
  obtain ⟨Ev, hEv, hmap⟩ := s187b_ev_map hs e hT hY hH hcov he hc sc a
  exact s187b_S184_gen _ sc hsc a hφ₀ hΦ hτ0 hτ1 hτ RG Ev hEv hmap

/-- **Theorem 187 without a source, from closed data** (window starts `A_t / d`). -/
theorem s187b_present_data (RG : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RG]
    (t : Fin m) (hs : Fin r → Fin m) (e : Fin k → Fin m) (hT : s187TinyHosted RG t)
    (hY : s187Src RG t = ∅) (hH : ∀ h, h ∈ s187Hosts RG t ↔ ∃ l, hs l = h)
    (hcov : ∀ u, u ≠ t → u ∉ s187Hosts RG t → ∃ i, e i = u)
    (he : ∀ i, e i ≠ t ∧ e i ∉ s187Hosts RG t) (hc : ∀ a, RG none a ∧ RG a none)
    (sc : S184Scheme k) (hsc : S184IsScheme (s187bRed RG e) sc) (d : ℕ) (hd : 0 < d)
    (A : Fin k → ℤ) (u : ℕ → ℚ) (hu : s184rTab d u) (φ₀ : ℚ) (hφ₀ : 0 < φ₀)
    (hΦ : ∀ J : Fin d, φ₀ ≤ s184rLow sc d u (s184rE d A J) ∧
      φ₀ ≤ s184rLow sc d u (fun c => s184rE d A J c + 1))
    (κN : Fin k → ℕ) (κD : ℕ) (hκD : 0 < κD)
    (hκ : ∀ c, (1 : ℚ) ≤ (κN c : ℚ) / κD ∧
      (¬ sc.Crit c → s184rU d u (A (sc.par c) + d) ≤ (κN c : ℚ) / κD))
    (τN τD : ℕ) (hτD : 0 < τD) (hτ1 : τN < τD) (wL gL : List (List ℕ)) (DN : ℕ) (hDN : 0 < DN)
    (hw : ∀ ab ∈ s184F (s187bRed RG e), ∀ ab' ∈ s184F (s187bRed RG e),
      ¬ ((ab.1 = sc.s ∧ ab'.1 = sc.s) ∨ (ab.2 = sc.s ∧ ab'.2 = sc.s)) →
        ∑ i, s184wf wL ab ab' i = DN ∧
        s184wf wL ab ab' 0 ≤ s184gf gL 0 (ab.1, ab'.1) ab.2 ∧
        s184wf wL ab ab' 1 ≤ s184gf gL 1 (ab.1, ab'.1) ab'.2 ∧
        s184wf wL ab ab' 2 ≤ s184gf gL 2 (ab.2, ab'.2) ab.1 ∧
        s184wf wL ab ab' 3 ≤ s184gf gL 3 (ab.2, ab'.2) ab'.1)
    (hcell : ∀ C, (∑ i, ∑ l, s184gf gL i C l * κN l) * τD ≤ τN * DN * κD) :
    Modal.Present (1 / 2) RG := by
  obtain ⟨Ev, hEv, hmap⟩ := s187b_ev_map hs e hT hY hH hcov he hc sc (fun c => (A c : ℝ) / d)
  exact s187b_present_of_data _ sc hsc d hd A u hu φ₀ hφ₀ hΦ κN κD hκD hκ τN τD hτD hτ1 wL gL DN
    hDN hw hcell RG Ev hEv hmap

/-! ## Over Theorem 186 -/

open Modal.GenSM in
/-- The events and the partition over a scheme with one choice (Theorem 186). The clusters of
`ℱ \ {t, hosts}` are those of its points; the bulk set `Q` of the scheme (if any) is not one of
them, and its points go to the hosts' or the central cluster like all other points. -/
lemma s187b_ev_map186 {RG : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RG]
    {t : Fin m} (hs : Fin r → Fin m) (e : Fin k → Fin m) (hT : s187TinyHosted RG t)
    (hY : s187Src RG t = ∅) (hH : ∀ h, h ∈ s187Hosts RG t ↔ ∃ l, hs l = h)
    (hcov : ∀ u, u ≠ t → u ∉ s187Hosts RG t → ∃ i, e i = u)
    (he : ∀ i, e i ≠ t ∧ e i ∉ s187Hosts RG t) (hc : ∀ a, RG none a ∧ RG a none)
    (ch : S186gScheme k) (hsc : S186gIs (s187bRed RG e) ch) (hcrit : ch.sc.Crit ch.c)
    (a : Fin k → ℝ) {ξ : ℝ} (hξ : 1 < ξ) (hξ2 : ch.u ≠ none → 2 ≤ ξ) :
    ∃ Ev : (n : ℕ) → (Fin n × Fin n → Bool) → Prop,
      Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ Ev n x)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ x, ∀ ω ∈ s062Cfg n (s186gk ch a ξ n), s186gG (s187bRed RG e) ch ω x →
        Ev n x → Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RG := by
  classical
  obtain ⟨hr, hcov', hhost, ht, he'⟩ := s187b_frame hs e hT hY hH hcov he
  refine ⟨fun n x => s187bEv (s187bJ n) (∑ i, s186gk ch a ξ n i) r
    (decide (RG (some t) (some t))) x,
    s187b_Ev_tendsto (s186g_Kt_pos (m := k) (a := a) hξ) _ ?_ hr _, ?_⟩
  · filter_upwards [s186g_facts (a := a) hcrit hξ hξ2] with n F
    exact s186g_T_le F hξ
  filter_upwards [s186g_ev_basic (ch := ch) (a := a) hcrit hξ hξ2, s187b_J_facts]
    with n ⟨F, _, hTn, _⟩ hJ x ω hω hG hEv
  have hd := (s062_mem_cfg.1 hω).2
  have hcard := (s062_mem_cfg.1 hω).1
  set X : Fin k → Finset (Fin n) := fun t => ω t.castSucc with hXdef
  have hXU : s062U X ⊆ s062U ω := fun v hv => by
    obtain ⟨c, hc⟩ := s062_mem_U.1 hv; exact s062_sub_U ω _ hc
  have hUM : (s062U X).card ≤ ∑ i, s186gk ch a ξ n i :=
    (card_le_card hXU).trans (s062_card_U hω).le
  refine s187b_mapsOnto_abs hs e hc hcov' hhost ht he' (X := X)
    (fun i j hij => hd _ _ (fun h => hij (Fin.castSucc_injective _ h))) (fun c => ?_) hUM
    (by exact_mod_cast hTn.le) (fun a' b' u v hu hv h => s186g_neg hG
      (s184_mem_A.2 ⟨a'.castSucc, b'.castSucc, by simpa using h, hu, hv⟩)) (fun u c h => ?_)
    hJ.1 hr hEv
  · rw [← card_pos]
    change 0 < (ω c.castSucc).card
    rw [hcard]
    by_cases hut : ch.u = some c
    · rw [s186g_k_cs]; simp only [hut, ↓reduceIte]; have := F.kcb; omega
    · rw [s186g_k_t hsc hut]; exact F.F.k1 c
  · have hu : u ∉ s186gNin (s187bRed RG e) ch ω c := by
      rw [s186g_mem_Nin]
      rintro ⟨a'', ha, hua⟩
      rcases s186g_cases a'' with ⟨a', rfl⟩ | rfl
      · exact ha (by simpa using h a' hua)
      · exact ha (s186g_rf_Q _)
    exact s186g_R2 hG c u hu

open Modal.GenSM in
/-- **Theorem 187 without a source, over Theorem 186** (a scheme with one choice, without leaf
groups or large points; `p = 1/2`). -/
theorem S187B_186 (RG : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RG] (t : Fin m)
    (hs : Fin r → Fin m) (e : Fin k → Fin m) (hT : s187TinyHosted RG t)
    (hY : s187Src RG t = ∅) (hH : ∀ h, h ∈ s187Hosts RG t ↔ ∃ l, hs l = h)
    (hcov : ∀ u, u ≠ t → u ∉ s187Hosts RG t → ∃ i, e i = u)
    (he : ∀ i, e i ≠ t ∧ e i ∉ s187Hosts RG t) (hc : ∀ a, RG none a ∧ RG a none)
    (ch : S186gScheme k) (hsc : S186gIs (s187bRed RG e) ch) (hcrit : ch.sc.Crit ch.c)
    (a : Fin k → ℝ) {ξ : ℝ} (hξ : 1 < ξ) (hξ2 : ch.u ≠ none → 2 ≤ ξ) {φ₀ : ℝ} (hφ₀ : 0 < φ₀)
    (hC1 : ∀ᶠ n in atTop, φ₀ ≤ s186gPhiD ch ξ (fun c => s184β a c n))
    (hC2 : ∀ᶠ n in atTop, φ₀ ≤ s186gH ξ + s186gPhiS ch (fun c => s184β a c n))
    (hC3 : ∀ᶠ n in atTop, φ₀ ≤ Real.log 2 + s186gPhiD ch ξ (fun c => s184β a c n) +
      s186gPhiS ch (fun c => s184β a c n))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (hτ : S184Overlap (s186gRF (s187bRed RG e) ch) ch.sc.s.castSucc (s186gκ ch a ξ) τ) :
    Modal.Present (1 / 2) RG := by
  obtain ⟨Ev, hEv, hmap⟩ :=
    s187b_ev_map186 hs e hT hY hH hcov he hc ch hsc hcrit a hξ hξ2
  exact s187b_S186_gen _ ch hsc hcrit a hξ hξ2 hφ₀ hC1 hC2 hC3 hτ0 hτ1 hτ RG Ev hEv hmap

open Modal.GenSM in
/-- **Theorem 187 without a source, over Theorem 186, from closed data.** -/
theorem s187b_present_data186 (RG : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RG]
    (t : Fin m) (hs : Fin r → Fin m) (e : Fin k → Fin m) (hT : s187TinyHosted RG t)
    (hY : s187Src RG t = ∅) (hH : ∀ h, h ∈ s187Hosts RG t ↔ ∃ l, hs l = h)
    (hcov : ∀ u, u ≠ t → u ∉ s187Hosts RG t → ∃ i, e i = u)
    (he : ∀ i, e i ≠ t ∧ e i ∉ s187Hosts RG t) (hc : ∀ a, RG none a ∧ RG a none)
    (ch : S186gScheme k) (hsc : S186gIs (s187bRed RG e) ch) (hc' : ch.sc.Crit ch.c) (d : ℕ)
    (hd : 0 < d)
    (A : Fin k → ℤ) (u : ℕ → ℚ) (hu : s184rTab d u) (ξ : ℚ) (hξ : 1 < ξ)
    (hξ2 : ch.u ≠ none → 2 ≤ ξ) (k₁ k₂ : ℤ) (N : ℕ) (hx1 : |1 - ξ / 2 ^ k₁| ≤ 1 / 2)
    (hx2 : |1 - (ξ - 1) / 2 ^ k₂| ≤ 1 / 2) (φ₀ : ℚ) (hφ₀ : 0 < φ₀)
    (hD : ∀ J : Fin d, φ₀ ≤ s186gLowD ch d u (s184rE d A J) ξ (s186gLnHi ξ k₁ N) ∧
      φ₀ ≤ s186gLowD ch d u (fun t => s184rE d A J t + 1) ξ (s186gLnHi ξ k₁ N))
    (hS : ∀ J : Fin d, φ₀ ≤ ξ * s186gLnLo ξ k₁ N - (ξ - 1) * s186gLnHi (ξ - 1) k₂ N +
        s186gLowS ch d u (s184rE d A J) ∧
      φ₀ ≤ ξ * s186gLnLo ξ k₁ N - (ξ - 1) * s186gLnHi (ξ - 1) k₂ N +
        s186gLowS ch d u (fun t => s184rE d A J t + 1))
    (h3 : ∀ J : Fin d, φ₀ ≤ s184rLo + s186gLowD ch d u (s184rE d A J) ξ (s186gLnHi ξ k₁ N) +
        s186gLowS ch d u (s184rE d A J) ∧
      φ₀ ≤ s184rLo + s186gLowD ch d u (fun t => s184rE d A J t + 1) ξ (s186gLnHi ξ k₁ N) +
        s186gLowS ch d u (fun t => s184rE d A J t + 1))
    (κN : Fin (k + 1) → ℕ) (κD : ℕ) (hκD : 0 < κD) (hκ : ∀ i, s186gκOK ch d u A ξ κN κD i)
    (τN τD : ℕ) (hτD : 0 < τD) (hτ1 : τN < τD) (wL gL : List (List ℕ)) (DN : ℕ) (hDN : 0 < DN)
    (hw : ∀ ab ∈ s184F (s186gRF (s187bRed RG e) ch), ∀ ab' ∈ s184F (s186gRF (s187bRed RG e) ch),
      ¬ ((ab.1 = ch.sc.s.castSucc ∧ ab'.1 = ch.sc.s.castSucc) ∨
        (ab.2 = ch.sc.s.castSucc ∧ ab'.2 = ch.sc.s.castSucc)) →
        ∑ i, s184wf wL ab ab' i = DN ∧
        s184wf wL ab ab' 0 ≤ s184gf gL 0 (ab.1, ab'.1) ab.2 ∧
        s184wf wL ab ab' 1 ≤ s184gf gL 1 (ab.1, ab'.1) ab'.2 ∧
        s184wf wL ab ab' 2 ≤ s184gf gL 2 (ab.2, ab'.2) ab.1 ∧
        s184wf wL ab ab' 3 ≤ s184gf gL 3 (ab.2, ab'.2) ab'.1)
    (hcell : ∀ C, (∑ i, ∑ l, s184gf gL i C l * κN l) * τD ≤ τN * DN * κD) :
    Modal.Present (1 / 2) RG := by
  obtain ⟨Ev, hEv, hmap⟩ :=
    s187b_ev_map186 hs e hT hY hH hcov he hc ch hsc hc' (fun c => (A c : ℝ) / d)
    (ξ := (ξ : ℝ)) (by exact_mod_cast hξ) (fun h => by exact_mod_cast hξ2 h)
  exact s187b_present_of_data186 _ ch hsc hc' d hd A u hu ξ hξ hξ2 k₁ k₂ N hx1 hx2 φ₀ hφ₀ hD hS h3
    κN κD hκD hκ τN τD hτD hτ1 wL gL DN hDN hw hcell RG Ev hEv hmap

/-! ## Over Theorem 185 (leaf groups) -/

/-- The events and the partition over a scheme with leaf groups (Theorem 185, with its
restriction `r_g < 2^{a_Y}`): the scheme lives on the merged frame `RF` (each leaf group one
point `g` with `rg g` leaves), `π`, `idx` say which point of `ℱ \ {t, hosts}` is which part of
which merged cluster; the clusters are the parts `s185ωF`. -/
lemma s187b_ev_map185 {k₀ : ℕ} {RG : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RG]
    {t : Fin m} (hs : Fin r → Fin m) (e : Fin k → Fin m) (hT : s187TinyHosted RG t)
    (hY : s187Src RG t = ∅) (hH : ∀ h, h ∈ s187Hosts RG t ↔ ∃ l, hs l = h)
    (hcov : ∀ u, u ≠ t → u ∉ s187Hosts RG t → ∃ i, e i = u)
    (he : ∀ i, e i ≠ t ∧ e i ∉ s187Hosts RG t) (hc : ∀ a, RG none a ∧ RG a none)
    (RF : Option (Fin k₀) → Option (Fin k₀) → Prop) [DecidableRel RF]
    (π : Fin k → Fin k₀) (idx : Fin k → ℕ) (rg : Fin k₀ → ℕ)
    (hbl : ∀ a b, s187bRed RG e a b ↔ RF (a.map π) (b.map π))
    (hidx : ∀ a, idx a < rg (π a)) (hinj : ∀ a b, π a = π b → idx a = idx b → a = b)
    (hsurj : ∀ g, ∀ j < rg g, ∃ a, π a = g ∧ idx a = j) (hr1 : ∀ g, 1 ≤ rg g)
    (sc : S184Scheme k₀) (a : Fin k₀ → ℝ)
    (hr : ∀ g, 2 ≤ rg g → ¬ sc.Crit g ∧ (rg g : ℝ) < (2 : ℝ) ^ a (sc.par g)) :
    ∃ Ev : (n : ℕ) → (Fin n × Fin n → Bool) → Prop,
      Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ Ev n x)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ x, ∀ ω ∈ s062Cfg n (s184k sc a n), s185Good RF sc rg ω x →
        Ev n x → Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RG := by
  classical
  obtain ⟨hr0, hcov', hhost, ht, he'⟩ := s187b_frame hs e hT hY hH hcov he
  obtain ⟨K, hK, hM⟩ := s187b_size sc a
  refine ⟨fun n x => s187bEv (s187bJ n) (∑ c, s184k sc a n c) r
    (decide (RG (some t) (some t))) x, s187b_Ev_tendsto hK _ hM hr0 _, ?_⟩
  filter_upwards [s185_r_le_k sc a rg hr1 hr, s187b_J_facts] with n hk hJ x ω hω hG hEv
  set X := s185ωF π idx rg ω with hXdef
  have hXsub : ∀ a, X a ⊆ ω (π a) := fun a => s185_part_sub _ _ _
  have hX : ∀ a b, a ≠ b → Disjoint (X a) (X b) := by
    intro a b hab
    by_cases hp : π a = π b
    · have hi : idx a ≠ idx b := fun h => hab (hinj a b hp h)
      simp only [hXdef, s185ωF, hp]
      exact s185_part_disj _ _ hi
    · exact ((s062_mem_cfg.1 hω).2 _ _ hp).mono (hXsub a) (hXsub b)
  have hcovX : ∀ g u, u ∈ ω g → ∃ a, π a = g ∧ u ∈ X a := by
    intro g u hu
    obtain ⟨j, hj, hu'⟩ := s185_part_cover (r := rg g) (by have := hr1 g; omega) hu
    obtain ⟨a, rfl, rfl⟩ := hsurj g j hj
    exact ⟨a, rfl, hu'⟩
  have hUM : (s062U X).card ≤ ∑ c, s184k sc a n c := by
    refine (card_le_card fun v hv => ?_).trans (s062_card_U hω).le
    obtain ⟨c, hc⟩ := s062_mem_U.1 hv; exact s062_sub_U ω _ (hXsub c hc)
  refine s187b_mapsOnto_abs hs e hc hcov' hhost ht he' hX (fun a₁ => ?_) hUM ?_
    (fun a' b' u v hu hv h => ?_) (fun u c h => ?_) hJ.1 hr0 hEv
  · rw [← Finset.card_pos]
    have h1 := s185_part_card (ω (π a₁)) (hidx a₁)
    rw [(s062_mem_cfg.1 hω).1] at h1
    have h2 : 1 ≤ s184k sc a n (π a₁) / rg (π a₁) :=
      (Nat.one_le_div_iff (by have := hr1 (π a₁); omega)).2 (hk (π a₁))
    exact lt_of_lt_of_le h2 h1
  · rw [← s062_card_U hω]; simpa using card_le_univ (s062U ω)
  · rw [hbl] at h
    exact hG.1.1 _ (s184_mem_A.2 ⟨π a', π b', h, hXsub a' hu, hXsub b' hv⟩)
  · set g := π c
    have happ : s184App RF ω u (g, true) := by
      intro c' hc'
      simp only [↓reduceIte]
      obtain ⟨a', rfl, ha'⟩ := hcovX c' u hc'
      have := h a' ha'
      rw [hbl] at this
      exact this
    by_cases h2 : 2 ≤ rg g
    · exact hG.2 u g h2 happ (idx c) (hidx c)
    · have hr' : rg g = 1 := by have := hr1 g; omega
      have hic : idx c = 0 := by have h' : idx c < rg g := hidx c; omega
      obtain ⟨r', hr''⟩ := s184_rq_surj sc (tb := (g, true)) (Or.inl rfl)
      have happ' : s184App RF ω u (s184rq sc r') := by rw [hr'']; exact happ
      obtain ⟨i, hi, hx⟩ := hG.1.2 u r' happ'
      simp only [s062H, hr'', ↓reduceIte, mem_product, mem_singleton] at hi
      have hw : i.2 ∈ X c := by
        simp only [hXdef, s185ωF, hic]
        rw [show rg (π c) = 1 from hr', s185_part_one]
        exact hi.2
      refine ⟨i.2, hw, ?_⟩
      rw [show (u, i.2) = i from Prod.ext hi.1.symm rfl]; exact hx

/-- **Theorem 187 without a source, over Theorem 185** (leaf groups with the restriction
`r_g < 2^{a_Y}`; `p = 1/2`). -/
theorem S187B_185 {k₀ : ℕ} (RG : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RG]
    (t : Fin m) (hs : Fin r → Fin m) (e : Fin k → Fin m) (hT : s187TinyHosted RG t)
    (hY : s187Src RG t = ∅) (hH : ∀ h, h ∈ s187Hosts RG t ↔ ∃ l, hs l = h)
    (hcov : ∀ u, u ≠ t → u ∉ s187Hosts RG t → ∃ i, e i = u)
    (he : ∀ i, e i ≠ t ∧ e i ∉ s187Hosts RG t) (hc : ∀ a, RG none a ∧ RG a none)
    (RF : Option (Fin k₀) → Option (Fin k₀) → Prop) [DecidableRel RF]
    (π : Fin k → Fin k₀) (idx : Fin k → ℕ) (rg : Fin k₀ → ℕ)
    (hbl : ∀ a b, s187bRed RG e a b ↔ RF (a.map π) (b.map π))
    (hidx : ∀ a, idx a < rg (π a)) (hinj : ∀ a b, π a = π b → idx a = idx b → a = b)
    (hsurj : ∀ g, ∀ j < rg g, ∃ a, π a = g ∧ idx a = j) (hr1 : ∀ g, 1 ≤ rg g)
    (sc : S184Scheme k₀) (hsc : S184IsScheme RF sc) (a : Fin k₀ → ℝ)
    (hr : ∀ g, 2 ≤ rg g → ¬ sc.Crit g ∧ (rg g : ℝ) < (2 : ℝ) ^ a (sc.par g))
    {φ₀ : ℝ} (hφ₀ : 0 < φ₀)
    (hΦ : ∀ᶠ n in atTop, φ₀ ≤ s184Phi sc (fun c => s184β a c n)) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ1 : τ < 1) (hτ : S184Overlap RF sc.s (s184κ sc a) τ) :
    Modal.Present (1 / 2) RG := by
  obtain ⟨Ev, hEv, hmap⟩ := s187b_ev_map185 hs e hT hY hH hcov he hc RF π idx rg hbl hidx hinj
    hsurj hr1 sc a hr
  exact s187b_S185_gen RF rg sc hsc a hr hφ₀ hΦ hτ0 hτ1 hτ RG Ev hEv hmap

/-- **Theorem 187 without a source, over Theorem 185, from closed data** (window starts
`A_t / d`; the restriction becomes `rg^d < 2^{A_Y}`). -/
theorem s187b_present_data185 {k₀ : ℕ} (RG : Option (Fin m) → Option (Fin m) → Prop)
    [DecidableRel RG] (t : Fin m) (hs : Fin r → Fin m) (e : Fin k → Fin m)
    (hT : s187TinyHosted RG t) (hY : s187Src RG t = ∅)
    (hH : ∀ h, h ∈ s187Hosts RG t ↔ ∃ l, hs l = h)
    (hcov : ∀ u, u ≠ t → u ∉ s187Hosts RG t → ∃ i, e i = u)
    (he : ∀ i, e i ≠ t ∧ e i ∉ s187Hosts RG t) (hc : ∀ a, RG none a ∧ RG a none)
    (RF : Option (Fin k₀) → Option (Fin k₀) → Prop) [DecidableRel RF]
    (π : Fin k → Fin k₀) (idx : Fin k → ℕ) (rg : Fin k₀ → ℕ)
    (hbl : ∀ a b, s187bRed RG e a b ↔ RF (a.map π) (b.map π))
    (hidx : ∀ a, idx a < rg (π a)) (hinj : ∀ a b, π a = π b → idx a = idx b → a = b)
    (hsurj : ∀ g, ∀ j < rg g, ∃ a, π a = g ∧ idx a = j) (hr1 : ∀ g, 1 ≤ rg g)
    (sc : S184Scheme k₀) (hsc : S184IsScheme RF sc) (d : ℕ) (hd : 0 < d) (A : Fin k₀ → ℤ)
    (hr : ∀ g, 2 ≤ rg g →
      ¬ sc.Crit g ∧ 0 ≤ A (sc.par g) ∧ rg g ^ d < 2 ^ (A (sc.par g)).toNat)
    (u : ℕ → ℚ) (hu : s184rTab d u) (φ₀ : ℚ) (hφ₀ : 0 < φ₀)
    (hΦ : ∀ J : Fin d, φ₀ ≤ s184rLow sc d u (s184rE d A J) ∧
      φ₀ ≤ s184rLow sc d u (fun c => s184rE d A J c + 1))
    (κN : Fin k₀ → ℕ) (κD : ℕ) (hκD : 0 < κD)
    (hκ : ∀ c, (1 : ℚ) ≤ (κN c : ℚ) / κD ∧
      (¬ sc.Crit c → s184rU d u (A (sc.par c) + d) ≤ (κN c : ℚ) / κD))
    (τN τD : ℕ) (hτD : 0 < τD) (hτ1 : τN < τD) (wL gL : List (List ℕ)) (DN : ℕ) (hDN : 0 < DN)
    (hw : ∀ ab ∈ s184F RF, ∀ ab' ∈ s184F RF,
      ¬ ((ab.1 = sc.s ∧ ab'.1 = sc.s) ∨ (ab.2 = sc.s ∧ ab'.2 = sc.s)) →
        ∑ i, s184wf wL ab ab' i = DN ∧
        s184wf wL ab ab' 0 ≤ s184gf gL 0 (ab.1, ab'.1) ab.2 ∧
        s184wf wL ab ab' 1 ≤ s184gf gL 1 (ab.1, ab'.1) ab'.2 ∧
        s184wf wL ab ab' 2 ≤ s184gf gL 2 (ab.2, ab'.2) ab.1 ∧
        s184wf wL ab ab' 3 ≤ s184gf gL 3 (ab.2, ab'.2) ab'.1)
    (hcell : ∀ C, (∑ i, ∑ l, s184gf gL i C l * κN l) * τD ≤ τN * DN * κD) :
    Modal.Present (1 / 2) RG := by
  obtain ⟨Ev, hEv, hmap⟩ := s187b_ev_map185 hs e hT hY hH hcov he hc RF π idx rg hbl hidx hinj
    hsurj hr1 sc (fun c => (A c : ℝ) / d) (fun g hg => by
      obtain ⟨hc', h0, hlt⟩ := hr g hg
      exact ⟨hc', s184r_lt_rpow hd (rg g) h0 hlt⟩)
  exact s187b_present_of_data185 RF rg sc hsc d hd A hr u hu φ₀ hφ₀ hΦ κN κD hκD hκ τN τD hτD
    hτ1 wL gL DN hDN hw hcell RG Ev hEv hmap

end Modal.Random
