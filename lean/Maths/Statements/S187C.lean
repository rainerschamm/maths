import Maths.Random.S187CGen
import Maths.Statements.S187B

/-!
# S187C = Theorem 187 (a tiny hosted point in a determined scheme), the case with a source

Source: `thesis/statements/187-tiny-hosted-points.md`, monograph chapter 6 (`\stno{187}`, the
book's Theorem 6.60), checker `thesis/scripts/thm187_check.py`. The case without a source is
`S187B` (`Maths/Statements/S187B.lean`).

**Theorem 187** (book). Let `p = 1/2`. Suppose `ℱ` has a tiny-hosted point `t` such that
`ℱ' = ℱ \ t` satisfies the hypotheses of Theorem 185 or 186 with a scheme compatible with `t`.
Then `ℱ` is present.

## The Lean statement (`S187C`): the case with a source, over Theorem 184

`RG` on `Option (Fin m)`, central `none`; `t` tiny-hosted (`s187TinyHosted`) **with the source
`e Y`** (`s187Src RG t = {e Y}`); its hosts `hs l` (`l : Fin r`); its other points `e i`
(`i : Fin k`, `e` injective, onto the rest). Let `ℱ \ {t, hosts}` be `s187bRed RG e`. Then `RG`
is present at `p = 1/2` if `ℱ \ {t, hosts}` satisfies Theorem 184 (`S184`'s hypotheses: a plain
determined scheme `sc` with `G = ∅`, `Φ(β(n)) ≥ φ₀ > 0` eventually, overlap constant `τ < 1`)
with a scheme compatible with `t`: `Y` has no Z-child (`¬ sc.HasZ Y`), and `Y` is critical or
the window start of its source is at most `-1` (`sc.Crit Y ∨ a (sc.par Y) ≤ -1`). The loop of
`t` is arbitrary. `s187c_present_data`: the same with closed decidable data (window starts
`A/d`, as `s187b_present_data`). Applications: `Maths/Random/S187CClasses.lean`.

Relation to the book: as in `S187B`, Lean's Theorem 184 has no large points, so here all large
points of `ℱ'` are hosts of `t`. The book's "a single leaf, not in a group, whose source has
`β ≤ 1` at every position (window start `a ≤ -1`)" is the second alternative (Theorem 184 has
no groups). **Not covered:** the source case over Theorems 185 (leaf groups) and 186 (one chosen
cluster; class 16976437215, the book's worked example).

## Approach (as the book, with simplifications)

With a source `P_t` must be `Z(P_Y)` minus the clusters of `N_Y`, so it cannot be chosen after
the configuration (the trick of `S187B`): it is a cluster of the configuration, of
`j = 2 ⌊log₂ ⌊log₂ n⌋⌋ + 2` points (`s187bJ`; the book's `⌈2 log₂ L⌉`). The configurations,
`G⁺_ω` and Lemma A(a) are in `Maths/Random/S187CDefs.lean` (`P_t` determined like a Z-child of
`Y`), the probability of one configuration in `S187CProb` ((R2) for `t` only for the points of
the clusters, union bound `T 2^{-j}`), Lemma C in `S187CLam` (`+ 2j |U ∩ U'|`), the first
moment in `S187CFirst` (the factor `C(n-t, j) 2^{-j k_Y - j²} ≥ 2^{-2j²} = e^{-o(L)}`), the
second moment in `S187CGen` (the generic one of Theorem 184, `θ = 2^{(1+τ)L/2}`), the partition
and the uniform events in `S187CPart`, `S187CAsym`.

Differences from the book: (1) no reserved set and no conditioning (they are needed in the book
only when `t` has no source); (2) the first moment factor is bounded by `2^{-2j²}` directly
(the book's Poisson probability `e^{-β_Y L}(β_Y L)^j/j!` is not needed: the scheme's own
configuration already pays `e^{-β_Y L}` through `e₀`, and `P_t` is counted by `C(n - t, j)`);
(3) Lemma C: the book's "a factor at most `j`" becomes `|A ∩ A'| ≤ |A_old ∩ A'_old| + 2j|U ∩ U'|`;
Lemma D (the close pairs) and the middle range are the generic ones and need no change;
(4) the uniform property: the hosts' clusters are the points outside `P_t` with no arrow into
`P_t` split by index mod `r` (not consecutive parts of `Z(P) \ D`), so no union over the sets
`D` is needed: the events are asked for every `j`-set `P` (union over `n^j` sets).
The hypothesis "`n 2^{-k_Y} ≥ 1/2`" (`s187c_Yk`) is where the compatibility condition on `Y`
enters (the book's "why the source must not be a large leaf").

Verified 22 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Finset Filter Topology

variable {m k r : ℕ}

/-- `ℱ` without the hosts: the points `e i` and `t = Fin.last k`. -/
def s187cE (t : Fin m) (e : Fin k → Fin m) : Fin (k + 1) → Fin m := Fin.lastCases t e

@[simp] lemma s187cE_last (t : Fin m) (e : Fin k → Fin m) : s187cE t e (Fin.last k) = t := by
  simp [s187cE]

@[simp] lemma s187cE_cs (t : Fin m) (e : Fin k → Fin m) (c : Fin k) :
    s187cE t e c.castSucc = e c := by
  simp [s187cE]

/-- The frame conditions used, from the book's definition (with a source). -/
lemma s187c_frame {RG : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RG] {t : Fin m}
    (hs : Fin r → Fin m) (e : Fin k → Fin m) (Y : Fin k) (hT : s187TinyHosted RG t)
    (hY : s187Src RG t = {e Y}) (hH : ∀ h, h ∈ s187Hosts RG t ↔ ∃ l, hs l = h)
    (hcov : ∀ u, u ≠ t → u ∉ s187Hosts RG t → ∃ i, e i = u)
    (he : ∀ i, e i ≠ t ∧ e i ∉ s187Hosts RG t) :
    0 < r ∧ (∀ u, u = t ∨ (∃ l, hs l = u) ∨ ∃ i, e i = u) ∧
    (∀ l, ¬ RG (some (hs l)) (some t) ∧ (∀ u, u ≠ t → RG (some (hs l)) (some u)) ∧
      ∀ u, RG (some u) (some (hs l))) ∧
    (∀ u, u ≠ t → u ≠ e Y → RG (some t) (some u)) ∧ ¬ RG (some t) (some (e Y)) ∧
    (∀ i, e i ≠ t ∧ RG (some (e i)) (some t)) := by
  have hhost : ∀ h, s017IsHost RG none (some h) (some t) ↔ h ∈ s187Hosts RG t := fun h => by
    simp [s187Hosts]
  have hYmem : e Y ∈ s187Src RG t := by rw [hY]; exact mem_singleton_self _
  refine ⟨?_, fun u => ?_, fun l => ?_, fun u hu hu' => ?_, ?_, fun i => ⟨(he i).1, ?_⟩⟩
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
    rw [hY, mem_singleton] at this
    exact hu' this
  · simp only [s187Src, mem_filter, mem_univ, true_and] at hYmem
    exact hYmem.2
  · by_contra h
    exact (he i).2 ((hhost (e i)).1 (hT.2.1 (e i) (he i).1 h))

/-- `ℱ` without the hosts compared with `ℱ` without `t` and its hosts. -/
lemma s187c_ext {RG : Option (Fin m) → Option (Fin m) → Prop} {t : Fin m}
    (e : Fin k → Fin m) (Y : Fin k) (hinj : Function.Injective e)
    (ht : ∀ u, u ≠ t → u ≠ e Y → RG (some t) (some u)) (htY : ¬ RG (some t) (some (e Y)))
    (he : ∀ i, e i ≠ t ∧ RG (some (e i)) (some t)) :
    S187cExt (s187bRed RG e) (s187bRed RG (s187cE t e)) Y where
  cc a b := by simp [s187bRed]
  cl a := by simpa [s187bRed] using (he a).2
  lc b := by
    simp only [s187bRed, Option.map_some, s187cE_last, s187cE_cs]
    constructor
    · rintro h rfl; exact htY h
    · intro hb
      exact ht _ (he b).1 fun h => hb (hinj h)

/-- **The partition** from a good configuration with the tiny cluster and the two events. -/
theorem s187c_mapsOnto {RG : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RG]
    {t : Fin m} (hs : Fin r → Fin m) (e : Fin k → Fin m)
    (hc : ∀ a, RG none a ∧ RG a none)
    (hcov : ∀ u, u = t ∨ (∃ l, hs l = u) ∨ ∃ i, e i = u)
    (hhost : ∀ l, ¬ RG (some (hs l)) (some t) ∧ (∀ u, u ≠ t → RG (some (hs l)) (some u)) ∧
      ∀ u, RG (some u) (some (hs l)))
    (he : ∀ i, e i ≠ t ∧ RG (some (e i)) (some t))
    (sc : S184Scheme k) {kk : Fin k → ℕ} (hk1 : ∀ c, 1 ≤ kk c) {j : ℕ} (hj : 1 ≤ j)
    {n : ℕ} {ω : Fin (k + 1) → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s187cS j kk))
    {x : Fin n × Fin n → Bool} (hG : s187cGood (s187bRed RG (s187cE t e)) sc ω x)
    (hr : 0 < r) (hEv : s187cEv j (∑ c, kk c) r x) :
    Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RG := by
  classical
  obtain ⟨hc1, hd⟩ := s062_mem_cfg.1 hω
  have hres := s187c_res_mem hω
  simp only [s187cS_cs] at hres
  have hUc : (s062U (s187cRes ω)).card = ∑ c, kk c := s062_card_U hres
  have hBc : (ω (Fin.last k)).card = j := by rw [hc1]; simp
  have hBP : ω (Fin.last k) ∈ powersetCard j (univ : Finset (Fin n)) :=
    mem_powersetCard.2 ⟨subset_univ _, hBc⟩
  have hA : ∀ a b u v, u ∈ ω a → v ∈ ω b →
      ¬ s187bRed RG (s187cE t e) (some a) (some b) → x (u, v) = false :=
    fun a b u v hu hv hab => hG.1 _ (s184_mem_A.2 ⟨a, b, hab, hu, hv⟩)
  refine s187c_mapsOnto_abs hs e hc hcov hhost he (X := s187cRes ω) (s062_mem_cfg.1 hres).2
    (fun c => Finset.card_pos.1 (by rw [(s062_mem_cfg.1 hres).1 c]; exact hk1 c))
    (B := ω (Fin.last k)) (Finset.card_pos.1 (by omega))
    (Finset.disjoint_left.2 fun v hv hvU => by
      obtain ⟨c, hc⟩ := s062_mem_U.1 hvU
      exact Finset.disjoint_left.1 (hd _ _ (Fin.castSucc_ne_last c).symm) hv hc)
    hUc.le ?_ ?_ ?_ ?_ ?_ ?_ (fun v l hl => hEv.1 _ hBP v l hl) (fun v => hEv.2 _ hBP v) hr
  · intro a b u v hu hv hab
    exact hA a.castSucc b.castSucc u v hu hv (by simpa [s187bRed] using hab)
  · intro b u v hu hv hab
    exact hA (Fin.last k) b.castSucc u v hu hv (by simpa [s187bRed] using hab)
  · intro hl u hu v hv
    exact hA (Fin.last k) (Fin.last k) u v hu hv (by simpa [s187bRed] using hl)
  · intro u c hX hB
    obtain ⟨r', hr'⟩ := s187c_rq_surj sc (tb := (c, true)) (Or.inl rfl)
    have happ : s184App (s187bRed RG (s187cE t e)) ω u (s187cRq sc r') := by
      intro d hd
      rw [hr']
      simp only [↓reduceIte]
      induction d using Fin.lastCases with
      | last => simpa [s187bRed] using hB hd
      | cast d => simpa [s187bRed] using hX d hd
    obtain ⟨i, hi, hx⟩ := hG.2.1 u r' happ
    simp only [s062H, hr', ↓reduceIte, mem_product, mem_singleton] at hi
    refine ⟨i.2, hi.2, ?_⟩
    rw [show (u, i.2) = i from Prod.ext hi.1.symm rfl]; exact hx
  · intro u hu
    obtain ⟨a, ha⟩ := s062_mem_U.1 hu
    exact hG.2.2 a.castSucc (by simpa [s187bRed] using (he a).2) u ha
  · intro hl u hu
    exact hG.2.2 (Fin.last k) (by simpa [s187bRed] using hl) u hu

/-- The events and the partition, for any window starts. -/
lemma s187c_ev_map {RG : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RG] {t : Fin m}
    (hs : Fin r → Fin m) (e : Fin k → Fin m) (hc : ∀ a, RG none a ∧ RG a none)
    (hcov : ∀ u, u = t ∨ (∃ l, hs l = u) ∨ ∃ i, e i = u)
    (hhost : ∀ l, ¬ RG (some (hs l)) (some t) ∧ (∀ u, u ≠ t → RG (some (hs l)) (some u)) ∧
      ∀ u, RG (some u) (some (hs l)))
    (he : ∀ i, e i ≠ t ∧ RG (some (e i)) (some t)) (hr : 0 < r)
    (sc : S184Scheme k) (a : Fin k → ℝ) :
    ∃ Ev : (n : ℕ) → (Fin n × Fin n → Bool) → Prop,
      Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ Ev n x)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ x, ∀ ω ∈ s062Cfg n (s187cS (s187bJ n) (s184k sc a n)),
        s187cGood (s187bRed RG (s187cE t e)) sc ω x → Ev n x →
          Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RG := by
  obtain ⟨K, hK, hM⟩ := s187b_size sc a
  refine ⟨fun n x => s187cEv (s187bJ n) (∑ c, s184k sc a n c) r x,
    s187c_Ev_tendsto hK _ hM hr, ?_⟩
  filter_upwards [s184_facts sc a, s187b_J_facts] with n F hJ x ω hω hG hEv
  exact s187c_mapsOnto hs e hc hcov hhost he sc F.k1 hJ.1 hω hG hr hEv

/-- **Theorem 187 with a source, over Theorem 184** (`p = 1/2`). -/
theorem S187C (RG : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RG] (t : Fin m)
    (hs : Fin r → Fin m) (e : Fin k → Fin m) (Y : Fin k) (hT : s187TinyHosted RG t)
    (hY : s187Src RG t = {e Y}) (hH : ∀ h, h ∈ s187Hosts RG t ↔ ∃ l, hs l = h)
    (hcov : ∀ u, u ≠ t → u ∉ s187Hosts RG t → ∃ i, e i = u)
    (he : ∀ i, e i ≠ t ∧ e i ∉ s187Hosts RG t) (hinj : Function.Injective e)
    (hc : ∀ a, RG none a ∧ RG a none)
    (sc : S184Scheme k) (hsc : S184IsScheme (s187bRed RG e) sc) (hYZ : ¬ sc.HasZ Y)
    (a : Fin k → ℝ) (hYc : sc.Crit Y ∨ a (sc.par Y) ≤ -1) {φ₀ : ℝ}
    (hφ₀ : 0 < φ₀) (hΦ : ∀ᶠ n in atTop, φ₀ ≤ s184Phi sc (fun c => s184β a c n)) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hτ : S184Overlap (s187bRed RG e) sc.s (s184κ sc a) τ) :
    Modal.Present (1 / 2) RG := by
  classical
  obtain ⟨hr, hcov', hhost, ht, htY, he'⟩ := s187c_frame hs e Y hT hY hH hcov he
  obtain ⟨Ev, hEv, hmap⟩ := s187c_ev_map hs e hc hcov' hhost he' hr sc a
  exact s187c_S184_gen (s187bRed RG e) (s187bRed RG (s187cE t e)) Y
    (s187c_ext e Y hinj ht htY he') sc hsc hYZ a (s187c_Yk sc a hYc) hφ₀ hΦ hτ0 hτ1 hτ RG Ev
    hEv hmap

/-- **Theorem 187 with a source, from closed data** (window starts `A_t / d`). -/
theorem s187c_present_data (RG : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RG]
    (t : Fin m) (hs : Fin r → Fin m) (e : Fin k → Fin m) (Y : Fin k) (hT : s187TinyHosted RG t)
    (hY : s187Src RG t = {e Y}) (hH : ∀ h, h ∈ s187Hosts RG t ↔ ∃ l, hs l = h)
    (hcov : ∀ u, u ≠ t → u ∉ s187Hosts RG t → ∃ i, e i = u)
    (he : ∀ i, e i ≠ t ∧ e i ∉ s187Hosts RG t) (hinj : Function.Injective e)
    (hc : ∀ a, RG none a ∧ RG a none)
    (sc : S184Scheme k) (hsc : S184IsScheme (s187bRed RG e) sc) (hYZ : ¬ sc.HasZ Y)
    (d : ℕ) (hd : 0 < d) (A : Fin k → ℤ) (hYc : sc.Crit Y ∨ A (sc.par Y) ≤ -d)
    (u : ℕ → ℚ) (hu : s184rTab d u) (φ₀ : ℚ) (hφ₀ : 0 < φ₀)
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
  have hcert := s184_overlap_certN (s187bRed RG e) sc.s κN κD hκD τN τD hτD (s184wf wL)
    (s184gf gL) DN hDN hw hcell
  have hτD' : (0 : ℝ) < τD := by exact_mod_cast hτD
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine S187C RG t hs e Y hT hY hH hcov he hinj hc sc hsc hYZ (fun c => (A c : ℝ) / d) ?_
    (φ₀ := (φ₀ : ℝ)) (by exact_mod_cast hφ₀) (s184r_Phi_rat sc d hd A u hu φ₀ hΦ)
    (τ := (τN : ℝ) / τD) (by positivity) ?_
    (s184_overlap_mono hcert fun c => s184r_κ_le sc hd hu A κN κD hκ c)
  · rcases hYc with h | h
    · exact Or.inl h
    · right
      rw [div_le_iff₀ hd']
      have : ((A (sc.par Y) : ℤ) : ℝ) ≤ -(d : ℝ) := by exact_mod_cast h
      linarith
  · rw [div_lt_one hτD']; exact_mod_cast hτ1

end Modal.Random
