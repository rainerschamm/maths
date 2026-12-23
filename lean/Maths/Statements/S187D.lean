import Maths.Random.S187DPart
import Maths.Random.S187CAll
import Maths.Random.S186App

/-!
# S187D = Theorem 187 (a tiny hosted point), the case with a source over Theorem 186

Source: `thesis/statements/187-tiny-hosted-points.md`, monograph chapter 6 (`\stno{187}`, the
book's Theorem 6.60), checker `thesis/scripts/thm187_check.py`. The cases over Theorem 184 are
`S187B` (no source) and `S187C` (with a source).

**Theorem 187** (book). Let `p = 1/2`. Suppose `ℱ` has a tiny-hosted point `t` such that
`ℱ' = ℱ \ t` satisfies the hypotheses of Theorem 185 or 186 with a scheme compatible with `t`.
Then `ℱ` is present.

## The Lean statement (`S187D`): the case with a source, over Theorem 186

`RG` on `Option (Fin M)`, central `none`; `t` tiny-hosted (`s187TinyHosted`) with the source
`e Y` (`s187Src RG t = {e Y}`); its hosts `hs l`; its other points `e i` (`e` injective, onto
the rest). Then `RG` is present at `p = 1/2` if `ℱ \ {t, hosts} = s187bRed RG e` satisfies
Theorem 186 (Lean's `S186g`: a scheme with one choice `ch`, no leaf groups, `ξ > 1`
(`ξ ≥ 2` when the remainder is a leaf), (C1)–(C3) with a margin `φ₀ > 0` for large `n`, an
overlap constant `τ < 1`) with a scheme compatible with `t`: `Y` is not in the part decided by
the choice (`¬ ch.InSub Y`: not the chosen point, not one of its children, not the remainder
leaf), `Y` has no Z-child, and `Y` is critical or the window start of its source is at most
`-1`. The loop of `t` is arbitrary. `s187d_present_data`: the same from closed decidable data
(as `s186g_present_of_data`). **`s187d_present16976437215`**: the class 16976437215 (the
book's worked example) is present; **`S187D_all`**: all 32 seven-point classes of Theorem 187
(`s187Classes`) are present (with `S187C_all` for the other 31).

## Class 16976437215

Points `y₁..y₆` = `0..5`; the absent arrows `(0,5), (2,1), (3,3), (4,2), (4,3), (5,4), (5,5)`.
`t = 5` (no loop), host `0`, source `4`; with `e = [1, 2, 4, 3]` the rest `ℱ \ {t, 0}` is the
frame 30191 (checked by `decide` through the data of `S186App`: the book's scheme `y1: D y2,
y2: D y3, y3: Z y4, y4: seed`, choice `(D, y3)`, chosen `y2`, no remainder leaf; windows
`A/8`, `A = [0, -13, -7, 4]`, `ξ = 3/2`, `φ₀ = 31/400`, `τ = 9/11`; margins of (C1)–(C3) at the
checker's windows 0.2087, 0.18, 0.1551). The source `y5` is the rest point `2` = `ch.Y`, the
source of the chosen point: critical, without a Z-child, not in the chosen part; so
`n 2^{-k_Y} ≥ 1/2` (the compatibility condition).

## Approach

The source mechanism of `S187C` added to the second moment of Theorem 186 (`S186g`). `P_t`
(`j = 2⌊log₂⌊log₂ n⌋⌋ + 2` points) is an extra cluster of the configuration
(`Maths/Random/S187DDefs.lean`): its points miss `X_Y` (and `P_t` when `t` has no loop), every
point of the old clusters sees a point of `P_t`, and the requirement of `Y` is waived at `P_t`.
Lemma A (`S187DDet`): the seed determines the non-chosen clusters, `X` and `P_t` (as a Z-child
of `Y`, needing `Y` without a Z-child). One configuration (`S187DPair`): the old exponents with
`α⁺ = α + j k_Y + [no loop] j²` and the union bound `T⁺ 2^{-j}`. Far pairs (`S187DFar`): Lemma
C with `+ 2j |U ∩ U'|`, absorbed by `ε₁ = (1 - τ)/16` in place of `(1 - τ)/8`. Close pairs
(`S187DClose`): an extra forbidden arrow inside a second seed starts in `P_t`, charged `k_s`
like a point of a Z-child. Same seed (`S187DSame`): near choices as before (the seed and the
chosen cluster determine `P_t` too); far choices reduce to the old ones on the old clusters,
times `2^{-|E|} e₀^{-2j}`. The ratio (`S187DMoment`, `S187DFix`, `S187DMain`): the close, near
and same-seed terms are those of Theorem 186 with `N` replaced by `N⁺ 2^{-|E|} ≥ 2^{-2j²} N`
(`s187d_N_ge`: `C(n - T, j) 2^{-j k_Y - j²} ≥ 2^{-2j²}`, `s187c_X_ge`), so each is at most
`2^{2j²} e^{-φ₀ L/4} ≤ e^{-φ₀ L/8}`; the far term is Theorem 186's with `T⁺ = T + j ≤ K L` and
`ι⁺ = 1 - T⁺(2m ε + 2^{-j}) → 1`. The partition (`S187DPart`): `s187c_mapsOnto_abs` with the
events of `S187C`.

Differences from the book (beyond those of `S187C` and `S186g`): the book does not write out
the source case over Theorem 186; here it is the generic second moment of Theorem 186 with one
extra cluster, at the cost of the factor `2^{2j²} = e^{o(L)}` in three terms (margin `φ₀/8`
in place of `φ₀/4`) and a smaller `i₁`. Over Theorem 185 (leaf groups) the source case is not
done; no class needs it.

Verified 22 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.GenSM

open Finset Filter Topology Modal.Random Modal.S045

variable {M m r : ℕ}

/-- **Theorem 187 with a source, over Theorem 186** (`p = 1/2`). -/
theorem S187D (RG : Option (Fin M) → Option (Fin M) → Prop) [DecidableRel RG] (t : Fin M)
    (hs : Fin r → Fin M) (e : Fin m → Fin M) (Y : Fin m) (hT : s187TinyHosted RG t)
    (hY : s187Src RG t = {e Y}) (hH : ∀ h, h ∈ s187Hosts RG t ↔ ∃ l, hs l = h)
    (hcov : ∀ u, u ≠ t → u ∉ s187Hosts RG t → ∃ i, e i = u)
    (he : ∀ i, e i ≠ t ∧ e i ∉ s187Hosts RG t) (hinj : Function.Injective e)
    (hcen : ∀ a, RG none a ∧ RG a none)
    (ch : S186gScheme m) (hsc : S186gIs (s187bRed RG e) ch) (hc : ch.sc.Crit ch.c)
    (hYn : ¬ ch.InSub Y) (hYZ : ¬ ch.sc.HasZ Y) (a : Fin m → ℝ)
    (hYcr : ch.sc.Crit Y ∨ a (ch.sc.par Y) ≤ -1) {ξ : ℝ} (hξ : 1 < ξ)
    (hξ2 : ch.u ≠ none → 2 ≤ ξ) {φ₀ : ℝ} (hφ₀ : 0 < φ₀)
    (hC1 : ∀ᶠ n in atTop, φ₀ ≤ s186gPhiD ch ξ (fun t => s184β a t n))
    (hC2 : ∀ᶠ n in atTop, φ₀ ≤ s186gH ξ + s186gPhiS ch (fun t => s184β a t n))
    (hC3 : ∀ᶠ n in atTop, φ₀ ≤ Real.log 2 + s186gPhiD ch ξ (fun t => s184β a t n) +
      s186gPhiS ch (fun t => s184β a t n))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (hτ : S184Overlap (s186gRF (s187bRed RG e) ch) ch.sc.s.castSucc (s186gκ ch a ξ) τ) :
    Modal.Present (1 / 2) RG := by
  classical
  obtain ⟨hr, hcov', hhost, ht, htY, he'⟩ := s187c_frame hs e Y hT hY hH hcov he
  set lp : Bool := decide (RG (some t) (some t)) with hlpdef
  have hlp : lp = true ↔ RG (some t) (some t) := by simp [hlpdef]
  obtain ⟨Ev, hEv, hmap⟩ := s187d_ev_map hs e Y lp hcen hcov' hhost ht htY he' hinj hlp hr ch
    hsc hc a hξ hξ2
  have hut : ch.u ≠ some Y := fun h => hYn (Or.inr (Or.inr h))
  have hYk : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) ≤ (n : ℝ) * (1 / 2 : ℝ) ^ s186gk ch a ξ n Y.castSucc := by
    filter_upwards [s187c_Yk ch.sc a hYcr] with n h
    rwa [s186g_k_t hsc hut]
  exact s187d_S186_gen (s187bRed RG e) ch hsc hc a hξ hξ2 Y lp hYn hYZ hYk hφ₀ hC1 hC2 hC3
    hτ0 hτ1 hτ RG Ev hEv hmap

/-- **Theorem 187 with a source over Theorem 186, from closed data** (window starts `A_t/d`,
as `s186g_present_of_data`). -/
theorem s187d_present_data (RG : Option (Fin M) → Option (Fin M) → Prop) [DecidableRel RG]
    (t : Fin M) (hs : Fin r → Fin M) (e : Fin m → Fin M) (Y : Fin m) (hT : s187TinyHosted RG t)
    (hY : s187Src RG t = {e Y}) (hHo : ∀ h, h ∈ s187Hosts RG t ↔ ∃ l, hs l = h)
    (hcov : ∀ u, u ≠ t → u ∉ s187Hosts RG t → ∃ i, e i = u)
    (he : ∀ i, e i ≠ t ∧ e i ∉ s187Hosts RG t) (hinj : Function.Injective e)
    (hcen : ∀ a, RG none a ∧ RG a none)
    (ch : S186gScheme m) (hsc : S186gIs (s187bRed RG e) ch) (hc : ch.sc.Crit ch.c)
    (hYn : ¬ ch.InSub Y) (hYZ : ¬ ch.sc.HasZ Y) (d : ℕ) (hd : 0 < d)
    (A : Fin m → ℤ) (hYcr : ch.sc.Crit Y ∨ A (ch.sc.par Y) ≤ -d) (u : ℕ → ℚ)
    (hu : s184rTab d u) (ξ : ℚ) (hξ : 1 < ξ)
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
    (κN : Fin (m + 1) → ℕ) (κD : ℕ) (hκD : 0 < κD) (hκ : ∀ i, s186gκOK ch d u A ξ κN κD i)
    (τN τD : ℕ) (hτD : 0 < τD) (hτ1 : τN < τD) (wL gL : List (List ℕ)) (DN : ℕ) (hDN : 0 < DN)
    (hw : ∀ ab ∈ s184F (s186gRF (s187bRed RG e) ch),
      ∀ ab' ∈ s184F (s186gRF (s187bRed RG e) ch),
      ¬ ((ab.1 = ch.sc.s.castSucc ∧ ab'.1 = ch.sc.s.castSucc) ∨
        (ab.2 = ch.sc.s.castSucc ∧ ab'.2 = ch.sc.s.castSucc)) →
        ∑ i, s184wf wL ab ab' i = DN ∧
        s184wf wL ab ab' 0 ≤ s184gf gL 0 (ab.1, ab'.1) ab.2 ∧
        s184wf wL ab ab' 1 ≤ s184gf gL 1 (ab.1, ab'.1) ab'.2 ∧
        s184wf wL ab ab' 2 ≤ s184gf gL 2 (ab.2, ab'.2) ab.1 ∧
        s184wf wL ab ab' 3 ≤ s184gf gL 3 (ab.2, ab'.2) ab'.1)
    (hcell : ∀ C, (∑ i, ∑ l, s184gf gL i C l * κN l) * τD ≤ τN * DN * κD) :
    Modal.Present (1 / 2) RG := by
  have hξr : (1 : ℝ) < ξ := by exact_mod_cast hξ
  have hξ0 : (0 : ℚ) ≤ ξ := by linarith
  have hln1 := s186g_ln_bounds ξ k₁ N (by linarith) hx1
  have hln2 := s186g_ln_bounds (ξ - 1) k₂ N (by linarith) hx2
  push_cast at hln2
  have hYc : ch.sc.Crit ch.Y := Or.inr ⟨ch.c, hsc.c_ne, rfl⟩
  -- the three exponents
  have hH := s186g_H_ge hξr hln1.1 hln2.2
  have hC1 := s186g_ev_chord ch.sc d hd A (s186gPhiD ch ξ)
    (fun β β' h => s186g_PhiD_congr hYc h)
    (fun c μ hc hμ0 hμ1 => s186g_chordD ch (by positivity) c (by positivity) hc hμ0 hμ1)
    (φ₀ := (φ₀ : ℝ)) fun J => ⟨le_trans (by exact_mod_cast (hD J).1)
      (s186g_lowD_le ch hd hu _ hξ0 hln1.2), le_trans (by exact_mod_cast (hD J).2)
      (s186g_lowD_le ch hd hu _ hξ0 hln1.2)⟩
  have hC2 := s186g_ev_chord ch.sc d hd A (fun β => s186gH ξ + s186gPhiS ch β)
    (fun β β' h => by beta_reduce; rw [s186g_PhiS_congr hc h])
    (fun c μ hc hμ0 hμ1 => by
      have := s186g_chordS ch c (by positivity) hc hμ0 hμ1; nlinarith)
    (φ₀ := (φ₀ : ℝ)) fun J => ⟨by
      have := s186g_lowS_le ch hd hu (s184rE d A J)
      have h' : (φ₀ : ℝ) ≤ ((ξ * s186gLnLo ξ k₁ N - (ξ - 1) * s186gLnHi (ξ - 1) k₂ N : ℚ) : ℝ) +
          s186gLowS ch d u (s184rE d A J) := by exact_mod_cast (hS J).1
      push_cast at h' this
      linarith, by
      have := s186g_lowS_le ch hd hu (fun t => s184rE d A J t + 1)
      have h' : (φ₀ : ℝ) ≤ ((ξ * s186gLnLo ξ k₁ N - (ξ - 1) * s186gLnHi (ξ - 1) k₂ N : ℚ) : ℝ) +
          s186gLowS ch d u (fun t => s184rE d A J t + 1) := by exact_mod_cast (hS J).2
      rw [Rat.cast_sub, Rat.cast_mul, Rat.cast_mul, Rat.cast_sub, Rat.cast_one] at h'
      linarith⟩
  have hl2 : ((s184rLo : ℚ) : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; unfold s184rLo; push_cast; linarith
  have hC3 := s186g_ev_chord ch.sc d hd A
    (fun β => Real.log 2 + s186gPhiD ch ξ β + s186gPhiS ch β)
    (fun β β' h => by beta_reduce; rw [s186g_PhiD_congr hYc h, s186g_PhiS_congr hc h])
    (fun c μ hc hμ0 hμ1 => by
      have h1 := s186g_chordD ch (ξ := ξ) (by positivity) c (by positivity) hc hμ0 hμ1
      have h2 := s186g_chordS ch c (by positivity) hc hμ0 hμ1
      nlinarith)
    (φ₀ := (φ₀ : ℝ)) fun J => ⟨by
      have a1 := s186g_lowD_le ch hd hu (s184rE d A J) hξ0 hln1.2
      have a2 := s186g_lowS_le ch hd hu (s184rE d A J)
      have h' : (φ₀ : ℝ) ≤ (s184rLo : ℝ) +
          s186gLowD ch d u (s184rE d A J) ξ (s186gLnHi ξ k₁ N) +
          s186gLowS ch d u (s184rE d A J) := by exact_mod_cast (h3 J).1
      push_cast at h' a1 a2
      linarith, by
      have a1 := s186g_lowD_le ch hd hu (fun t => s184rE d A J t + 1) hξ0 hln1.2
      have a2 := s186g_lowS_le ch hd hu (fun t => s184rE d A J t + 1)
      have h' : (φ₀ : ℝ) ≤ (s184rLo : ℝ) +
          s186gLowD ch d u (fun t => s184rE d A J t + 1) ξ (s186gLnHi ξ k₁ N) +
          s186gLowS ch d u (fun t => s184rE d A J t + 1) := by exact_mod_cast (h3 J).2
      linarith⟩
  -- the overlap constant
  have hcert := s184_overlap_certN (s186gRF (s187bRed RG e) ch) ch.sc.s.castSucc κN κD hκD τN τD hτD
    (s184wf wL) (s184gf gL) DN hDN hw hcell
  have hτD' : (0 : ℝ) < τD := by exact_mod_cast hτD
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine S187D RG t hs e Y hT hY hHo hcov he hinj hcen ch hsc hc hYn hYZ
    (fun t => (A t : ℝ) / d) ?_ (ξ := (ξ : ℝ)) hξr (fun h => by exact_mod_cast hξ2 h)
    (φ₀ := (φ₀ : ℝ)) (by exact_mod_cast hφ₀) hC1 hC2 hC3 (τ := (τN : ℝ) / τD) (by positivity) ?_
    (s184_overlap_mono hcert fun i => s186g_κ_le ch hd hu A ξ κN κD hκ i)
  · rcases hYcr with h | h
    · exact Or.inl h
    · right
      rw [div_le_iff₀ hd']
      have : ((A (ch.sc.par Y) : ℤ) : ℝ) ≤ -(d : ℝ) := by exact_mod_cast h
      linarith
  · rw [div_lt_one hτD']; exact_mod_cast hτ1

/-- **The seven-point class 16976437215 (the book's worked example) is present at `p = 1/2`,
by Theorem 187** (tiny-hosted point `5` with the source `4`, host `0`; the rest is the frame
30191 with `e = [1, 2, 4, 3]` and satisfies Theorem 186 with the data of `s186g_present30191`;
the source is the rest point `2 = ch.Y`, critical, without a Z-child, not in the chosen part). -/
theorem s187d_present16976437215 : Modal.Present (1 / 2) (s017codeFrame 6 16976437215) :=
  s187d_present_data _ 5 (r := 1) ![0] (m := 4) ![1, 2, 4, 3] 2 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) s186ch30191 (by decide)
    (by decide) (by decide) (by decide) 8 (by norm_num) s186A30191 (by decide) s184rU8
    s184r_tab8 (3 / 2 : ℚ) (by norm_num) (fun h => absurd rfl h)
    (1) (-1) 20 (by norm_num) (by norm_num) (31 / 400 : ℚ) (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) s186κN30191 64 (by norm_num) (by decide +kernel)
    9 11 (by norm_num) (by norm_num) s186w30191 s186gL30191
    22 (by norm_num) (by decide +kernel) (by decide +kernel)

/-- **All 32 seven-point classes of Theorem 187 are present at `p = 1/2`.** -/
theorem S187D_all : ∀ c ∈ s187Classes, Modal.Present (1 / 2) (s017codeFrame 6 c.1) := by
  intro c hc
  by_cases h : c.1 = 16976437215
  · rw [h]; exact s187d_present16976437215
  · exact S187C_all c hc h

end Modal.GenSM
