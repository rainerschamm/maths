import Maths.Random.S222B
import Maths.Statements.S208
import Maths.Statements.S203

/-!
# S222 (monograph chapter 14, `\stno{222}`): the smallest open 3-type `t₀` is realised

Source: `thesis/statements/222-the-smallest-open-type-is-realised.md` and the monograph,
chapter 14. `p = 1/2`.

Types are those of `Maths/Random/S236Types.lean` (one variable; colour `1` where it holds), with
`g₀, d₁` from `Maths/Statements/S209.lean` and `e₀ = (0, {0})`. The 3-type
`t₀ = (0, {(0, {g₀, d₁, e₀})})` (`typeT0`); `¬t̂₀` (`phiT0`).

**The frame `𝓕₀`** (`F0`, on `Fin 17`): `0 = x` (central), `1 = r`, `2 = j₁`, `3 = j₀`, and
`4..16` the points `v_{cab₁b₀}` for the 13 words other than `1a00` and `1111`, in lexicographic
order (`0000, 0001, 0010, 0011, 0100, 0101, 0110, 0111, 1001, 1010, 1011, 1101, 1110`); all arrows
except the book's 35 (`F0Abs`, `F0Abs_card`). It is isomorphic (`f0Iso`, by `decide`) to the frame
`RF0` defined by the book's rule (`r → s` iff `c`, `s → r` iff `a`, `s → j₁` iff `b₁`, `s → j₀`
iff `b₀`, all other arrows present).

## Statements

* **(a)** `S222a`: the probability that `𝒢_n` has a valuation and a point of type `t₀` tends to
  `1`; `S222a_Pn`, `S222a_notMem_MLas`: `P_n(¬t̂₀) → 0`, so `¬t̂₀ ∉ ML^as`.
* **(b)** `S222b`: along `n_k = 5k2^k` (`nB`; the book's `⌈5k2^k⌉`, an integer) the probability
  that `𝒢_{n_k}` has an `𝓕₀`-partition tends to `1`; `S222b_not_absent`: `𝓕₀` is not absent;
  `S222b_image`: nor is any p-morphic image of it.
* **(c)** `S222c`: under the valuation true at `j₁, j₀` the point `r` of `𝓕₀` has the type `t₀`;
  `S222c_notMem_Lam`: `¬t̂₀ ∉ Λ` (`s203Lam`: the formulae valid on every finite frame with a
  central point that is not absent).

## Proof, and how it differs from the book's

`Maths/Random/S222*.lean`: the book's configuration `(S, r)`, events `D_{S,r}` and `G_{S,r}`,
its second moment, and for (b) the split `J₁ = J`, `J₀ = S \ J`, Lemma 2 and `P(H | D) → 1`.
* **The second moment** (`pr_pair`, `ex_Y2_le_ratio`): the book's pair bound with its weights
  `2^o ≤ 1 + 2^{i+1}([r=r'] + [r∈S'] + [r'∈S]) + 4^{i+1}[r∈S'][r'∈S]`, summed exactly over
  `r, r'` (the book's `ω_i`); Theorem 207's cruder `γ_i`; the conditions at `r, r'` dropped at
  the cost of a factor `(1-2^{-k})^{-2}`. For `i > i₀` the bound `ω_i ≤ 4·4^{k-i}` (the book:
  `1 + O(l/u)`), absorbed into the geometric sum of Theorem 207's top range.
* **The window**: `5/2·k2^k ≤ n < 5(k+1)2^k` (`θ ∈ [2.5, 5(1+1/k))`) for both parts; `f ≥ 1/50`
  on `[2.2, 5.1]` (the book: `θ ∈ [2.6, 5.3)`, `f(5.3) > 0.017`). For (a), `k` is the largest with
  `5k2^k ≤ 2n`; for (b), `n = 5k2^k`.
* **`G` given `D`** (`pr_badA_le`): Chebyshev for `|E|` (restricted to `D`) for the book's
  Chernoff bound; the book's condition (g1) is required of every point outside `S ∪ {r}`, (g3)
  follows from (g2), and (g2) is bounded via the upper deviation of `|E|` instead of the book's
  `|T| ≥ n/3`.
* **`H` given `D`** (`pr_badB_le`): the split `J` is part of the configuration (`(S, r, J)` with
  `J ≠ ∅ ≠ S \ J`; for each `(S, r)` at most one `J` matches), which accounts for the book's
  `P(J₁ = ∅ or J₀ = ∅) = 2^{1-k}`; Chebyshev on each signature class instead of Chernoff
  (`m = k + ⌊k/16⌋`, mean at least `(5k-1)/4`); the "fair coins" by conditioning.
* Only the limits are verified; no rates.

## Not formalised

That `t₀` is the smallest normal form left open by Theorem 220, that Theorem 221 does not apply,
the remarks (the window of `θ`, the eight seven-point classes, other `p`), and "whether `𝓕₀` is
present is open". `¬t̂₀ ∉ Λ` is given in the form of `s203Lam` (as for Theorem 214).
-/

namespace Modal.S222

open Modal.Random Modal.S236 Modal.S209 Modal.S207 Finset Filter Topology

/-! ## (a) -/

/-- Realising `t₀` on the random frame (configurations). -/
def RealisesT0E {n : ℕ} (E : Config n) : Prop :=
  ∃ V : ℕ → Set (Fin n), ∃ w, tp3 (rel E) V w = typeT0

lemma prob_not_realises (n : ℕ) :
    prob (1 / 2) (fun E : Config n => ¬ RealisesT0E E) =
      pr (1 / 2) (fun x : St n => ¬ RealisesT0 x) := by
  rw [prob_eq_pr]; rfl

/-- **Theorem 222(a)**: `P(𝒢_n realises t₀) → 1`. -/
theorem S222a :
    Tendsto (fun n => prob (1 / 2) (fun E : Config n => RealisesT0E E)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub s222a_tendsto
  simp only [sub_zero] at h
  refine h.congr fun n => ?_
  have := prob_add_not (p := (1 / 2 : ℝ)) (fun E : Config n => RealisesT0E E)
  rw [prob_not_realises] at this
  linarith

lemma Pn_phiT0 (n : ℕ) :
    Pn (1 / 2) n phiT0 = prob (1 / 2) (fun E : Config n => ¬ RealisesT0E E) := by
  unfold Pn
  congr 1
  funext E
  simp only [phiT0, RealisesT0E, ValidOn, sat_neg, sat_hat3, not_exists]

/-- **Theorem 222(a)**: `P_n(¬t̂₀) → 0`. -/
theorem S222a_Pn : Tendsto (fun n => Pn (1 / 2) n phiT0) atTop (𝓝 0) := by
  refine s222a_tendsto.congr fun n => ?_
  rw [Pn_phiT0, prob_not_realises]

/-- **Theorem 222(a)**: `¬t̂₀ ∉ ML^as`. -/
theorem S222a_notMem_MLas : phiT0 ∉ MLas (1 / 2) ℕ := fun h =>
  absurd (tendsto_nhds_unique S222a_Pn h) (by norm_num)

/-! ## (b) -/

lemma prob_not_maps (k : ℕ) :
    prob (1 / 2) (fun E : Config (nB k) => ¬ MapsOnto (rel E) RF0) =
      pr (1 / 2) (fun x : St (nB k) => ¬ MapsOnto (Rx x) RF0) := by
  rw [prob_eq_pr]; rfl

lemma RF0_tendsto :
    Tendsto (fun k => prob (1 / 2) (fun E : Config (nB k) => MapsOnto (rel E) RF0)) atTop
      (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub s222b_tendsto
  simp only [sub_zero] at h
  refine h.congr fun k => ?_
  have := prob_add_not (p := (1 / 2 : ℝ)) (fun E : Config (nB k) => MapsOnto (rel E) RF0)
  rw [prob_not_maps] at this
  linarith

lemma nB_tendsto : Tendsto nB atTop atTop := by
  refine tendsto_atTop_mono (fun k => ?_) tendsto_id
  unfold nB
  have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  show k ≤ 5 * k * 2 ^ k
  nlinarith

/-- Along `n_k`, the probability of an `ℱ`-partition tends to `1` for every image `ℱ` of `𝓕₀`. -/
lemma tendsto_image {G : Type*} {RG : G → G → Prop} (h : MapsOnto RF0 RG) :
    Tendsto (fun k => prob (1 / 2) (fun E : Config (nB k) => MapsOnto (rel E) RG)) atTop
      (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le RF0_tendsto tendsto_const_nhds
    (fun _ => prob_mono (by norm_num) (by norm_num) fun _ hE => hE.trans h)
    (fun _ => prob_le_one (by norm_num) (by norm_num) _)

/-- **Theorem 222(b)**: along `n_k = 5k2^k`, `P(𝒢_{n_k} has an 𝓕₀-partition) → 1`. -/
theorem S222b :
    Tendsto (fun k => prob (1 / 2) (fun E : Config (nB k) => MapsOnto (rel E) F0)) atTop
      (𝓝 1) := tendsto_image RF0_maps_F0

/-- **Theorem 222(b)**: every p-morphic image of `𝓕₀` (`𝓕₀` included) is not absent. -/
theorem S222b_image {G : Type*} {RG : G → G → Prop} (h : MapsOnto F0 RG) :
    ¬ Absent (1 / 2) RG := by
  intro hA
  have h0 := hA.comp nB_tendsto
  have h1 := tendsto_image (RF0_maps_F0.trans h)
  exact absurd (tendsto_nhds_unique h0 h1) (by norm_num)

/-- **Theorem 222(b)**: `𝓕₀` is not absent. -/
theorem S222b_not_absent : ¬ Absent (1 / 2) F0 :=
  S222b_image ⟨id, Function.surjective_id, ⟨fun _ _ h => h, fun _ t h => ⟨t, h, rfl⟩⟩⟩

/-! ## (c) -/

/-- The valuation of (c): true at `j₁, j₀`. -/
def cbF0 : Fin 17 → Bool :=
  ![false, false, true, true, false, false, false, false, false, false, false, false, false,
    false, false, false, false]

/-- **Theorem 222(c)**: under the valuation true at `j₁, j₀`, `r` has the type `t₀`. -/
theorem S222c : tp3 F0 (Modal.S208.valOf cbF0) 1 = typeT0 := by
  rw [Modal.S208.tp3_eq]; decide

/-- **Theorem 222(c)**: `¬t̂₀ ∉ Λ`. -/
theorem S222c_notMem_Lam : phiT0 ∉ s203Lam (1 / 2) ℕ := by
  intro h
  have := h 17 F0 ⟨0, F0_central⟩ S222b_not_absent (Modal.S208.valOf cbF0) 1
  simp only [phiT0, sat_neg, sat_hat3] at this
  exact this S222c

end Modal.S222
