import Maths.Random.S238SigmaLim

/-!
# S238σ (monograph chapter 14, `\stno{238}`, Theorem 14.65): the book's frames `𝓗^τ_{σ,f}`

Source: `thesis/statements/238-frames-for-the-last-three-types-without-g1.md` and the monograph,
chapter 14 (Definition `def:H-tau-frames`, Theorem 14.65). `p = 1/2`. This file closes the gap of
`Maths/Statements/S238.lean`, where (b) and (c) are proved for "some admissible set `S` of
labels": here they are proved for the book's frames `𝓗^τ_{σ,f} = s238_H fD fE fC fB fr
(s238_bookS σ)`, `σ` an assignment of `0` or `1` to the triples `(M_D, M_E, M_K)` (only its values
on the `186` keys matter).

## Statements

* `S238sg_card`: `𝓗^τ_{σ,f}` has `15 + 8 · (129 + N_σ)` points (`N_σ ≤ 186` the number of keys
  with `σ = 1`), between `1,047` and `2,535`; there are `186` keys
  (`Maths/Statements/S238SigmaFrame.lean`, by `decide +kernel`).
* `S238sg_b`: for all large `k`, at `n = ⌈2 k 2^k⌉` (`s229b_nstar`), the probability that `𝒢_n`
  maps onto `𝓗^τ_{σ,f}` for some `σ` and `f` is at least `e^{-36}/32768`, for each of the three
  types.
* `S238sg_c`: for some `σ` and `f` the frame `𝓗^τ_{σ,f}` is not absent (pigeonhole over the
  finitely many sets `s238_bookS σ` and `f`).
* `S238sg_ups2`, `S238sg_ups3`, `S238sg_psi3`: for some `σ` and `f` the book's frame
  `𝓗^τ_{σ,f}` has a central point, realises `τ` at `r̂`, is not absent and not present, has
  `15 + 8 · (129 + N_σ)` points (between `1,047` and `2,535`), and `¬τ̂ ∉ Λ`.

## The proof, and how it differs from the book's

As in `Maths/Statements/S238.lean` (the cores of Theorem 235, the marked point `r`, Bonferroni,
the anticoncentration for (S4), the conditioning on the set `K` for (S5), (S6), Paley–Zygmund),
with two more conditions in the good event (`Maths/Random/S238SigmaCond.lean`): (Bal), every
class of `D₀`, `E₀` and `K` within `k/48` of a quarter of its set (Chebyshev, given `K`), and the
window `⌊17k/10⌋ ≤ |K| ≤ ⌊23k/10⌋` (Chebyshev for `|K|` with `s = k/4`, as before). On that event
(`s238sg_labs_eq`) every `D`- and `E`-class has between `⌊k/5⌋` and `⌊3k/10⌋` points and every
`K`-class between `2⌊k/5⌋` and `2⌊3k/10⌋`, so `s(M) ≤ s₀ = k - 18` for weight `w ≤ 3` and
`s(M) > s₀` for `w ≥ 5`; for `w = 4` the values at `r̂, ŷ_C, ŷ_B` change `s(M)` by at most `3`
and the gap `(s₀, s₁)` with `s₁ = k + l + 30` makes the side of the gap depend only on the triple.
So the labels that occur (exactly those with `s(M) ≤ s₀`, by N3 and N4) are `s238_bookS σ_x`
with `σ_x(t) = [s(0, 0, 0, t) ≤ s₀]`: the book's "`σ` is the sign of `s - log n`", with the
threshold `s₀` in place of `log n`. The constant stays `e^{-36}/32768`: the two new error terms
are at most `1/32` each, and the Chebyshev term for `|K|` is now bounded by `1/32` instead of
`1/16`.

## Not formalised

The book's constants `0.0213`, `0.00060` and the functions `N_τ`, `S₀`; that `σ` is determined
by `n` as the book's sign pattern (here `σ` is the existential witness of the pigeonhole); the
factor `2^189`; the corollary's table counts (34,926 and 19,759); the remarks.
-/

namespace Modal.S238

open Modal.S228 Modal.S229 Modal.S229B Modal.S232 Modal.S235 Modal.Random Modal.S236
  Modal.GenSM Modal.S224
open Filter Topology Real Finset

/-- **The count of points**: `𝓗^τ_{σ,f}` has `15 + 8 · (129 + N_σ)` points, between `1,047`
and `2,535`, and there are `186` keys. -/
theorem S238sg_card (σ : s238sg_Tri → Bool) :
    Fintype.card (s238_Pt (s238_bookS σ)) = 15 + 8 * (129 + s238sg_nkey σ) ∧
      1047 ≤ Fintype.card (s238_Pt (s238_bookS σ)) ∧
      Fintype.card (s238_Pt (s238_bookS σ)) ≤ 2535 ∧
      (univ.filter s238sg_key).card = 186 :=
  ⟨s238sg_card_points σ, (s238sg_points_range σ).1, (s238sg_points_range σ).2,
    s238sg_card_key⟩

/-! ## (b) -/

/-- **Theorem 238(b)** for the book's frames, with the constant `e^{-36}/32768`: for all large
`k`, the random frame with `n = ⌈2 k 2^k⌉` points has an `𝓗^τ_{σ,f}`-partition for some `σ` and
some `f` with probability at least `e^{-36}/32768`. -/
theorem S238sg_b {fD fE : Bool} (hf : ¬ (fD = true ∧ fE = true)) : ∀ᶠ k : ℕ in atTop,
    exp (-36) / 32768 ≤
      prob (1 / 2) (fun E : Config (s229b_nstar k) =>
        ∃ (fC fB fr : Bool) (σ : s238sg_Tri → Bool),
          MapsOnto (rel E) (s238_H fD fE fC fB fr (s238_bookS σ))) := by
  filter_upwards [eventually_ge_atTop (2 ^ 60), s229b_eventually_big] with k hk hbig
  have hk64 : 64 ≤ k := le_trans (by norm_num) hk
  have h60 : 60 ≤ Nat.log 2 k := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 hk
  have h1 := Nat.pow_log_le_self 2 (x := k) (by omega)
  have h2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) k
  have h3 := (s229b_sq_le_two_pow _ (by omega : 6 ≤ Nat.log 2 k)).trans h1
  have hkl : 60 * Nat.log 2 k + 1000 ≤ k := by
    have hl := s238_log_big _ h60
    have hsq : Nat.log 2 k + 49 ≤ (Nat.log 2 k + 49) ^ 2 := Nat.le_self_pow (by norm_num) _
    omega
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
  have hW := s238sg_W_pos (n := s229b_nstar (a + 1)) hk64 hbig h1 h2 h3 h60 rfl hf
  rw [prob_eq_pr]
  refine hW.trans (pr_mono (by norm_num) (by norm_num) fun x hx => ?_)
  obtain ⟨ω, hω, hG⟩ := gsm_W_ne_zero hx
  exact s238sg_Good_maps hω hf hkl hG

/-! ## (c) -/

/-- **Theorem 238(c)** for the book's frames: for some `σ` and some `f` the frame `𝓗^τ_{σ,f}` is
not absent. -/
theorem S238sg_c {fD fE : Bool} (hf : ¬ (fD = true ∧ fE = true)) :
    ∃ (fC fB fr : Bool) (σ : s238sg_Tri → Bool),
      ¬ Absent (1 / 2) (s238_H fD fE fC fB fr (s238_bookS σ)) := by
  suffices h : ∃ (fC fB fr : Bool) (S : Finset s238_Lab), (∃ σ, S = s238_bookS σ) ∧
      ¬ Absent (1 / 2) (s238_H fD fE fC fB fr S) by
    obtain ⟨fC, fB, fr, S, ⟨σ, rfl⟩, h⟩ := h
    exact ⟨fC, fB, fr, σ, h⟩
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  by_contra hno
  push Not at hno
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ,
    M = (univ : Finset (Bool × Bool × Bool × Finset s238_Lab)).card := ⟨_, rfl⟩
  have hc : (0 : ℝ) < exp (-36) / 32768 / (M + 1) := by positivity
  have hev : ∀ i : Bool × Bool × Bool × Finset s238_Lab, ∀ᶠ k : ℕ in atTop,
      prob (1 / 2) (fun E : Config (s229b_nstar k) => (∃ σ, i.2.2.2 = s238_bookS σ) ∧
        MapsOnto (rel E) (s238_H fD fE i.1 i.2.1 i.2.2.1 i.2.2.2)) <
          exp (-36) / 32768 / (M + 1) := by
    rintro ⟨fC, fB, fr, S⟩
    by_cases hS : ∃ σ, S = s238_bookS σ
    · have := ((hno fC fB fr S hS).comp s229b_nstar_tendsto).eventually (gt_mem_nhds hc)
      filter_upwards [this] with k hk
      exact lt_of_le_of_lt (prob_mono hp hp1 fun E h => h.2) hk
    · refine Eventually.of_forall fun k => ?_
      have h0 : prob (1 / 2) (fun _ : Config (s229b_nstar k) => ¬ True) = 0 := by
        have := prob_add_not (p := (1 / 2 : ℝ)) (fun _ : Config (s229b_nstar k) => True)
        rw [prob_true] at this
        linarith
      exact lt_of_le_of_lt ((prob_mono hp hp1 fun E h => absurd h.1 hS).trans h0.le) hc
  obtain ⟨k, hk1, hk2⟩ := ((S238sg_b hf).and (eventually_all.2 hev)).exists
  replace hk1 : exp (-36) / 32768 ≤ prob (1 / 2) (fun E : Config (s229b_nstar k) =>
      ∃ (fC fB fr : Bool) (S : Finset s238_Lab), (∃ σ, S = s238_bookS σ) ∧
        MapsOnto (rel E) (s238_H fD fE fC fB fr S)) :=
    hk1.trans (prob_mono hp hp1 fun E ⟨fC, fB, fr, σ, hM⟩ => ⟨fC, fB, fr, _, ⟨σ, rfl⟩, hM⟩)
  have hsum : prob (1 / 2) (fun E : Config (s229b_nstar k) =>
      ∃ (fC fB fr : Bool) (S : Finset s238_Lab), (∃ σ, S = s238_bookS σ) ∧
        MapsOnto (rel E) (s238_H fD fE fC fB fr S)) ≤
      M * (exp (-36) / 32768 / (M + 1)) := by
    have h := prob_exists_le (p := (1 / 2 : ℝ)) hp hp1
      (univ : Finset (Bool × Bool × Bool × Finset s238_Lab))
      (fun i (E : Config (s229b_nstar k)) => (∃ σ, i.2.2.2 = s238_bookS σ) ∧
        MapsOnto (rel E) (s238_H fD fE i.1 i.2.1 i.2.2.1 i.2.2.2))
    refine le_trans (le_trans (prob_mono hp hp1 fun E ⟨fC, fB, fr, S, hS⟩ =>
      ⟨(fC, fB, fr, S), mem_univ _, hS⟩) h) ?_
    refine (Finset.sum_le_sum fun i _ => (hk2 i).le).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, hMdef]
  have hlt : ∀ c : ℝ, 0 < c → (M : ℝ) * (c / (M + 1)) < c := by
    intro c hc0
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
    linarith [mul_comm (M : ℝ) c]
  have := hlt (exp (-36) / 32768) (by positivity)
  linarith

/-- **Theorem 238** for the book's frames, for the type of the flags: some `𝓗^τ_{σ,f}` has a
central point, realises `τ` at `r̂`, is not absent and (if `p_n(τ) → 0` outside the exceptional
sizes) not present; and `¬τ̂ ∉ Λ`. -/
theorem S238sg_flags {fD fE : Bool} (hf : ¬ (fD = true ∧ fE = true))
    (h0 : Tendsto (fun n => prob (1 / 2) (fun E : Config n => Realises (s235_type fD fE) E))
      (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0)) :
    ∃ (fC fB fr : Bool) (σ : s238sg_Tri → Bool),
      (∃ x, IsCentral (s238_H fD fE fC fB fr (s238_bookS σ)) x) ∧
      tp3 (s238_H fD fE fC fB fr (s238_bookS σ)) (s238_VF (s238_bookS σ)) (.inl .r) =
        s235_type fD fE ∧
      ¬ Absent (1 / 2) (s238_H fD fE fC fB fr (s238_bookS σ)) ∧
      ¬ Present (1 / 2) (s238_H fD fE fC fB fr (s238_bookS σ)) ∧
      Formula.neg (hat3 (s235_type fD fE)) ∉ s203Lam (1 / 2) ℕ := by
  obtain ⟨fC, fB, fr, σ, hA⟩ := S238sg_c hf
  obtain ⟨hc, ht⟩ := S238a_book σ fD fE fC fB fr
  exact ⟨fC, fB, fr, σ, hc, ht, hA, (s232_not_present h0 ⟨_, _, ht⟩).2,
    notMem_Lam_of hc hA ht⟩

/-- **Theorem 238 for `υ₂`, for the book's frames**: some `𝓗^{υ₂}_{σ,f}` has a central point,
realises `υ₂` at `r̂`, is not absent and not present, and has `15 + 8 · (129 + N_σ)` points
(between `1,047` and `2,535`); and `¬υ̂₂ ∉ Λ`. -/
theorem S238sg_ups2 : ∃ (fC fB fr : Bool) (σ : s238sg_Tri → Bool),
    (∃ x, IsCentral (s238_H true false fC fB fr (s238_bookS σ)) x) ∧
    tp3 (s238_H true false fC fB fr (s238_bookS σ)) (s238_VF (s238_bookS σ)) (.inl .r) =
      ups2 ∧
    ¬ Absent (1 / 2) (s238_H true false fC fB fr (s238_bookS σ)) ∧
    ¬ Present (1 / 2) (s238_H true false fC fB fr (s238_bookS σ)) ∧
    Fintype.card (s238_Pt (s238_bookS σ)) = 15 + 8 * (129 + s238sg_nkey σ) ∧
    1047 ≤ Fintype.card (s238_Pt (s238_bookS σ)) ∧
    Fintype.card (s238_Pt (s238_bookS σ)) ≤ 2535 ∧
    phiUps2 ∉ s203Lam (1 / 2) ℕ := by
  have h := S238sg_flags (fD := true) (fE := false) (by decide)
    (by rw [s235_type_ups2]; exact S232d₂.2.2)
  rw [s235_type_ups2] at h
  obtain ⟨fC, fB, fr, σ, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨c1, c2, c3, -⟩ := S238sg_card σ
  exact ⟨fC, fB, fr, σ, h1, h2, h3, h4, c1, c2, c3, h5⟩

/-- **Theorem 238 for `υ₃`, for the book's frames**. -/
theorem S238sg_ups3 : ∃ (fC fB fr : Bool) (σ : s238sg_Tri → Bool),
    (∃ x, IsCentral (s238_H false true fC fB fr (s238_bookS σ)) x) ∧
    tp3 (s238_H false true fC fB fr (s238_bookS σ)) (s238_VF (s238_bookS σ)) (.inl .r) =
      ups3 ∧
    ¬ Absent (1 / 2) (s238_H false true fC fB fr (s238_bookS σ)) ∧
    ¬ Present (1 / 2) (s238_H false true fC fB fr (s238_bookS σ)) ∧
    Fintype.card (s238_Pt (s238_bookS σ)) = 15 + 8 * (129 + s238sg_nkey σ) ∧
    1047 ≤ Fintype.card (s238_Pt (s238_bookS σ)) ∧
    Fintype.card (s238_Pt (s238_bookS σ)) ≤ 2535 ∧
    phiUps3 ∉ s203Lam (1 / 2) ℕ := by
  have h := S238sg_flags (fD := false) (fE := true) (by decide)
    (by rw [s235_type_ups3]; exact S232d₃.2.2)
  rw [s235_type_ups3] at h
  obtain ⟨fC, fB, fr, σ, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨c1, c2, c3, -⟩ := S238sg_card σ
  exact ⟨fC, fB, fr, σ, h1, h2, h3, h4, c1, c2, c3, h5⟩

/-- **Theorem 238 for `ψ₃`, for the book's frames**. -/
theorem S238sg_psi3 : ∃ (fC fB fr : Bool) (σ : s238sg_Tri → Bool),
    (∃ x, IsCentral (s238_H false false fC fB fr (s238_bookS σ)) x) ∧
    tp3 (s238_H false false fC fB fr (s238_bookS σ)) (s238_VF (s238_bookS σ)) (.inl .r) =
      psi3 ∧
    ¬ Absent (1 / 2) (s238_H false false fC fB fr (s238_bookS σ)) ∧
    ¬ Present (1 / 2) (s238_H false false fC fB fr (s238_bookS σ)) ∧
    Fintype.card (s238_Pt (s238_bookS σ)) = 15 + 8 * (129 + s238sg_nkey σ) ∧
    1047 ≤ Fintype.card (s238_Pt (s238_bookS σ)) ∧
    Fintype.card (s238_Pt (s238_bookS σ)) ≤ 2535 ∧
    phiPsi3 ∉ s203Lam (1 / 2) ℕ := by
  have h := S238sg_flags (fD := false) (fE := false) (by decide)
    (by rw [s235_type_psi3]; exact S235a.2.2)
  rw [s235_type_psi3] at h
  obtain ⟨fC, fB, fr, σ, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨c1, c2, c3, -⟩ := S238sg_card σ
  exact ⟨fC, fB, fr, σ, h1, h2, h3, h4, c1, c2, c3, h5⟩

end Modal.S238
