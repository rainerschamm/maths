import Maths.Statements.S168

/-!
# S170 (monograph Proposition 10.7, `prop:relative-minimality`): minimality relative to `ℛ`

**Statement (book).** Let `ℛ` be a set of frames of `𝒞`, closed under isomorphism, all absent.
`ℱ` is `ℛ`-minimal if `ℱ ∈ ℛ` and no quotient of `ℱ` by a proper congruence is in `ℛ`.
* (a) Every axiom frame in `ℛ` is `ℛ`-minimal.
* (b) If every absent frame of `𝒞` with fewer points than `ℱ` has a quotient in `ℛ` (possibly
  itself), then `ℱ ∈ ℛ` is an axiom frame iff it is `ℛ`-minimal.

**Formal statements.** Frames on `Fin n`; `ℛ` is a predicate `R : (n : ℕ) → (Fin n → Fin n →
Prop) → Prop` all of whose members are absent. "Quotient by a proper congruence" is read as "image
on `Fin k` with `2 ≤ k < n`" (by S167(a) the images are the quotients up to isomorphism, and a
quotient by a proper congruence has between 2 and `n - 1` blocks); with this reading closure of
`ℛ` under isomorphism is not needed. `s170Min R ℱ` is `ℛ`-minimality.
* `S170a`: `s167Axiom p ℱ → R n ℱ → s170Min R ℱ`.
* `S170b`: for `ℱ` with a central point, `0 < p < 1`, if every absent frame with a central point
  on `Fin m`, `m < n`, maps onto some member of `ℛ`, then for `ℱ ∈ ℛ`:
  `s167Axiom p ℱ ↔ s170Min R ℱ`.
The book says the proposition does not depend on `p`; (b) uses `0 < p < 1` only to know that the
one-point reflexive frame is present (S10), as in the book's proof. The tables are not formalised.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Modal.Random

variable {p : ℝ}

/-- `ℛ`-minimality: `ℱ ∈ ℛ` and no image of `ℱ` with `2 ≤ k < n` points is in `ℛ`. -/
def s170Min (R : (n : ℕ) → (Fin n → Fin n → Prop) → Prop) {n : ℕ}
    (RF : Fin n → Fin n → Prop) : Prop :=
  R n RF ∧ ∀ (k : ℕ) (G : Fin k → Fin k → Prop), 2 ≤ k → k < n → MapsOnto RF G → ¬ R k G

variable {R : (n : ℕ) → (Fin n → Fin n → Prop) → Prop}

/-- **S170(a)**: an axiom frame in `ℛ` is `ℛ`-minimal. -/
theorem S170a (hR : ∀ n (G : Fin n → Fin n → Prop), R n G → Absent p G) {n : ℕ}
    {RF : Fin n → Fin n → Prop} (h : s167Axiom p RF) (hF : R n RF) : s170Min R RF :=
  ⟨hF, fun k G _ hk hon hG => h.2 k G hk hon (hR k G hG)⟩

/-- **S170(b)**: under the hypothesis on the smaller absent frames, `ℱ ∈ ℛ` is an axiom frame
iff it is `ℛ`-minimal. -/
theorem S170b (hp0 : 0 < p) (hp1 : p < 1)
    (hR : ∀ n (G : Fin n → Fin n → Prop), R n G → Absent p G) {n : ℕ}
    {RF : Fin n → Fin n → Prop} {x : Fin n} (hx : IsCentral RF x)
    (hsmall : ∀ m < n, ∀ G : Fin m → Fin m → Prop, (∃ c, IsCentral G c) → Absent p G →
      ∃ (k : ℕ) (G' : Fin k → Fin k → Prop), MapsOnto G G' ∧ R k G')
    (hF : R n RF) : s167Axiom p RF ↔ s170Min R RF := by
  refine ⟨fun h => S170a hR h hF, fun hmin => ⟨hR n RF hF, fun m G hm hon hAG => ?_⟩⟩
  obtain ⟨f, hfs, hf⟩ := hon
  have hcG := hx.image hf hfs
  obtain ⟨k, G', hon', hRG'⟩ := hsmall m hm G ⟨f x, hcG⟩ hAG
  obtain ⟨g, hgs, hg⟩ := hon'
  have hkm : k ≤ m := by simpa using Fintype.card_le_of_surjective g hgs
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · interval_cases k
    · exact (g (f x)).elim0
    · have hc' := hcG.image hg hgs
      have hpres := s167_one_present hp0 hp1 (G := G') (by
        rw [Subsingleton.elim (0 : Fin 1) (g (f x))]; exact hc'.1)
      exact s168_not_absent_of_present hpres (hR 1 G' hRG')
  · exact hmin.2 k G' hk2 (by omega) (MapsOnto.trans ⟨f, hfs, hf⟩ ⟨g, hgs, hg⟩) hRG'

end Modal
