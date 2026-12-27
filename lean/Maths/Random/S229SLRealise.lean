import Maths.Random.S229SPlan
import Maths.Statements.S229

/-!
# S229S, Stage L: a triple counted by `Z*` gives a point of type `τ₂` (book Theorem 14.29,
Lemma 1)

`s229s_stageL : s229s_StageL`: for every `n, k, m₀` and every configuration
`x : Fin n × Fin n → Bool`, if `Z*(x) ≠ 0` (some triple `(D, r, y)` with `|D| = k` satisfies
(C1)–(C4), (W), (C5) and (G)), then the frame of `x` realises `τ₂`: the point `r` has the type
`τ₂` under the valuation true exactly on `D`.

## Proof

The triple counted by `Z*` is unpacked and its conditions are translated from coordinates
(`x (u, v) = true`) and the finite sets `E_D`, `T_D` of the plan into the hypotheses of the
earlier Lemma 1, `Modal.S229.S229_lemma1` (`Maths/Statements/S229.lean`), on the frame
`rel (fun u v => x (u, v))` with `D` as a set. The conditions `|D| = k` and (W) are not used
(as in the book).

## Not formalised

Nothing of Stage L is left out.
-/

namespace Modal.S229S

open Finset Modal.Random Modal.S228 Modal.S229

variable {n : ℕ}

lemma s229sl_mem_ED {D : Finset (Fin n)} {x : Fin n × Fin n → Bool} {v : Fin n} :
    v ∈ s229s_ED D x ↔ v ∉ (D : Set (Fin n)) ∧
      ∀ d ∈ (D : Set (Fin n)), ¬ x (v, d) = true := by
  classical
  unfold s229s_ED
  simp only [mem_filter, mem_univ, true_and, Bool.not_eq_true]
  rfl

lemma s229sl_mem_TD {D : Finset (Fin n)} {x : Fin n × Fin n → Bool} {v : Fin n} :
    v ∈ s229s_TD D x ↔ v ∉ (D : Set (Fin n)) ∧
      ¬ (v ∉ (D : Set (Fin n)) ∧ ∀ d ∈ (D : Set (Fin n)), ¬ x (v, d) = true) := by
  classical
  unfold s229s_TD
  rw [mem_filter, s229sl_mem_ED]
  simp only [mem_univ, true_and, mem_coe]

/-- **Lemma 1 on coordinates**: the conditions (C1)–(C5) and (G) of a triple give `τ₂` at `r`. -/
theorem s229sl_realises {D : Finset (Fin n)} {r y : Fin n} {x : Fin n × Fin n → Bool}
    (h14 : s229s_C14 D r y x) (h5 : s229s_C5 D r x) (hG : s229s_G D x) :
    Realises tau2 (fun u v => x (u, v)) := by
  obtain ⟨hrD, hyD, -, C1, C2, ⟨hrr, hry, hy⟩, C4⟩ := h14
  refine ⟨fun _ => (D : Set (Fin n)), r, ?_⟩
  refine S229_lemma1 (R := rel fun u v => x (u, v)) (D : Set (Fin n)) r y
    (by simpa using hrD) (by simpa using hyD) ?_ ?_ ⟨?_, hry, ?_⟩ ?_ ?_ ?_
  · intro u hu v hv h
    have := C1 u (by simpa using hu) v (by simpa using hv)
    simp [rel, this] at h
  · intro d hd
    have := C2 d (by simpa using hd)
    simp [rel, this.1, this.2]
  · intro h; simp [rel, hrr] at h
  · intro w hw hwE
    have := hy w (s229sl_mem_ED.2 hwE)
    simp [rel, this] at hw
  · intro v hvE hvr hvy hrv w hvw hwE
    have := C4 v (s229sl_mem_ED.2 hvE) hvr hvy hrv w (s229sl_mem_ED.2 hwE)
    simp [rel, this] at hvw
  · intro v hvT hrv
    obtain ⟨w, hwE, hvw⟩ := h5 v (s229sl_mem_TD.2 hvT) hrv
    exact ⟨w, hvw, s229sl_mem_ED.1 hwE⟩
  · intro v
    obtain ⟨w, hwT, hvw⟩ := hG v
    exact ⟨w, hvw, s229sl_mem_TD.1 hwT⟩

/-- **Stage L**: `Z* ≠ 0` gives a point of type `τ₂`. -/
theorem s229s_stageL : s229s_StageL := by
  classical
  intro n k m0 x hx
  unfold s229s_Zs at hx
  obtain ⟨t, ht⟩ := Finset.card_ne_zero.1 (by exact_mod_cast hx)
  obtain ⟨-, h14, -, h5, hG⟩ := mem_filter.1 ht
  exact s229sl_realises h14 h5 hG

end Modal.S229S
