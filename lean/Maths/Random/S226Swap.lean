import Maths.Random.S226Scheme

/-!
# S226: the colours exchanged (the book's (c))

`swap3 τ` is the 3-type `τ` with the colours `0` and `1` exchanged at every level. Under the
complementary valuation every point has the swapped type (`tp3_compl`), so a frame that realises
`τ` realises `swap3 τ` (`realisesX_swap`), and every limit statement for `τ` transfers
(`pr_not_realises_swap_le`).
-/

namespace Modal.S226

open Modal.Random Modal.S236 Modal.S223 Finset

/-- A 1-type with the colours exchanged. -/
def swap1 (t : T1) : T1 := (!t.1, t.2.image (!·))
/-- A 2-type with the colours exchanged. -/
def swap2 (σ : T2) : T2 := (!σ.1, σ.2.image swap1)
/-- A 3-type with the colours exchanged. -/
def swap3 (τ : T3) : T3 := (!τ.1, τ.2.image swap2)

lemma swap1_swap1 (t : T1) : swap1 (swap1 t) = t := by
  obtain ⟨c, K⟩ := t
  simp only [swap1, Bool.not_not, image_image]
  congr 1
  conv_rhs => rw [← image_id (s := K)]
  congr 1; funext b; simp

lemma swap2_swap2 (σ : T2) : swap2 (swap2 σ) = σ := by
  obtain ⟨c, K⟩ := σ
  simp only [swap2, Bool.not_not, image_image]
  congr 1
  conv_rhs => rw [← image_id (s := K)]
  congr 1; funext t; simp [swap1_swap1]

section

variable {W : Type*} (R : W → W → Prop) (V : ℕ → Set W)

/-- The complementary valuation (of the one variable). -/
def complV : ℕ → Set W := fun _ => (V 0)ᶜ

variable {R V}

lemma col_compl (u : W) : col (complV V) u = !col V u := by
  classical
  unfold col complV
  by_cases h : u ∈ V 0 <;> simp [h]

lemma tpOf_compl {α : Type*} [Fintype α] [DecidableEq α] (f f' : W → α) (g : α → α)
    (hf : ∀ w, f' w = g (f w)) (u : W) :
    tpOf R (complV V) f' u = (!(tpOf R V f u).1, (tpOf R V f u).2.image g) := by
  classical
  refine Prod.ext (col_compl u) ?_
  ext a
  simp only [tpOf, mem_filter, mem_univ, true_and, mem_image, hf]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨f w, ⟨w, hw, rfl⟩, rfl⟩
  · rintro ⟨b, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, rfl⟩

lemma tp1_compl (u : W) : tp1 R (complV V) u = swap1 (tp1 R V u) :=
  tpOf_compl (col V) (col (complV V)) (!·) (fun w => col_compl w) u

lemma tp2_compl (u : W) : tp2 R (complV V) u = swap2 (tp2 R V u) :=
  tpOf_compl (tp1 R V) (tp1 R (complV V)) swap1 (fun w => tp1_compl w) u

lemma tp3_compl (u : W) : tp3 R (complV V) u = swap3 (tp3 R V u) :=
  tpOf_compl (tp2 R V) (tp2 R (complV V)) swap2 (fun w => tp2_compl w) u

end

lemma realisesX_swap {n : ℕ} {τ : T3} {x : Modal.S223.St n} (h : RealisesX τ x) :
    RealisesX (swap3 τ) x := by
  obtain ⟨V, w, hw⟩ := h
  exact ⟨complV V, w, by rw [tp3_compl, hw]⟩

lemma pr_not_realises_swap_le {n : ℕ} (τ : T3) :
    pr (1 / 2) (fun x : Modal.S223.St n => ¬ RealisesX (swap3 τ) x) ≤
      pr (1 / 2) (fun x : Modal.S223.St n => ¬ RealisesX τ x) :=
  pr_mono (by norm_num) (by norm_num) fun _ h h' => h (realisesX_swap h')

end Modal.S226
