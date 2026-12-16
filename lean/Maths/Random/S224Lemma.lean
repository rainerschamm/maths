import Maths.Random.S224Fail2

/-!
# S224: Lemma B given the key

* `bnd_key`: `P(D_Z ∧ key = y ∧ ¬ H_Z) ≤ P(D_Z ∧ key = y) β(y)`;
* `beta_le`: `β(y) ≤ Bexpr` from bounds on the sizes of the parts and classes of the key
  (`c₁ k ≤ |S_I|, |N_π|`, `|Nb| ≤ B`, `|S_A| + |N_B| ≤ L₁` on admissible labels and `≥ L₂` on
  the labels with `δ ≥ 1`).
-/

set_option linter.unusedSectionVars false

namespace Modal.S224

open Modal.S223 Modal.Random Modal.S236 Finset
open Modal.S207 (Rx)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : Dat ι} {n : ℕ}
variable {S : Finset (Fin n)} {ρ : ι → Fin n} {k : ℕ}

variable (d S ρ) in
/-- The sum of the six bounds. -/
noncomputable def beta (θ : ℝ) (y : KeyT ι n) : ℝ :=
  (∑ a ∈ S, ∑ π ∈ Pi d, (1 / 2 : ℝ) ^ (N0 S ρ y π).card) +
  (∑ u ∈ Nb S ρ y, ∑ π ∈ Pi d, (1 / 2 : ℝ) ^ (N0 S ρ y π).card) +
  (∑ j ∈ univ.filter (fun j => d.cout j = false), ∑ I ∈ parts d, (1 / 2 : ℝ) ^ (S0 S y I).card) +
  (∑ t ∈ Tri d θ, (1 - c5 d S ρ y t) ^ (Ub S ρ y).card) +
  (∑ w ∈ univ.filter (fun w => w ∉ univ.image ρ), ∑ t ∈ Tri d θ,
    (1 - c5 d S ρ y t / 2) ^ ((Ub S ρ y).card - 1)) +
  (∑ v ∈ (Zs S ρ)ᶜ, ∑ KM ∈ BadP d θ,
    2 * (1 / 2 : ℝ) ^ ((SA S y KM.1).card + (NB S ρ y KM.2).card))

lemma mem_BadP {θ : ℝ} {KM : Finset (ι → Bool) × Finset (ι → Bool)} :
    KM ∈ BadP d θ ↔ KM.1.Nonempty ∧ KM.1 ⊆ parts d ∧ KM.2 ⊆ Pi d ∧ 1 ≤ del d θ KM.1 KM.2 := by
  classical unfold BadP; simp

/-- **Lemma B given the key.** -/
theorem bnd_key (hv : Valid S ρ k) (hk : 1 ≤ k) {y : KeyT ι n} {x₀ : St n}
    (hy : key d S ρ x₀ = y) (hS0 : ∀ I ∈ parts d, (S0 S y I).Nonempty)
    (hN0 : ∀ π ∈ Pi d, (N0 S ρ y π).Nonempty) (θ : ℝ) :
    pr (1 / 2) (fun x => Cnd d S ρ y x ∧ ¬ Hev d S ρ θ x) ≤
      pr (1 / 2) (Cnd d S ρ y) * beta d S ρ θ y := by
  classical
  set C := Cnd d S ρ y
  have hsub := pr_mono (p := (1 / 2 : ℝ)) half_pos' half_le_one'
    (A := fun x => C x ∧ ¬ Hev d S ρ θ x)
    (B := fun x => (C x ∧ ∃ a ∈ S, ∃ π ∈ Pi d, ∀ e ∈ N0 S ρ y π, x (a, e) = false) ∨
      (C x ∧ ∃ u ∈ Nb S ρ y, ∃ π ∈ Pi d, ∀ e ∈ N0 S ρ y π, x (u, e) = false) ∨
      (C x ∧ ∃ j ∈ univ.filter (fun j => d.cout j = false), ∃ I ∈ parts d,
        ∀ a ∈ S0 S y I, x (ρ j, a) = false) ∨
      (C x ∧ ∃ t ∈ Tri d θ, ¬ ∃ v ∉ Zs S ρ, Q5 d S ρ y t v x) ∨
      (C x ∧ ∃ w ∈ univ.filter (fun w => w ∉ univ.image ρ), ∃ t ∈ Tri d θ,
        ¬ ∃ v ∉ Zs S ρ, Q6 d S ρ y w t v x) ∨
      (C x ∧ ∃ v ∈ (Zs S ρ)ᶜ, ∃ KM ∈ BadP d θ, B7 d S ρ y KM v x))
    (fun x h => by
      rcases fail_of_not_Hev h.1 hS0 h.2 with h' | h' | h' | h' | h' | h'
      · exact Or.inl ⟨h.1, h'⟩
      · exact Or.inr (Or.inl ⟨h.1, h'⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h.1, h'⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, h'⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, h'⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1, h'⟩)))))
  have o := fun A B => pr_or_le (p := (1 / 2 : ℝ)) (ι := Fin n × Fin n) half_pos' half_le_one' A B
  have b1 := bnd3S hv hy
  have b2 := bnd3O (d := d) hy
  have b3 := bnd4 hv hy
  have b4 := pr_cnd_exists_le (d := d) (S := S) (ρ := ρ) (y := y) (Tri d θ)
    (fun t x => ¬ ∃ v ∉ Zs S ρ, Q5 d S ρ y t v x) (fun t => (1 - c5 d S ρ y t) ^ (Ub S ρ y).card)
    (fun t ht => bnd5 hv hy hS0 hN0 ht)
  have b5 := pr_cnd_exists_le (d := d) (S := S) (ρ := ρ) (y := y)
    (univ.filter (fun w => w ∉ univ.image ρ))
    (fun w x => ∃ t ∈ Tri d θ, ¬ ∃ v ∉ Zs S ρ, Q6 d S ρ y w t v x)
    (fun w => ∑ t ∈ Tri d θ, (1 - c5 d S ρ y t / 2) ^ ((Ub S ρ y).card - 1))
    (fun w hw => pr_cnd_exists_le _ _ _ fun t ht => bnd6 hv hy hS0 hN0 ht (mem_filter.1 hw).2)
  have b6 := pr_cnd_exists_le (d := d) (S := S) (ρ := ρ) (y := y) ((Zs S ρ)ᶜ)
    (fun v x => ∃ KM ∈ BadP d θ, B7 d S ρ y KM v x)
    (fun v => ∑ KM ∈ BadP d θ, 2 * (1 / 2 : ℝ) ^ ((SA S y KM.1).card + (NB S ρ y KM.2).card))
    (fun v hv' => pr_cnd_exists_le _ _ _ fun KM hKM =>
      bnd7 hv hk hy (mem_compl.1 hv') KM (mem_BadP.1 hKM).2.2.1)
  refine hsub.trans ?_
  refine (o _ _).trans ?_
  refine (add_le_add le_rfl (o _ _)).trans ?_
  refine (add_le_add le_rfl (add_le_add le_rfl (o _ _))).trans ?_
  refine (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl (o _ _)))).trans ?_
  refine (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl
    (add_le_add le_rfl (o _ _))))).trans ?_
  have e : pr (1 / 2) C * beta d S ρ θ y = pr (1 / 2) C * (∑ a ∈ S, ∑ π ∈ Pi d,
      (1 / 2 : ℝ) ^ (N0 S ρ y π).card) + (pr (1 / 2) C * (∑ u ∈ Nb S ρ y, ∑ π ∈ Pi d,
      (1 / 2 : ℝ) ^ (N0 S ρ y π).card) + (pr (1 / 2) C *
      (∑ j ∈ univ.filter (fun j => d.cout j = false), ∑ I ∈ parts d,
        (1 / 2 : ℝ) ^ (S0 S y I).card) + (pr (1 / 2) C *
      (∑ t ∈ Tri d θ, (1 - c5 d S ρ y t) ^ (Ub S ρ y).card) + (pr (1 / 2) C *
      (∑ w ∈ univ.filter (fun w => w ∉ univ.image ρ), ∑ t ∈ Tri d θ,
        (1 - c5 d S ρ y t / 2) ^ ((Ub S ρ y).card - 1)) + pr (1 / 2) C *
      (∑ v ∈ (Zs S ρ)ᶜ, ∑ KM ∈ BadP d θ,
        2 * (1 / 2 : ℝ) ^ ((SA S y KM.1).card + (NB S ρ y KM.2).card)))))) := by
    unfold beta; ring
  rw [e]
  gcongr

end Modal.S224
