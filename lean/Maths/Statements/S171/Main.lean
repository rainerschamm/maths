import Maths.Statements.S171.Lemmas
import Maths.Random.AlmostSure
import Maths.Modal.RandomFrame

/-!
# S171 (monograph Theorem 11.3): Goranko's Conjecture 4.8, assembled

Note, Theorem "main". This file proves it from two probabilistic inputs, stated as hypotheses:
* `hP`: the frames `P_k` are present (note, Theorem "paths"; monograph S85(a) for paths);
* `hZ`: the frames `Z_k` are absent (note, Theorem "zk-absent"; monograph S173).

* `validOn_of_present`: a present frame validates `ML^as`.
* `S171_valid`: if `φ ∈ ML^as` has `r` variables and depth at most `d ≥ 1`, then `Z_k ⊨ φ` for every
  `k > d·2^r`.
* `S171_of`: `ML^as` is not of the form `ML^r ⊕ Ψ` with `Ψ` finite (formulae over the variables
`ℕ`).
-/

namespace Modal

open Modal.Random Filter Topology Formula

variable {p : ℝ}

/-- A frame is present if the probability that the random frame maps onto it tends to `1`. -/
def Present (p : ℝ) {S : Type*} (RF : S → S → Prop) : Prop :=
  Tendsto (fun n => prob p (fun E : Config n => MapsOnto (rel E) RF)) atTop (𝓝 1)

/-- A present frame validates `ML^as`. -/
theorem validOn_of_present (hp : 0 ≤ p) (hp1 : p ≤ 1) {S α : Type*} {RF : S → S → Prop}
    (hpres : Present p RF) {φ : Formula α} (hφ : φ ∈ MLas p α) : ValidOn RF φ := by
  by_contra hnv
  have hle : ∀ n, Pn p n φ ≤ 1 - prob p (fun E : Config n => MapsOnto (rel E) RF) := by
    intro n
    have hsum := prob_add_not (p := p) (fun E : Config n => MapsOnto (rel E) RF)
    have : Pn p n φ ≤ prob p (fun E : Config n => ¬ MapsOnto (rel E) RF) :=
      prob_mono hp hp1 fun E hv hm => hnv (ValidOn.of_mapsOnto hm hv)
    linarith
  have hlim : Tendsto (fun n => 1 - prob p (fun E : Config n => MapsOnto (rel E) RF)) atTop
      (𝓝 0) := by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpres
  have := le_of_tendsto_of_tendsto hφ hlim (Eventually.of_forall hle)
  norm_num at this

/-- An isomorphism gives a surjective p-morphism, so validity transfers. -/
lemma FrameIso.validOn {W F α : Type*} {R : W → W → Prop} {RF : F → F → Prop} {e : W ≃ F}
    (he : FrameIso R RF e) {φ : Formula α} (h : ValidOn RF φ) : ValidOn R φ := by
  refine ValidOn.of_mapsOnto ⟨e.symm, e.symm.surjective, ⟨fun u v huv => ?_, fun u t ht => ?_⟩⟩ h
  · rw [he]; simpa using huv
  · refine ⟨e t, ?_, by simp⟩
    rw [he] at ht
    simpa using ht

/-- **S171, first part.** If `φ ∈ ML^as` has `r` variables and depth at most `d ≥ 1`, then `Z_k ⊨
φ` for
every `k > d·2^r` (given that the frames `P_k` are present). -/
theorem S171_valid (hp : 0 ≤ p) (hp1 : p ≤ 1) (hP : ∀ k, 2 ≤ k → Present p (Pk k)) {r d k : ℕ}
    (φ : Formula (Fin r)) (hφ : φ ∈ MLas p (Fin r)) (hd : 1 ≤ d) (hdep : φ.depth ≤ d)
    (hk : d * 2 ^ r < k) : ValidOn (Zk k) φ := by
  classical
  have hk2 : 2 ≤ k := by
    have : 1 ≤ d * 2 ^ r := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  intro V w
  by_contra hw
  -- a point that is not `(d-1)`-singular
  obtain ⟨j, hj⟩ : ∃ j : Fin k, ¬ IsSingular k V (d - 1) j := by
    by_contra hall
    push Not at hall
    have hc := card_singular_le hk2 V (d - 1)
    have : (Finset.univ.filter fun j : Fin k => IsSingular k V (d - 1) j) = Finset.univ :=
      Finset.filter_true_of_mem fun j _ => hall j
    rw [this, Finset.card_univ, Fintype.card_fin, show d - 1 + 1 = d by omega] at hc
    omega
  have hinv := invisible hk2 V d hd j hj φ hdep w
  obtain ⟨e, he⟩ := ZkPlus_iso_Pk hk2 j
  have hvalid : ValidOn (ZkPlus k j) φ :=
    FrameIso.validOn he (validOn_of_present hp hp1 (hP k hk2) hφ)
  exact hw (hinv.2 (hvalid V w))

/-! ## Formulae over `ℕ` -/

/-- One more than the largest variable index. -/
def Formula.maxVar : Formula ℕ → ℕ
  | var i => i + 1
  | falsum => 0
  | neg φ => φ.maxVar
  | conj φ ψ => max φ.maxVar ψ.maxVar
  | disj φ ψ => max φ.maxVar ψ.maxVar
  | imp φ ψ => max φ.maxVar ψ.maxVar
  | box φ => φ.maxVar
  | dia φ => φ.maxVar

/-- The same formula with the variables `0, …, r-1` as `Fin r`. -/
def Formula.toFin (r : ℕ) (hr : 0 < r) (φ : Formula ℕ) : Formula (Fin r) :=
  φ.subst fun i => var ⟨i % r, Nat.mod_lt _ hr⟩

lemma toFin_subst (r : ℕ) (hr : 0 < r) (φ : Formula ℕ) (h : φ.maxVar ≤ r) :
    (φ.toFin r hr).subst (var ∘ Fin.val) = φ := by
  induction φ with
  | var i =>
    simp only [Formula.toFin, Formula.subst, Function.comp_apply]
    simp only [Formula.maxVar] at h
    rw [Nat.mod_eq_of_lt (by omega)]
  | falsum => rfl
  | neg φ ih => simp only [Formula.toFin, Formula.subst] at ih ⊢; rw [ih h]
  | conj φ ψ ih1 ih2 =>
    simp only [Formula.maxVar, max_le_iff] at h
    simp only [Formula.toFin, Formula.subst] at ih1 ih2 ⊢; rw [ih1 h.1, ih2 h.2]
  | disj φ ψ ih1 ih2 =>
    simp only [Formula.maxVar, max_le_iff] at h
    simp only [Formula.toFin, Formula.subst] at ih1 ih2 ⊢; rw [ih1 h.1, ih2 h.2]
  | imp φ ψ ih1 ih2 =>
    simp only [Formula.maxVar, max_le_iff] at h
    simp only [Formula.toFin, Formula.subst] at ih1 ih2 ⊢; rw [ih1 h.1, ih2 h.2]
  | box φ ih => simp only [Formula.toFin, Formula.subst] at ih ⊢; rw [ih h]
  | dia φ ih => simp only [Formula.toFin, Formula.subst] at ih ⊢; rw [ih h]

lemma depth_toFin (r : ℕ) (hr : 0 < r) (φ : Formula ℕ) : (φ.toFin r hr).depth = φ.depth := by
  induction φ <;> simp_all [Formula.toFin, Formula.subst, Formula.depth]

/-- Renaming variables injectively changes neither validity nor its probability. -/
lemma Pn_subst_var {α β : Type*} {e : α → β} (he : Function.Injective e) (n : ℕ)
    (φ : Formula α) : Pn p n (φ.subst (var ∘ e)) = Pn p n φ := by
  unfold Pn
  congr 1
  funext E
  exact propext (validOn_subst_var_iff he φ)

lemma mem_MLas_subst_var_iff {α β : Type*} {e : α → β} (he : Function.Injective e)
    (φ : Formula α) : φ.subst (var ∘ e) ∈ MLas p β ↔ φ ∈ MLas p α := by
  unfold MLas
  simp only [Set.mem_ofPred_eq, Pn_subst_var he]

/-- **S171** (Goranko's Conjecture 4.8), from the two probabilistic inputs: `ML^as` is not finitely
axiomatisable over `ML^r`. -/
theorem S171_of (hp0 : 0 < p) (hp1 : p ≤ 1) (hP : ∀ k, 2 ≤ k → Present p (Pk k))
    (hZ : ∀ k, 2 ≤ k → Absent p (Zk k)) :
    ¬ ∃ Ψ : Finset (Formula ℕ), ∀ φ, φ ∈ MLas p ℕ ↔ Derives (MLr ℕ ∪ ↑Ψ) φ := by
  rintro ⟨Ψ, hΨ⟩
  set r := Ψ.sup Formula.maxVar + 1
  set d := Ψ.sup Formula.depth + 1
  set k := d * 2 ^ r + 2
  have hr : 0 < r := Nat.succ_pos _
  have hk2 : 2 ≤ k := by omega
  -- `Z_k` validates `Ψ`
  have hΨvalid : ∀ ψ ∈ Ψ, ValidOn (Zk k) ψ := by
    intro ψ hψ
    have hmem : ψ ∈ MLas p ℕ := (hΨ ψ).2 (Derives.ax (Or.inr hψ))
    have hmv : ψ.maxVar ≤ r := (Finset.le_sup (f := Formula.maxVar) hψ).trans (Nat.le_succ _)
    have hsub := toFin_subst r hr ψ hmv
    rw [← hsub] at hmem ⊢
    rw [mem_MLas_subst_var_iff Fin.val_injective] at hmem
    rw [validOn_subst_var_iff Fin.val_injective]
    refine S171_valid (d := d) (k := k) hp0.le hp1 hP _ hmem (Nat.succ_pos _) ?_ (by omega)
    rw [depth_toFin]
    exact (Finset.le_sup (f := Formula.depth) hψ).trans (Nat.le_succ _)
  -- so `Z_k` validates all of `ML^as`
  have hall : ∀ φ ∈ MLas p ℕ, ValidOn (Zk k) φ := fun φ hφ =>
    Derives.sound (fun ψ hψ => by
      rcases hψ with h | h
      · exact validOn_MLr (Zk_central (k := k)) h
      · exact hΨvalid ψ h) ((hΨ φ).1 hφ)
  -- but `χ_{Z_k}` is in `ML^as` and `Z_k` refutes it
  let e : Option (Fin k) → ℕ := fun o => match o with
    | none => 0
    | some i => i.val + 1
  have he : Function.Injective e := by
    intro a b h
    rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · exact absurd h.symm (Nat.succ_ne_zero _)
    · exact absurd h (Nat.succ_ne_zero _)
    · exact congrArg some (Fin.ext (Nat.succ_injective h))
  have hchi : (chi (Zk k)).subst (var ∘ e) ∈ MLas p ℕ :=
    (mem_MLas_subst_var_iff he _).2 ((chi_mem_MLas_iff_absent hp0 hp1 (Zk k)).2 (hZ k hk2))
  have hv := (validOn_subst_var_iff he _).1 (hall _ hchi)
  have : Nonempty (Option (Fin k)) := ⟨none⟩
  exact (lemma_2_2 (Zk k) (Zk_central (k := k)).twoStepComplete (Zk k)).2
    ⟨id, Function.surjective_id, ⟨fun _ _ h => h, fun u t h => ⟨t, h, rfl⟩⟩⟩ hv

end Modal
