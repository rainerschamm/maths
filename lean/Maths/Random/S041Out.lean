import Maths.Statements.S171.Paths

/-!
# S41 (monograph Theorem 7.7, `thm:out-seed`): an out-seed, the construction

A finite frame `ℱ` with a point `t`, a set `Γ ∌ t` and a point `z ∉ Γ ∪ {t}` such that the
absent arrows of `ℱ` are exactly `t → c`, `c ∈ Γ` (`OutSeedHyp`). The construction is the
staged one of `Maths/Statements/S171/Paths.lean` (the frames `P_k`) with one stage of cover and
`|Γ|` last stages side by side:

* split `Fin n` into parts `W_y` (`y ∈ ℱ`) by residues mod `|ℱ|`;
* `Q ⊆ W_t` a `ρ`-set hit by every point (`stage_cover` with `a = ∅`);
* `D_c` = the points of `W_c` that receive no arrow from `Q` (`c ∈ Γ`); every point outside `Q`
  must hit `D_c` (`stage_last`);
* the cluster of `y ∉ Γ ∪ {t}` contains `W_y`; the rest (`W_t \ Q`, `W_c \ D_c`) goes to `z`.

This is a variant of the book's proof (which goes through the five stages of Theorem 36 and
splits one set `D` into `|Γ|` parts); the bound is `2/L + δ + |Γ|(2/L + 1/n) + |ℱ| n q^{n/|ℱ|}`.
-/

namespace Modal.S041

set_option linter.unusedSectionVars false

open Modal Modal.Random Modal.Paths Finset Filter Topology

variable {F : Type*} [Fintype F]

lemma s041_if_pos {c : Prop} [Decidable c] (h : c) {α : Sort*} (a b : α) :
    (if c then a else b) = a := ite_eq_left_of_eq_true _ _ (eq_true h)

lemma s041_if_neg {c : Prop} [Decidable c] (h : ¬ c) {α : Sort*} (a b : α) :
    (if c then a else b) = b := ite_eq_right_of_eq_false _ _ (eq_false h)

variable [DecidableEq F] in
/-- The hypothesis of the out-seed construction: the absent arrows are exactly `t → c`,
`c ∈ Γ`, and `z ∉ Γ ∪ {t}`. -/
structure OutSeedHyp (RF : F → F → Prop) (t z : F) (Γ : Finset F) : Prop where
  tΓ : t ∉ Γ
  zt : z ≠ t
  zΓ : z ∉ Γ
  absent : ∀ u v, ¬ RF u v ↔ u = t ∧ v ∈ Γ

/-- `k + 1 = |ℱ|`. -/
abbrev kF (F : Type*) [Fintype F] : ℕ := Fintype.card F - 1

lemma kF_succ [Nonempty F] : kF F + 1 = Fintype.card F :=
  Nat.sub_add_cancel Fintype.card_pos

/-- An enumeration of `ℱ` by `Fin (k + 1)`. -/
noncomputable def eF (F : Type*) [Fintype F] [Nonempty F] : F ≃ Fin (kF F + 1) :=
  (Fintype.equivFin F).trans (finCongr kF_succ.symm)

variable [Nonempty F] {n : ℕ}

/-- The part `W_y`. -/
noncomputable def W (n : ℕ) (y : F) : Finset (Fin n) := part (kF F) n (eF F y).val

/-- The owner of a point: the `y` with `v ∈ W_y`. -/
noncomputable def own (v : Fin n) : F :=
  (eF F).symm ⟨v.val % (kF F + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

lemma mem_W {v : Fin n} {y : F} : v ∈ W n y ↔ own v = y := by
  rw [W, mem_part, own, Equiv.symm_apply_eq, Fin.ext_iff]

lemma W_disj {v : Fin n} {y y' : F} (h : v ∈ W n y) (h' : v ∈ W n y') : y = y' := by
  rw [mem_W] at h h'; rw [← h, ← h']

lemma card_W_ge (y : F) : n / (kF F + 1) ≤ (W n y).card :=
  card_part_ge (Nat.le_of_lt_succ (eF F y).isLt)

lemma sigma_le_card_W (y : F) (hn : kF F + 1 ≤ n) :
    (n : ℝ) / (2 * (kF F + 1)) ≤ (W n y).card :=
  sigma_le_card_part (Nat.le_of_lt_succ (eF F y).isLt) hn

variable [DecidableEq F] (n)

/-- The cluster `Q` of `t`. -/
noncomputable def Qs (t : F) (ρ : ℕ) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  pick (Good ∅ (missed ∅ (W n t) x) ρ x)

/-- The cluster `D_c` of `c ∈ Γ`. -/
noncomputable def Ds (t : F) (ρ : ℕ) (x : Fin n × Fin n → Bool) (c : F) : Finset (Fin n) :=
  missed (Qs n t ρ x) (W n c) x

open Classical in
/-- The map onto `ℱ`. -/
noncomputable def fmap (t z : F) (Γ : Finset F) (ρ : ℕ) (x : Fin n × Fin n → Bool)
    (v : Fin n) : F :=
  if v ∈ Qs n t ρ x then t
  else if own v ∈ Γ ∧ v ∈ Ds n t ρ x (own v) then own v
  else if own v ∉ Γ ∧ own v ≠ t then own v
  else z

variable {n}

lemma Qs_subset (t : F) (ρ : ℕ) (x : Fin n × Fin n → Bool) : Qs n t ρ x ⊆ W n t := by
  unfold Qs
  rcases pick_or (Good ∅ (missed ∅ (W n t) x) ρ x) with h | h
  · exact h.1.trans (missed_subset _ _ _)
  · rw [h]; exact empty_subset _

lemma Ds_subset (t : F) (ρ : ℕ) (x : Fin n × Fin n → Bool) (c : F) :
    Ds n t ρ x c ⊆ W n c := missed_subset _ _ _

section Map

variable {RF : F → F → Prop} {t z : F} {Γ : Finset F} {ρ : ℕ} {x : Fin n × Fin n → Bool}

lemma fmap_eq_t (hH : OutSeedHyp RF t z Γ) {v : Fin n} :
    fmap n t z Γ ρ x v = t ↔ v ∈ Qs n t ρ x := by
  unfold fmap
  constructor
  · intro h
    by_contra hv
    rw [s041_if_neg hv] at h
    split_ifs at h with h1 h2
    · exact hH.tΓ (h ▸ h1.1)
    · exact h2.2 h
    · exact hH.zt h
  · intro hv; rw [s041_if_pos hv]

lemma fmap_eq_c (hH : OutSeedHyp RF t z Γ) {v : Fin n} {c : F} (hc : c ∈ Γ) :
    fmap n t z Γ ρ x v = c ↔ v ∈ Ds n t ρ x c := by
  have hct : c ≠ t := fun e => hH.tΓ (e ▸ hc)
  constructor
  · intro h
    unfold fmap at h
    split_ifs at h with h0 h1 h2
    · exact absurd h hct.symm
    · rw [← h]; exact h1.2
    · exact absurd (h ▸ hc) h2.1
    · exact absurd (h ▸ hc) hH.zΓ
  · intro hv
    have ho : own v = c := mem_W.1 (Ds_subset t ρ x c hv)
    have hq : v ∉ Qs n t ρ x := fun hq => hct (ho.symm.trans (mem_W.1 (Qs_subset t ρ x hq)))
    unfold fmap
    rw [s041_if_neg hq, s041_if_pos ⟨ho ▸ hc, ho ▸ hv⟩, ho]

lemma fmap_of_W (hH : OutSeedHyp RF t z Γ) {v : Fin n} {y : F} (hyΓ : y ∉ Γ) (hyt : y ≠ t)
    (hv : v ∈ W n y) : fmap n t z Γ ρ x v = y := by
  have ho : own v = y := mem_W.1 hv
  have hq : v ∉ Qs n t ρ x := fun hq => hyt (ho.symm.trans (mem_W.1 (Qs_subset t ρ x hq)))
  unfold fmap
  rw [s041_if_neg hq, s041_if_neg (fun h => hyΓ (ho ▸ h.1)), s041_if_pos ⟨ho ▸ hyΓ, ho ▸ hyt⟩, ho]

/-- **The deterministic step.** If the cover stage succeeds (`h1`), every point outside `Q` hits
every `D_c` (`h2`), and every point hits every `W_y`, `y ∉ Γ ∪ {t}` (`h3`), then `fmap` is a
surjective p-morphism onto `ℱ`. -/
theorem mapsOnto_of_stages (hH : OutSeedHyp RF t z Γ) (hn : 0 < n) (hρ : 1 ≤ ρ)
    (h1 : ∃ Q, Good ∅ (missed ∅ (W n t) x) ρ x Q)
    (h2 : ∀ c ∈ Γ, ∀ s ∉ Qs n t ρ x, ∃ v ∈ Ds n t ρ x c, x (s, v) = true)
    (h3 : ∀ y, y ∉ Γ → y ≠ t → ∀ s, ∃ v ∈ W n y, x (s, v) = true) :
    MapsOnto (rel fun u v => x (u, v)) RF := by
  have hQ : Good ∅ (missed ∅ (W n t) x) ρ x (Qs n t ρ x) := pick_spec h1
  have s0 : Fin n := ⟨0, hn⟩
  -- a point outside `Q`
  obtain ⟨w, hw, -⟩ := h3 z hH.zΓ hH.zt s0
  have hwQ : w ∉ Qs n t ρ x := fun h =>
    hH.zt ((mem_W.1 hw).symm.trans (mem_W.1 (Qs_subset t ρ x h)))
  refine ⟨fmap n t z Γ ρ x, fun y => ?_, ⟨fun u v huv => ?_, fun u y hy => ?_⟩⟩
  · -- surjective
    by_cases hyt : y = t
    · subst hyt
      obtain ⟨v, hv⟩ := Finset.card_pos.1 (by rw [hQ.2.1]; omega)
      exact ⟨v, (fmap_eq_t hH).2 hv⟩
    by_cases hyΓ : y ∈ Γ
    · obtain ⟨v, hv, -⟩ := h2 y hyΓ w hwQ
      exact ⟨v, (fmap_eq_c hH hyΓ).2 hv⟩
    · obtain ⟨v, hv, -⟩ := h3 y hyΓ hyt s0
      exact ⟨v, fmap_of_W hH hyΓ hyt hv⟩
  · -- forth
    by_contra hc
    obtain ⟨hu, hv⟩ := (hH.absent _ _).1 hc
    have hu' := (fmap_eq_t hH).1 hu
    have hv' := (fmap_eq_c hH hv).1 rfl
    simp only [Ds, missed, Finset.mem_filter] at hv'
    have := hv'.2 u hu'
    simp only [rel] at huv
    rw [huv] at this
    exact Bool.noConfusion this
  · -- back
    by_cases hyt : y = t
    · subst hyt
      obtain ⟨v, hv, hx⟩ := hQ.2.2 u (Finset.notMem_empty u)
      exact ⟨v, hx, (fmap_eq_t hH).2 hv⟩
    by_cases hyΓ : y ∈ Γ
    · have hut : fmap n t z Γ ρ x u ≠ t := fun e => by
        rw [e] at hy
        exact (hH.absent _ _).2 ⟨rfl, hyΓ⟩ hy
      have huQ : u ∉ Qs n t ρ x := fun h => hut ((fmap_eq_t hH).2 h)
      obtain ⟨v, hv, hx⟩ := h2 y hyΓ u huQ
      exact ⟨v, hx, (fmap_eq_c hH hyΓ).2 hv⟩
    · obtain ⟨v, hv, hx⟩ := h3 y hyΓ hyt u
      exact ⟨v, hx, fmap_of_W hH hyΓ hyt hv⟩

end Map

/-! ## Which arrows the stages look at -/

section Dep

variable {t : F} {ρ : ℕ}

/-- `Q` is determined by the arrows ending in `W_t`. -/
lemma Qs_congr {x y : Fin n × Fin n → Bool} (h : ∀ c : Fin n × Fin n, c.2 ∈ W n t → x c = y c) :
    Qs n t ρ x = Qs n t ρ y := by
  have hW : ∀ s, ∀ v ∈ W n t, x (s, v) = y (s, v) := fun s v hv => h (s, v) hv
  have hD : missed ∅ (W n t) x = missed ∅ (W n t) y :=
    missed_congr _ _ fun u _ v hv => hW u v hv
  unfold Qs
  rw [hD]
  congr 1
  funext Q
  exact propext (good_congr (fun s v hv => hW s v (missed_subset _ _ _ hv)) Q)

/-- The last stage for `c` looks only at the arrows ending in `W_c`. -/
lemma last_dependsOn (a : Finset (Fin n)) (c : F) :
    Random.DependsOn (fun x : Fin n × Fin n → Bool =>
      ¬ ∀ s ∉ a, ∃ v ∈ missed a (W n c) x, x (s, v) = true) {e | e.2 ∈ W n c} := by
  intro x y h
  have hW : ∀ s, ∀ v ∈ W n c, x (s, v) = y (s, v) := fun s v hv => h (s, v) hv
  have hD : missed a (W n c) x = missed a (W n c) y :=
    missed_congr _ _ fun u _ v hv => hW u v hv
  show _ ↔ _
  simp only
  rw [hD]
  exact not_congr (forall₂_congr fun s _ => exists_congr fun v => and_congr_right fun hv => by
    rw [hW s v (missed_subset _ _ _ hv)])

end Dep

/-! ## Probabilities -/

section Prob

variable {p : ℝ} {RF : F → F → Prop} {t z : F} {Γ : Finset F}

/-- The bad events. -/
def Bad1 (n : ℕ) (t : F) (ρ : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  ¬ ∃ Q, Good ∅ (missed ∅ (W n t) x) ρ x Q

/-- The last stage for `c` fails. -/
def Bad2 (n : ℕ) (t : F) (ρ : ℕ) (Γ : Finset F) (x : Fin n × Fin n → Bool) : Prop :=
  ∃ c ∈ Γ, (Qs n t ρ x).card = ρ ∧
    ¬ ∀ s ∉ Qs n t ρ x, ∃ v ∈ missed (Qs n t ρ x) (W n c) x, x (s, v) = true

/-- Some point misses some part. -/
def Bad3 (n : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  ∃ y ∈ (univ : Finset F), ∃ s ∈ (univ : Finset (Fin n)), ∀ v ∈ W n y, x (s, v) = false

lemma not_maps_imp (hH : OutSeedHyp RF t z Γ) (hn : 0 < n) {ρ : ℕ} (hρ : 1 ≤ ρ)
    (x : Fin n × Fin n → Bool) (hx : ¬ MapsOnto (rel fun u v => x (u, v)) RF) :
    Bad1 n t ρ x ∨ Bad2 n t ρ Γ x ∨ Bad3 (F := F) n x := by
  by_contra hc
  rcases not_or.1 hc with ⟨h1, hc'⟩
  rcases not_or.1 hc' with ⟨h2, h3⟩
  unfold Bad1 at h1
  rw [not_not] at h1
  refine hx (mapsOnto_of_stages hH hn hρ h1 (fun c hc => ?_) (fun y _ _ s => ?_))
  · by_contra hh
    exact h2 ⟨c, hc, (pick_spec h1).2.1, hh⟩
  · by_contra hh
    push Not at hh
    exact h3 ⟨y, mem_univ _, s, mem_univ _, fun v hv => by simpa using hh v hv⟩

lemma pr_bad2_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (hH : OutSeedHyp RF t z Γ) {ρ : ℕ} {ε₂ : ℝ}
    (hε₂ : 0 ≤ ε₂)
    (hb2 : ∀ c ∈ Γ, ∀ a : Finset (Fin n), a.card = ρ →
      pr p (fun x => ¬ ∀ s ∉ a, ∃ v ∈ missed a (W n c) x, x (s, v) = true) ≤ ε₂) :
    pr p (Bad2 n t ρ Γ) ≤ Γ.card * ε₂ := by
  have hΓt : ∀ c ∈ Γ, c ≠ t := fun c hc e => hH.tΓ (e ▸ hc)
  refine (pr_exists_le hp hp1 _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun c hc => ?_
  refine pr_condition hp hp1 (K := {e : Fin n × Fin n | e.2 ∈ W n t}) (Qs n t ρ)
    (fun x y h => Qs_congr fun e he => h e he) (fun a => a.card = ρ)
    (fun a x => ¬ ∀ s ∉ a, ∃ v ∈ missed a (W n c) x, x (s, v) = true)
    (fun a => (last_dependsOn a c).mono fun e he hK => ?_) hε₂ (hb2 c hc)
  exact hΓt c hc (W_disj he hK)

lemma pr_bad3_le (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    pr p (Bad3 (F := F) n) ≤ ∑ y : F, n * (1 - p) ^ (W n y).card := by
  refine (pr_exists_le hp hp1 _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  refine (pr_exists_le hp hp1 _ _).trans (le_of_eq ?_)
  simp only [pr_row_allFalse, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **The union bound.** -/
theorem prob_not_maps_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (hH : OutSeedHyp RF t z Γ) (hn : 0 < n)
    {ρ : ℕ} (hρ : 1 ≤ ρ) {ε₁ ε₂ : ℝ} (hε₂ : 0 ≤ ε₂)
    (hb1 : pr p (fun x => ¬ ∃ Q, Q ⊆ missed ∅ (W n t) x ∧ Q.card = ρ ∧
        ∀ s ∉ (∅ : Finset (Fin n)), ∃ v ∈ Q, x (s, v) = true) ≤ ε₁)
    (hb2 : ∀ c ∈ Γ, ∀ a : Finset (Fin n), a.card = ρ →
      pr p (fun x => ¬ ∀ s ∉ a, ∃ v ∈ missed a (W n c) x, x (s, v) = true) ≤ ε₂) :
    prob p (fun E : Config n => ¬ MapsOnto (rel E) RF) ≤
      ε₁ + Γ.card * ε₂ + ∑ y : F, n * (1 - p) ^ (W n y).card := by
  rw [prob_eq_pr]
  have h0 := pr_mono hp hp1 (not_maps_imp hH hn hρ)
  have h1 := pr_or_le hp hp1 (Bad1 n t ρ) (fun x => Bad2 n t ρ Γ x ∨ Bad3 (F := F) n x)
  have h2 := pr_or_le hp hp1 (Bad2 n t ρ Γ) (Bad3 (F := F) n)
  have h3 : pr p (Bad1 n t ρ) ≤ ε₁ := le_of_eq_of_le (pr_congr fun x => Iff.rfl) hb1
  have h4 := pr_bad2_le hp hp1 hH hε₂ hb2
  have h5 := pr_bad3_le (F := F) (n := n) hp hp1
  linarith


/-! ## The limit -/

/-- For every `ε > 0`, eventually `Pr(no ℱ-partition) ≤ ε`. -/
theorem eventually_not_maps_le (hp0 : 0 < p) (hp1 : p < 1) (hH : OutSeedHyp RF t z Γ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, prob p (fun E : Config n => ¬ MapsOnto (rel E) RF) ≤ ε := by
  have hp : 0 ≤ p := hp0.le
  have hp1' : p ≤ 1 := hp1.le
  have hq : 0 < 1 - p := by linarith
  set k := kF F with hk
  set γ : ℝ := gm p k 0 with hγ
  set κ : ℝ := kp p k 0 with hκ
  have hγ0 : 0 < γ := gm_pos 0
  have hγv : γ = 16 * (k + 1) := by rw [hγ, gm]
  set σ : ℝ := 1 / (2 * (k + 1)) with hσ
  have hσ0 : 0 < σ := by positivity
  have hσγ : σ * γ = 8 := by rw [hσ, hγv]; field_simp; ring
  set C : ℝ := Γ.card + 1 with hC
  have hC0 : 0 < C := by positivity
  set δ : ℝ := ε / (4 * C) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨N1, hN1⟩ := stage_cover hp0 hp1 γ κ hγ0 (exp_lt_kp hq 0) (one_le_kp hq 0) δ hδ0
  have hLt := tendsto_coverL hp0 hp1
  filter_upwards [eventually_ge_atTop N1, eventually_coverL_le hp0 hp1 (γ / (1 - p)) 1 1 one_pos,
    eventually_coverL_le hp0 hp1 (2 * κ) 2 σ hσ0, hLt.eventually_ge_atTop 1,
    hLt.eventually_ge_atTop (2 / δ), eventually_ge_atTop (k + 1),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / δ),
    eventually_nq hp0 hp1 k (by positivity : 0 < ε / (4 * (k + 1)))]
    with n hn1 hrho hst hL hL2 hnk hn1d hnq
  set L := coverL p n with hLdef
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  -- the size `ρ`
  set ρ := rhoN p γ n with hρdef
  have hbr : γ * L < n * (1 - p) ^ ρ ∧ (n : ℝ) * (1 - p) ^ ρ ≤ γ * L / (1 - p) :=
    rhoN_spec (γ := γ) (n := n) hp0 hp1 (by positivity) (by
    have e : γ * L / (1 - p) = γ / (1 - p) * L := by ring
    rw [e]; linarith)
  have hρ1 : 1 ≤ ρ := by
    by_contra h0
    have h0' : ρ = 0 := by omega
    have := hbr.2
    rw [h0', pow_zero, mul_one] at this
    have e : γ * L / (1 - p) = γ / (1 - p) * L := by ring
    rw [e] at this; linarith
  -- the parts are large
  have hW : ∀ y : F, σ * n ≤ (W n y).card := fun y => by
    have := sigma_le_card_W (n := n) y hnk
    have e : σ * n = (n : ℝ) / (2 * (k + 1)) := by rw [hσ]; ring
    rw [e]; exact this
  -- stage 1
  have hb1 : pr p (fun x => ¬ ∃ Q, Q ⊆ missed ∅ (W n t) x ∧ Q.card = ρ ∧
      ∀ s ∉ (∅ : Finset (Fin n)), ∃ v ∈ Q, x (s, v) = true) ≤ 2 / L + δ := by
    refine hN1 n hn1 ∅ (W n t) ρ hL ?_ hbr.1 hbr.2
    rw [Finset.card_empty, pow_zero, mul_one]
    have h1 : (⌈κ * L⌉₊ : ℝ) < κ * L + 1 := Nat.ceil_lt_add_one (by
      have := one_le_kp (k := k) hq 0; positivity)
    have := hW t
    linarith
  -- the last stages
  have hb2 : ∀ c ∈ Γ, ∀ a : Finset (Fin n), a.card = ρ →
      pr p (fun x => ¬ ∀ s ∉ a, ∃ v ∈ missed a (W n c) x, x (s, v) = true) ≤ 2 / L + 1 / n := by
    intro c _ a ha
    refine stage_last hp0 hp1 a (W n c) hL ?_
    rw [ha]
    exact two_ceil_le (by norm_num) hL hσ0
      (mul_le_mul_of_nonneg_right (hW c) (pow_nonneg hq.le ρ) |>.trans_eq' (by ring)) hbr.1
      (by rw [hσγ]; norm_num)
  have hmain := prob_not_maps_le hp hp1' hH hn0 hρ1 (by positivity) hb1 hb2
  have hsum : ∑ y : F, (n : ℝ) * (1 - p) ^ (W n y).card ≤ ε / 4 := by
    calc ∑ y : F, (n : ℝ) * (1 - p) ^ (W n y).card ≤ ∑ _y : F, ε / (4 * (k + 1)) :=
          Finset.sum_le_sum fun y _ => le_trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hq.le (by linarith) (card_W_ge y)) hnR.le) hnq
      _ = ε / 4 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← kF_succ (F := F)]
          push_cast; rw [← hk]; field_simp
  have h2L : 2 / L ≤ δ := by
    rw [div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ hδ0] at hL2
    linarith
  have h1n : 1 / (n : ℝ) ≤ δ := by
    rw [div_le_iff₀ hnR]
    rw [div_le_iff₀ hδ0] at hn1d
    linarith
  have hCδ : C * δ = ε / 4 := by rw [hδ]; field_simp
  have hΓ0 : (0 : ℝ) ≤ Γ.card := by positivity
  have : (Γ.card : ℝ) * (2 / L + 1 / n) ≤ Γ.card * (2 * δ) :=
    mul_le_mul_of_nonneg_left (by linarith) hΓ0
  have : 2 / L + δ + Γ.card * (2 * δ) ≤ 2 * (C * δ) := by rw [hC]; nlinarith
  linarith

end Prob

/-- **S41, general form**: under `OutSeedHyp`, `ℱ` is present, for every `0 < p < 1`. -/
theorem outSeed_present {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {RF : F → F → Prop} {t z : F}
    {Γ : Finset F} (hH : OutSeedHyp RF t z Γ) : Present p RF := by
  unfold Present
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha =>
    Eventually.of_forall fun n => (prob_le_one hp0.le hp1.le _).trans_lt ha⟩
  filter_upwards [eventually_not_maps_le hp0 hp1 hH (by linarith : 0 < (1 - a) / 2)] with n hn
  have := prob_add_not (p := p) (fun E : Config n => MapsOnto (rel E) RF)
  linarith

end Modal.S041
