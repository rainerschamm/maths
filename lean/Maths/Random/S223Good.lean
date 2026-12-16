import Maths.Random.S223Type

/-!
# S223: the failure of the good events given `D_Z` (the book's Lemma 2), general bounds

All bounds are of the form `P(D_Z ∧ failure) ≤ P(D_Z) · ε`, uniform in the configuration. They
all come from the product formula (`pr_prod`, `pr_prod_le`): given `D_Z` the patterns of the
outside points are independent, and the arrows outside `Z` that are in no pattern are fair coins.

* `pr_no_exists`: no outside point has a property `Q` of its pattern: `≤ (1 - q)^N`;
* `pr_no_arrow`: a point that is not a role has no arrow to an outside point with `Q`:
  `≤ (1 - q/2)^N`; `pr_no_arrow_out`: the same for an outside point that is not bulk, with the
  extra factor `2^{-k}/pok`;
* `pr_noS`: a role with `cout = false` has no arrow into `S`: `= 2^{-k}`;
* `pr_D_inE`: `P(D ∧ X ⊆ E) = P(D) (2^{-k} m_e/pok)^{|X|}` (the factorial moments of `|E|`);
* `pr_D_Eset` and the conditioning on `E = E₀`: `pr_bulk_miss` (some bulk point misses `E`,
  `|E| ≥ m`: `≤ N 2^{1-m}`), `pr_pat_E` (no bulk point of a given pattern sees, resp. misses, `E`,
  `1 ≤ |E| ≤ M`).
-/

set_option linter.unusedSectionVars false

namespace Modal.S223

open Modal.Random Modal.S236 Modal.S209 Modal.S207 Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : Dat ι} {n : ℕ}
variable {S : Finset (Fin n)} {ρ : ι → Fin n} {k : ℕ}

/-- **Comparison of two products.** -/
lemma pr_prod_le (F G : Fin n → St n → Prop) (KF KG : Fin n → Finset (Fin n × Fin n))
    (hKF : RegOK S ρ KF) (hKG : RegOK S ρ KG)
    (hF : ∀ v ∉ Zs S ρ, Modal.Random.DependsOn (F v) ↑(Kp S ρ v ∪ KF v))
    (hG : ∀ v ∉ Zs S ρ, Modal.Random.DependsOn (G v) ↑(Kp S ρ v ∪ KG v))
    (c : Fin n → ℝ) (hc : ∀ v ∉ Zs S ρ, pr (1 / 2) (F v) ≤ c v * pr (1 / 2) (G v)) :
    pr (1 / 2) (fun x => Pre d S ρ x ∧ ∀ v ∈ (Zs S ρ)ᶜ, F v x) ≤
      pr (1 / 2) (fun x => Pre d S ρ x ∧ ∀ v ∈ (Zs S ρ)ᶜ, G v x) * ∏ v ∈ (Zs S ρ)ᶜ, c v := by
  rw [pr_prod F KF hKF hF, pr_prod G KG hKG hG, mul_assoc, ← prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (pr_nonneg' _)
  refine Finset.prod_le_prod₀ (fun v _ => pr_nonneg' _) fun v hv => ?_
  rw [mul_comm]; exact hc v (mem_compl.1 hv)

lemma PD_eq (hv : Valid S ρ k) :
    pr (1 / 2) (fun x => Pre d S ρ x ∧ ∀ v ∈ (Zs S ρ)ᶜ, ok d S ρ v x) = PD d n k := pr_D hv

lemma dep_ok' (v : Fin n) (K : Finset (Fin n × Fin n)) :
    Modal.Random.DependsOn (ok d S ρ v) ↑(Kp S ρ v ∪ K) :=
  (dep_ok v).mono (by intro a; simp only [coe_union]; exact Or.inl)

lemma pr_ok_and (hv : Valid S ρ k) {v : Fin n} (hvZ : v ∉ Zs S ρ) (Q : St n → Prop)
    (hQ : ∀ x, Q x → ok d S ρ v x) :
    pr (1 / 2) (fun x => ok d S ρ v x ∧ ¬ Q x) = pok d k - pr (1 / 2) Q := by
  have h := pr_split Q (ok d S ρ v)
  rw [pr_ok hv hvZ, pr_congr (A := fun x => Q x ∧ ok d S ρ v x) (B := Q)
    (fun x => ⟨fun h => h.1, fun h => ⟨h, hQ x h⟩⟩)] at h
  rw [pr_congr (B := fun x => ¬ Q x ∧ ok d S ρ v x) (fun x => and_comm)]
  linarith

/-! ## No outside point with a property -/

lemma le_mul_pok {a q : ℝ} (ha : 0 ≤ a) (hqa : q ≤ a) : q * pok d k ≤ a := by
  have h1 : pok d k ≤ 1 := pok_le_one
  by_cases hq : 0 ≤ q
  · have h2 : 0 ≤ pok d k := by
      have := lam_le_one (d := d); have := lam_nonneg (d := d)
      unfold pok; have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    nlinarith
  · replace hq := not_le.1 hq
    have h2 : 0 ≤ pok d k := by
      have := lam_le_one (d := d); have := lam_nonneg (d := d)
      unfold pok; have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
      nlinarith
    nlinarith

lemma prod_const_O (hv : Valid S ρ k) (c : ℝ) :
    ∏ _v ∈ (Zs S ρ)ᶜ, c = c ^ (n - (k + Fintype.card ι)) := by
  rw [prod_const, card_O hv]

/-- **No outside point has the property `Q`.** -/
lemma pr_no_exists (hv : Valid S ρ k) (Q : Fin n → St n → Prop)
    (hQ : ∀ v ∉ Zs S ρ, ∀ x, Q v x → ok d S ρ v x)
    (hdep : ∀ v ∉ Zs S ρ, Modal.Random.DependsOn (Q v) ↑(Kp S ρ v)) {q : ℝ}
    (hq : ∀ v ∉ Zs S ρ, q ≤ pr (1 / 2) (Q v)) :
    pr (1 / 2) (fun x => D d S ρ x ∧ ¬ ∃ v ∉ Zs S ρ, Q v x) ≤
      PD d n k * (1 - q) ^ (n - (k + Fintype.card ι)) := by
  have hsub := pr_mono (p := (1 / 2 : ℝ)) half_pos' half_le_one'
    (A := fun x => D d S ρ x ∧ ¬ ∃ v ∉ Zs S ρ, Q v x)
    (B := fun x => Pre d S ρ x ∧ ∀ v ∈ (Zs S ρ)ᶜ, ok d S ρ v x ∧ ¬ Q v x) (fun x h =>
      ⟨h.1.1, fun v hv => ⟨h.1.2 v hv, fun hQ' => h.2 ⟨v, mem_compl.1 hv, hQ'⟩⟩⟩)
  refine hsub.trans ?_
  have h := pr_prod_le (d := d) (fun v x => ok d S ρ v x ∧ ¬ Q v x) (fun v => ok d S ρ v)
    (fun _ => (∅ : Finset (Fin n × Fin n))) (fun _ => (∅ : Finset (Fin n × Fin n)))
    regOK_empty regOK_empty
    (fun v hvZ => ((dep_ok (d := d) (S := S) (ρ := ρ) v).and (hdep v hvZ).not).mono
      (by simp))
    (fun v _ => dep_ok' (d := d) v _) (fun _ => 1 - q) (fun v hvZ => by
      rw [pr_ok_and hv hvZ (Q v) (hQ v hvZ), pr_ok hv hvZ]
      have := le_mul_pok (d := d) (k := k) (pr_nonneg' (Q v)) (hq v hvZ)
      linarith)
  rwa [PD_eq hv, prod_const_O hv] at h

/-! ## No arrow to an outside point with a property -/

lemma notMem_Kp_col {w v : Fin n} (hw : w ∉ univ.image ρ) (hvZ : v ∉ Zs S ρ) :
    (w, v) ∉ (↑(Kp S ρ v) : Set (Fin n × Fin n)) := by
  intro h
  rcases Kp_cases (mem_coe.1 h) with ⟨h1, h2⟩ | ⟨-, h2⟩
  · exact hvZ (h1 ▸ h2)
  · exact hw h2

lemma regOK_col {w : Fin n} (hw : w ∉ univ.image ρ) :
    RegOK S ρ (fun v => {(w, v)}) :=
  Or.inl fun v _ a ha => by rw [mem_singleton] at ha; subst ha; exact ⟨rfl, hw⟩

lemma dep_coinQ (Q : Fin n → St n → Prop)
    (hdep : ∀ v ∉ Zs S ρ, Modal.Random.DependsOn (Q v) ↑(Kp S ρ v)) (w : Fin n) {v : Fin n}
    (hvZ : v ∉ Zs S ρ) :
    Modal.Random.DependsOn (fun x => ok d S ρ v x ∧ ¬ (Q v x ∧ x (w, v) = true))
      ↑(Kp S ρ v ∪ {(w, v)}) := by
  intro x y h
  have h1 : ∀ a ∈ (↑(Kp S ρ v) : Set _), x a = y a := fun a ha =>
    h a (by simp only [coe_union]; exact Or.inl ha)
  have h2 : x (w, v) = y (w, v) := h _ (by simp)
  simp only
  rw [dep_ok v x y h1, hdep v hvZ x y h1, h2]

lemma pr_coinQ (hv : Valid S ρ k) (Q : Fin n → St n → Prop)
    (hQ : ∀ v ∉ Zs S ρ, ∀ x, Q v x → ok d S ρ v x)
    (hdep : ∀ v ∉ Zs S ρ, Modal.Random.DependsOn (Q v) ↑(Kp S ρ v)) {w v : Fin n}
    (hw : w ∉ univ.image ρ) (hvZ : v ∉ Zs S ρ) :
    pr (1 / 2) (fun x => ok d S ρ v x ∧ ¬ (Q v x ∧ x (w, v) = true)) =
      pok d k - pr (1 / 2) (Q v) / 2 := by
  rw [pr_ok_and hv hvZ (fun x => Q v x ∧ x (w, v) = true) (fun x h => hQ v hvZ x h.1),
    pr_coin (hdep v hvZ) (notMem_Kp_col hw hvZ)]

/-- **A point that is not a role has no arrow to an outside point with `Q`.** -/
lemma pr_no_arrow (hv : Valid S ρ k) (Q : Fin n → St n → Prop)
    (hQ : ∀ v ∉ Zs S ρ, ∀ x, Q v x → ok d S ρ v x)
    (hdep : ∀ v ∉ Zs S ρ, Modal.Random.DependsOn (Q v) ↑(Kp S ρ v)) {q : ℝ}
    (hq : ∀ v ∉ Zs S ρ, q ≤ pr (1 / 2) (Q v)) {w : Fin n} (hw : w ∉ univ.image ρ) :
    pr (1 / 2) (fun x => D d S ρ x ∧ ¬ ∃ v ∉ Zs S ρ, Q v x ∧ x (w, v) = true) ≤
      PD d n k * (1 - q / 2) ^ (n - (k + Fintype.card ι)) := by
  have hsub := pr_mono (p := (1 / 2 : ℝ)) half_pos' half_le_one'
    (A := fun x => D d S ρ x ∧ ¬ ∃ v ∉ Zs S ρ, Q v x ∧ x (w, v) = true)
    (B := fun x => Pre d S ρ x ∧ ∀ v ∈ (Zs S ρ)ᶜ, ok d S ρ v x ∧ ¬ (Q v x ∧ x (w, v) = true))
    (fun x h => ⟨h.1.1, fun v hv => ⟨h.1.2 v hv, fun hQ' => h.2 ⟨v, mem_compl.1 hv, hQ'⟩⟩⟩)
  refine hsub.trans ?_
  have h := pr_prod_le (d := d) (fun v x => ok d S ρ v x ∧ ¬ (Q v x ∧ x (w, v) = true))
    (fun v => ok d S ρ v) (fun v => {(w, v)})
    (fun _ => (∅ : Finset (Fin n × Fin n))) (regOK_col hw) regOK_empty
    (fun v hvZ => dep_coinQ Q hdep w hvZ)
    (fun v _ => dep_ok' (d := d) v _) (fun _ => 1 - q / 2) (fun v hvZ => by
      rw [pr_coinQ hv Q hQ hdep hw hvZ, pr_ok hv hvZ]
      have := le_mul_pok (d := d) (k := k) (pr_nonneg' (Q v)) (hq v hvZ)
      linarith)
  rwa [PD_eq hv, prod_const_O hv] at h

/-- **An outside point that is not bulk has no arrow to an outside point with `Q`.** -/
lemma pr_no_arrow_out (hv : Valid S ρ k) (hk : 1 ≤ k) (Q : Fin n → St n → Prop)
    (hQ : ∀ v ∉ Zs S ρ, ∀ x, Q v x → ok d S ρ v x)
    (hdep : ∀ v ∉ Zs S ρ, Modal.Random.DependsOn (Q v) ↑(Kp S ρ v)) {q : ℝ}
    (hq : ∀ v ∉ Zs S ρ, q ≤ pr (1 / 2) (Q v)) {w : Fin n} (hwZ : w ∉ Zs S ρ) :
    pr (1 / 2) (fun x => D d S ρ x ∧ ¬ bulk S w x ∧
      ¬ ∃ v ∉ Zs S ρ, Q v x ∧ x (w, v) = true) ≤
      PD d n k * (2 * (1 / 2) ^ k * (1 - q / 2) ^ (n - (k + Fintype.card ι) - 1)) := by
  have hw : w ∉ univ.image ρ := fun h => hwZ (image_sub_Zs h)
  have hsub := pr_mono (p := (1 / 2 : ℝ)) half_pos' half_le_one'
    (A := fun x => D d S ρ x ∧ ¬ bulk S w x ∧ ¬ ∃ v ∉ Zs S ρ, Q v x ∧ x (w, v) = true)
    (B := fun x => Pre d S ρ x ∧ ∀ v ∈ (Zs S ρ)ᶜ,
      (ok d S ρ v x ∧ ¬ (Q v x ∧ x (w, v) = true)) ∧ (v = w → ¬ bulk S v x))
    (fun x h => ⟨h.1.1, fun v hv => ⟨⟨h.1.2 v hv, fun hQ' => h.2.2 ⟨v, mem_compl.1 hv, hQ'⟩⟩,
      fun e => e ▸ h.2.1⟩⟩)
  refine hsub.trans ?_
  have h := pr_prod_le (d := d)
    (fun v x => (ok d S ρ v x ∧ ¬ (Q v x ∧ x (w, v) = true)) ∧ (v = w → ¬ bulk S v x))
    (fun v => ok d S ρ v) (fun v => {(w, v)})
    (fun _ => (∅ : Finset (Fin n × Fin n))) (regOK_col hw) regOK_empty
    (fun v hvZ => by
      intro x y h
      have h1 : ∀ a ∈ (↑(Kp S ρ v) : Set _), x a = y a := fun a ha =>
        h a (by simp only [coe_union]; exact Or.inl ha)
      have h2 := dep_coinQ (d := d) Q hdep w hvZ x y h
      simp only at h2 ⊢
      rw [h2, dep_bulk v x y h1])
    (fun v _ => dep_ok' (d := d) v _)
    (fun v => if v = w then 2 * (1 / 2) ^ k else 1 - q / 2) (fun v hvZ => by
      rw [pr_ok hv hvZ]
      by_cases hvw : v = w
      · subst hvw
        rw [if_pos rfl]
        have h1 := pr_mono (p := (1 / 2 : ℝ)) half_pos' half_le_one'
          (A := fun x => (ok d S ρ v x ∧ ¬ (Q v x ∧ x (v, v) = true)) ∧
            (v = v → ¬ bulk S v x)) (B := fun x => ¬ bulk S v x) (fun x h => h.2 rfl)
        rw [pr_nbulk hv hvZ] at h1
        have h2 := pok_ge (d := d) hk
        have h3 : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
        nlinarith
      · rw [if_neg hvw]
        rw [pr_congr (B := fun x => ok d S ρ v x ∧ ¬ (Q v x ∧ x (w, v) = true))
          (fun x => by simp [hvw]), pr_coinQ hv Q hQ hdep hw hvZ]
        have := le_mul_pok (d := d) (k := k) (pr_nonneg' (Q v)) (hq v hvZ)
        linarith)
  rw [PD_eq hv, ← Finset.mul_prod_erase _ _ (mem_compl.2 hwZ), if_pos rfl,
    Finset.prod_congr rfl (fun v hv' => if_neg (Finset.ne_of_mem_erase hv')), prod_const,
    card_erase_of_mem (mem_compl.2 hwZ), card_O hv] at h
  exact h

/-! ## A role without prescribed arrows into `S` -/

lemma dep_D : Modal.Random.DependsOn (D d S ρ)
    (↑(PreSet d S ρ) ∪ ⋃ v ∈ (Zs S ρ)ᶜ, ↑(Kp S ρ v)) := by
  refine (dep_Pre.and (Modal.Random.DependsOn.forall_finset _ _ (fun v => ↑(Kp S ρ v))
    fun v _ => dep_ok v)).mono le_rfl

lemma notMem_PreSet_noS (hv : Valid S ρ k) {j : ι} (hc : d.cout j = false) {a : Fin n}
    (ha : a ∈ S) : (ρ j, a) ∉ PreSet d S ρ := by
  unfold PreSet
  simp only [mem_union, mem_product, mem_biUnion, mem_filter, mem_univ, true_and,
    mem_singleton, mem_image, Prod.mk.injEq, not_or, not_exists, not_and]
  refine ⟨⟨⟨fun h => absurd h (hv.2.2 j), fun j' _ h => absurd h (hv.2.2 j)⟩,
    fun j' hj' h _ => ?_⟩, fun p h1 h2 => hv.2.2 p.2 (h2 ▸ ha)⟩
  rw [← hv.2.1 h, hc] at hj'; exact Bool.false_ne_true hj'

/-- **A role with `cout = false` has no arrow into `S`**: probability `2^{-k}` given `D`. -/
lemma pr_noS (hv : Valid S ρ k) {j : ι} (hc : d.cout j = false) :
    pr (1 / 2) (fun x => D d S ρ x ∧ ∀ a ∈ S, x (ρ j, a) = false) =
      PD d n k * (1 / 2) ^ k := by
  have hdisj : Disjoint (↑(PreSet d S ρ) ∪ ⋃ v ∈ (Zs S ρ)ᶜ, (↑(Kp S ρ v) : Set _))
      (↑({ρ j} ×ˢ S) : Set (Fin n × Fin n)) := by
    rw [Set.disjoint_right]
    intro a ha
    simp only [coe_product, coe_singleton, Set.mem_prod, Set.mem_singleton_iff, mem_coe] at ha
    obtain ⟨a1, a2⟩ := a
    simp only at ha
    obtain ⟨rfl, ha2⟩ := ha
    simp only [Set.mem_union, mem_coe, Set.mem_iUnion, not_or, not_exists]
    refine ⟨notMem_PreSet_noS hv hc ha2, fun v hv' h => ?_⟩
    rcases Kp_cases h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact (mem_compl.1 hv') (h1 ▸ rho_mem_Zs j)
    · exact (mem_compl.1 hv') (h1 ▸ S_sub_Zs ha2)
  rw [pr_and dep_D (fun x y h => forall₂_congr fun a ha => by
    rw [h _ (mem_coe.2 (mem_product.2 ⟨mem_singleton_self _, ha⟩))]) hdisj, pr_D hv]
  rw [pr_congr (B := fun x : St n => ∀ i ∈ ({ρ j} ×ˢ S), x i = false) (fun x => by simp),
    pr_allFalse, card_product, card_singleton, one_mul, hv.1]
  norm_num

/-! ## The moments of `|E|` -/

lemma ok_inE_iff {v : Fin n} {x : St n} : ok d S ρ v x ∧ inE d S ρ v x ↔
    ¬ bulk S v x ∧ (d.e0like (ob ρ v x) ∧ d.forb (ob ρ v x) (ib ρ v x) = false) := by
  unfold ok inE
  constructor
  · rintro ⟨h | h, hb, he⟩
    · exact absurd h hb
    · exact ⟨hb, he, h⟩
  · rintro ⟨hb, he, h⟩
    exact ⟨Or.inr h, hb, he⟩

lemma pr_ok_inE (hv : Valid S ρ k) {v : Fin n} (hvZ : v ∉ Zs S ρ) :
    pr (1 / 2) (fun x => ok d S ρ v x ∧ inE d S ρ v x) = (1 / 2) ^ k * d.me := by
  rw [pr_congr (fun x => ok_inE_iff), me_eq]
  exact pr_pat_nb hv hvZ (fun o i => d.e0like o ∧ d.forb o i = false)

/-- **The factorial moments of `|E|`**: `P(D ∧ X ⊆ E) = P(D) (2^{-k} m_e/pok)^{|X|}`. -/
lemma pr_D_inE (hv : Valid S ρ k) (hk : 1 ≤ k) (X : Finset (Fin n)) (hX : X ⊆ (Zs S ρ)ᶜ) :
    pr (1 / 2) (fun x => D d S ρ x ∧ ∀ u ∈ X, inE d S ρ u x) =
      PD d n k * ((1 / 2) ^ k * d.me / pok d k) ^ X.card := by
  have h := pr_prod_ratio (d := d) hv hk (fun v x => ok d S ρ v x ∧ (v ∈ X → inE d S ρ v x))
    (fun _ => ∅) regOK_empty (fun v _ => by
      intro x y h
      have h1 : ∀ a ∈ (↑(Kp S ρ v) : Set _), x a = y a := fun a ha =>
        h a (by simp only [coe_union]; exact Or.inl ha)
      simp only
      rw [dep_ok v x y h1, dep_inE v x y h1])
  have e : ∀ v ∈ (Zs S ρ)ᶜ, pr (1 / 2) (fun x => ok d S ρ v x ∧ (v ∈ X → inE d S ρ v x)) /
      pok d k = if v ∈ X then (1 / 2) ^ k * d.me / pok d k else 1 := by
    intro v hv'
    have hpos := pok_pos (d := d) hk
    by_cases hvX : v ∈ X
    · rw [if_pos hvX, pr_congr (B := fun x => ok d S ρ v x ∧ inE d S ρ v x)
        (fun x => by simp [hvX]), pr_ok_inE hv (mem_compl.1 hv')]
    · rw [if_neg hvX, pr_congr (B := ok d S ρ v) (fun x => by simp [hvX]),
        pr_ok hv (mem_compl.1 hv'), div_self hpos.ne']
  rw [Finset.prod_congr rfl e, Finset.prod_ite, prod_const, prod_const_one, mul_one,
    Finset.filter_mem_eq_inter, inter_eq_right.2 hX] at h
  rw [← h]
  refine pr_congr fun x => ⟨fun h => ⟨h.1.1, fun v hv' => ⟨h.1.2 v hv', fun hvX => h.2 v hvX⟩⟩,
    fun h => ⟨⟨h.1, fun v hv' => (h.2 v hv').1⟩, fun u hu => (h.2 u (hX hu)).2 hu⟩⟩

end Modal.S223
