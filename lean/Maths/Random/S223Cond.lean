import Maths.Random.S223Good

/-!
# S223: conditioning on the set `E`

`Eset x` is the set `E` of the outside points that are not bulk and `e₀`-like. Given `D_Z` and
`E = E₀`, the arrows from an outside point to `E₀` are fair coins, independent of the patterns
(the book's "fair coins" in (S3) and (S4)). Both events are products (`D_Eset_iff`), so the
conditioning is a comparison of two products (`pr_prod_le`), summed over `E₀` (`pr_part`).

* `pr_bulk_miss`: `P(D ∧ |E| ≥ m ∧ some bulk point misses E) ≤ P(D) N 2^{1-m}`;
* `pr_pat_E`: for a pattern `(o, i)` and an event `R E₀ v` on the arrows from `v` to `E₀` with
  probability at least `c_R` (for `1 ≤ |E₀| ≤ M`):
  `P(D ∧ 1 ≤ |E| ≤ M ∧ no bulk point with pattern (o, i) has R E v) ≤
   P(D) (1 - c_R 4^{-s}/2)^{N - M}`.
-/

set_option linter.unusedSectionVars false

namespace Modal.S223

open Modal.Random Modal.S236 Modal.S209 Modal.S207 Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : Dat ι} {n : ℕ}
variable {S : Finset (Fin n)} {ρ : ι → Fin n} {k : ℕ}

variable (d S ρ) in
/-- The set `E`. -/
noncomputable def Eset (x : St n) : Finset (Fin n) := by
  classical exact (Zs S ρ)ᶜ.filter fun v => inE d S ρ v x

lemma pr_le_one' (A : St n → Prop) : pr (1 / 2) A ≤ 1 := by
  have := pr_mono (p := (1 / 2 : ℝ)) half_pos' half_le_one' (A := A) (B := fun _ => True)
    (fun _ _ => trivial)
  rwa [pr_true] at this

lemma mem_Eset {x : St n} {v : Fin n} : v ∈ Eset d S ρ x ↔ v ∉ Zs S ρ ∧ inE d S ρ v x := by
  classical
  unfold Eset; simp

lemma Eset_sub (x : St n) : Eset d S ρ x ⊆ (Zs S ρ)ᶜ := fun _v h =>
  mem_compl.2 (mem_Eset.1 h).1

/-- The events `E = E₀` partition the space. -/
lemma pr_part (B : St n → Prop) (s : Finset (Finset (Fin n))) :
    ∑ E₀ ∈ s, pr (1 / 2) (fun x => B x ∧ Eset d S ρ x = E₀) ≤ pr (1 / 2) B := by
  classical
  unfold pr
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  have hw : 0 ≤ wt (1 / 2) x := wt_nonneg half_pos' half_le_one' x
  by_cases hB : B x
  · simp only [hB, true_and, if_true]
    rw [Finset.sum_ite_eq]
    split_ifs <;> linarith
  · simp [hB]

lemma D_Eset_iff {E₀ : Finset (Fin n)} (hE₀ : E₀ ⊆ (Zs S ρ)ᶜ) (x : St n) :
    (D d S ρ x ∧ Eset d S ρ x = E₀) ↔
      Pre d S ρ x ∧ ∀ v ∈ (Zs S ρ)ᶜ, ok d S ρ v x ∧ (v ∈ E₀ ↔ inE d S ρ v x) := by
  constructor
  · rintro ⟨⟨hP, hok⟩, rfl⟩
    exact ⟨hP, fun v hv => ⟨hok v hv, by rw [mem_Eset]; exact ⟨fun h => h.2,
      fun h => ⟨mem_compl.1 hv, h⟩⟩⟩⟩
  · rintro ⟨hP, h⟩
    refine ⟨⟨hP, fun v hv => (h v hv).1⟩, ?_⟩
    ext v
    rw [mem_Eset]
    constructor
    · rintro ⟨hv, hE⟩; exact ((h v (mem_compl.2 hv)).2).2 hE
    · intro hv
      have hv' := hE₀ hv
      exact ⟨mem_compl.1 hv', ((h v hv').2).1 hv⟩

lemma regOK_row {E₀ : Finset (Fin n)} (hE₀ : E₀ ⊆ (Zs S ρ)ᶜ) :
    RegOK S ρ (fun v => {v} ×ˢ E₀) :=
  Or.inr fun v _ a ha => by
    obtain ⟨h1, h2⟩ := mem_product.1 ha
    exact ⟨mem_singleton.1 h1, mem_compl.1 (hE₀ h2)⟩

lemma dep_G (E₀ : Finset (Fin n)) (v : Fin n) (K : Finset (Fin n × Fin n)) :
    Modal.Random.DependsOn (fun x => ok d S ρ v x ∧ (v ∈ E₀ ↔ inE d S ρ v x))
      ↑(Kp S ρ v ∪ K) := by
  intro x y h
  have h1 : ∀ a ∈ (↑(Kp S ρ v) : Set _), x a = y a := fun a ha =>
    h a (by simp only [coe_union]; exact Or.inl ha)
  simp only
  rw [dep_ok v x y h1, dep_inE v x y h1]

lemma disj_Kp_row {v : Fin n} (hvZ : v ∉ Zs S ρ) {E₀ : Finset (Fin n)}
    (hE₀ : E₀ ⊆ (Zs S ρ)ᶜ) : Disjoint (↑(Kp S ρ v) : Set (Fin n × Fin n)) ↑({v} ×ˢ E₀) := by
  rw [Finset.disjoint_coe, disjoint_left]
  intro a h1 h2
  obtain ⟨h3, h2⟩ := mem_product.1 h2
  rw [mem_singleton] at h3
  rcases Kp_cases h1 with ⟨-, h⟩ | ⟨-, h'⟩
  · exact mem_compl.1 (hE₀ h2) h
  · exact hvZ (h3 ▸ image_sub_Zs h')

lemma dep_row (v : Fin n) (E₀ : Finset (Fin n)) (R : Fin n → St n → Prop)
    (hR : Modal.Random.DependsOn (R v) ↑({v} ×ˢ E₀)) (K : Finset (Fin n × Fin n)) :
    Modal.Random.DependsOn (R v) ↑(K ∪ {v} ×ˢ E₀) :=
  hR.mono (by simp only [coe_union]; exact Set.subset_union_right)

lemma dep_miss (v : Fin n) (E₀ : Finset (Fin n)) :
    Modal.Random.DependsOn (fun x : St n => ∀ e ∈ E₀, x (v, e) = false) ↑({v} ×ˢ E₀) :=
  fun x y h => forall₂_congr fun e he => by
    rw [h _ (mem_coe.2 (mem_product.2 ⟨mem_singleton_self v, he⟩))]

lemma dep_sees (v : Fin n) (E₀ : Finset (Fin n)) :
    Modal.Random.DependsOn (fun x : St n => ∃ e ∈ E₀, x (v, e) = true) ↑({v} ×ˢ E₀) :=
  fun x y h => exists_congr fun e => and_congr_right fun he => by
    rw [h _ (mem_coe.2 (mem_product.2 ⟨mem_singleton_self v, he⟩))]

lemma pr_miss (v : Fin n) (E₀ : Finset (Fin n)) :
    pr (1 / 2) (fun x : St n => ∀ e ∈ E₀, x (v, e) = false) = (1 / 2) ^ E₀.card := by
  rw [pr_congr (B := fun x : St n => ∀ i ∈ ({v} ×ˢ E₀), x i = false) (fun x => by simp),
    pr_allFalse, card_product, card_singleton, one_mul]
  norm_num

lemma pr_sees (v : Fin n) (E₀ : Finset (Fin n)) :
    pr (1 / 2) (fun x : St n => ∃ e ∈ E₀, x (v, e) = true) = 1 - (1 / 2) ^ E₀.card := by
  have h := pr_add_not (p := (1 / 2 : ℝ)) (fun x : St n => ∃ e ∈ E₀, x (v, e) = true)
  rw [pr_congr (A := fun x : St n => ¬ ∃ e ∈ E₀, x (v, e) = true)
    (B := fun x : St n => ∀ e ∈ E₀, x (v, e) = false) (fun x => by simp), pr_miss] at h
  linarith

/-! ## Some bulk point misses `E` -/

/-- **Some bulk point misses `E`, while `|E| ≥ m`.** -/
lemma pr_bulk_miss (hv : Valid S ρ k) (hk : 1 ≤ k) (m : ℕ) :
    pr (1 / 2) (fun x => D d S ρ x ∧ m ≤ (Eset d S ρ x).card ∧
      ∃ w ∉ Zs S ρ, bulk S w x ∧ ∀ e ∈ Eset d S ρ x, x (w, e) = false) ≤
      PD d n k * (((n - (k + Fintype.card ι) : ℕ) : ℝ) * (2 * (1 / 2) ^ m)) := by
  classical
  set O := (Zs S ρ)ᶜ
  set 𝓔 := O.powerset.filter fun E₀ => m ≤ E₀.card
  have hsub := pr_mono (p := (1 / 2 : ℝ)) half_pos' half_le_one'
    (A := fun x => D d S ρ x ∧ m ≤ (Eset d S ρ x).card ∧
      ∃ w ∉ Zs S ρ, bulk S w x ∧ ∀ e ∈ Eset d S ρ x, x (w, e) = false)
    (B := fun x => ∃ w ∈ O, ∃ E₀ ∈ 𝓔, (D d S ρ x ∧ Eset d S ρ x = E₀) ∧
      bulk S w x ∧ ∀ e ∈ E₀, x (w, e) = false) (fun x ⟨hD, hm, w, hw, hb, hmiss⟩ =>
      ⟨w, mem_compl.2 hw, Eset d S ρ x, mem_filter.2 ⟨mem_powerset.2 (Eset_sub x), hm⟩,
        ⟨hD, rfl⟩, hb, hmiss⟩)
  refine hsub.trans ((pr_exists_le half_pos' half_le_one' _ _).trans ?_)
  have hO : O.card = n - (k + Fintype.card ι) := card_O hv
  have hfin : ∑ _w ∈ O, 2 * (1 / 2 : ℝ) ^ m * PD d n k =
      PD d n k * ((n - (k + Fintype.card ι) : ℕ) * (2 * (1 / 2) ^ m)) := by
    rw [sum_const, nsmul_eq_mul, hO]; ring
  refine le_trans ?_ hfin.le
  refine Finset.sum_le_sum fun w hw => (pr_exists_le half_pos' half_le_one' _ _).trans ?_
  have hterm : ∀ E₀ ∈ 𝓔, pr (1 / 2) (fun x => (D d S ρ x ∧ Eset d S ρ x = E₀) ∧
      bulk S w x ∧ ∀ e ∈ E₀, x (w, e) = false) ≤
      2 * (1 / 2) ^ m * pr (1 / 2) (fun x => D d S ρ x ∧ Eset d S ρ x = E₀) := by
    intro E₀ hE₀
    obtain ⟨hE₀O, hm⟩ := mem_filter.1 hE₀
    rw [mem_powerset] at hE₀O
    have eL : pr (1 / 2) (fun x => (D d S ρ x ∧ Eset d S ρ x = E₀) ∧
        bulk S w x ∧ ∀ e ∈ E₀, x (w, e) = false) =
        pr (1 / 2) (fun x => Pre d S ρ x ∧ ∀ v ∈ O, (ok d S ρ v x ∧
          (v ∈ E₀ ↔ inE d S ρ v x)) ∧ (v = w → bulk S v x ∧ ∀ e ∈ E₀, x (v, e) = false)) :=
      pr_congr fun x => by
        rw [D_Eset_iff hE₀O]
        constructor
        · rintro ⟨⟨hP, h⟩, hb, hmi⟩
          exact ⟨hP, fun v hv => ⟨h v hv, fun e => by subst e; exact ⟨hb, hmi⟩⟩⟩
        · rintro ⟨hP, h⟩
          exact ⟨⟨hP, fun v hv => (h v hv).1⟩, (h w hw).2 rfl⟩
    have eR : pr (1 / 2) (fun x => D d S ρ x ∧ Eset d S ρ x = E₀) =
        pr (1 / 2) (fun x => Pre d S ρ x ∧ ∀ v ∈ O, ok d S ρ v x ∧
          (v ∈ E₀ ↔ inE d S ρ v x)) := pr_congr (D_Eset_iff hE₀O)
    rw [eL, eR]
    have hc := pr_prod_le (d := d)
      (fun v x => (ok d S ρ v x ∧ (v ∈ E₀ ↔ inE d S ρ v x)) ∧
        (v = w → bulk S v x ∧ ∀ e ∈ E₀, x (v, e) = false))
      (fun v x => ok d S ρ v x ∧ (v ∈ E₀ ↔ inE d S ρ v x)) (fun v => {v} ×ˢ E₀)
      (fun _ => (∅ : Finset (Fin n × Fin n))) (regOK_row hE₀O) regOK_empty
      (fun v hvZ => by
        intro x y h
        have h1 : ∀ a ∈ (↑(Kp S ρ v) : Set _), x a = y a := fun a ha =>
          h a (by simp only [coe_union]; exact Or.inl ha)
        have h2 : ∀ a ∈ (↑({v} ×ˢ E₀) : Set _), x a = y a := fun a ha =>
          h a (by simp only [coe_union]; exact Or.inr ha)
        have := dep_G (d := d) (S := S) (ρ := ρ) E₀ v ∅ x y (by simpa using h1)
        simp only at this ⊢
        rw [this, dep_bulk v x y h1]
        exact and_congr_right fun _ => imp_congr_right fun _ => and_congr_right fun _ =>
          forall₂_congr fun e he => by rw [h2 _ (by simp [he])])
      (fun v _ => dep_G E₀ v _)
      (fun v => if v = w then 2 * (1 / 2) ^ E₀.card else 1) (fun v hvZ => by
        by_cases hvw : v = w
        · subst hvw
          rw [if_pos rfl]
          by_cases hvE : v ∈ E₀
          · have h1 := pr_mono (p := (1 / 2 : ℝ)) half_pos' half_le_one'
              (A := fun x => (ok d S ρ v x ∧ (v ∈ E₀ ↔ inE d S ρ v x)) ∧
                (v = v → bulk S v x ∧ ∀ e ∈ E₀, x (v, e) = false)) (B := fun _ => False)
              (fun x h => ((h.1.2.1 hvE).1 (h.2 rfl).1))
            rw [pr_false] at h1
            have := pr_nonneg' (fun x => ok d S ρ v x ∧ (v ∈ E₀ ↔ inE d S ρ v x))
            have : (0 : ℝ) ≤ (1 / 2) ^ E₀.card := by positivity
            nlinarith
          · have h1 := pr_mono (p := (1 / 2 : ℝ)) half_pos' half_le_one'
              (A := fun x => (ok d S ρ v x ∧ (v ∈ E₀ ↔ inE d S ρ v x)) ∧
                (v = v → bulk S v x ∧ ∀ e ∈ E₀, x (v, e) = false))
              (B := fun x => bulk S v x ∧ ∀ e ∈ E₀, x (v, e) = false) (fun x h => h.2 rfl)
            rw [pr_and (dep_bulk v) (dep_miss v E₀) (disj_Kp_row hvZ hE₀O), pr_bulk hv hvZ,
              pr_miss] at h1
            have h2 := pr_mono (p := (1 / 2 : ℝ)) half_pos' half_le_one'
              (A := bulk S v) (B := fun x => ok d S ρ v x ∧ (v ∈ E₀ ↔ inE d S ρ v x))
              (fun x hb => ⟨Or.inl hb, ⟨fun h => absurd h hvE, fun h => absurd hb h.1⟩⟩)
            rw [pr_bulk hv hvZ] at h2
            have h3 : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num)
              (by omega)
            have h4 : (0 : ℝ) ≤ (1 / 2) ^ E₀.card := by positivity
            nlinarith
        · rw [if_neg hvw, one_mul]
          exact (pr_congr (fun x => by simp [hvw])).le)
    rw [Finset.prod_ite_eq' O w (fun _ => 2 * (1 / 2) ^ E₀.card), if_pos hw] at hc
    have hE : (1 / 2 : ℝ) ^ E₀.card ≤ (1 / 2) ^ m := pow_le_pow_of_le_one (by norm_num)
      (by norm_num) hm
    have h0 := pr_nonneg' (fun x => Pre d S ρ x ∧ ∀ v ∈ O, ok d S ρ v x ∧
      (v ∈ E₀ ↔ inE d S ρ v x))
    refine hc.trans ?_
    nlinarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← pr_D hv]
  exact pr_part _ _

/-! ## Bulk points of a given pattern that see, or miss, `E` -/

lemma shareP_single (o i : ι → Bool) :
    shareP (fun o' i' => o' = o ∧ i' = i) = (1 / 4 : ℝ) ^ Fintype.card ι := by
  unfold shareP
  have : ((univ : Finset ((ι → Bool) × (ι → Bool))).filter
      fun π => π.1 = o ∧ π.2 = i) = {(o, i)} := by
    ext π; simp [Prod.ext_iff]
  rw [this, card_singleton, one_div_pow]; norm_num

lemma pr_bulk_pat (hv : Valid S ρ k) {v : Fin n} (hvZ : v ∉ Zs S ρ) (o i : ι → Bool) :
    pr (1 / 2) (fun x => bulk S v x ∧ ob ρ v x = o ∧ ib ρ v x = i) =
      (1 - (1 / 2) ^ k) * (1 / 4) ^ Fintype.card ι := by
  rw [← shareP_single o i]
  exact pr_pat_b hv hvZ (fun o' i' => o' = o ∧ i' = i)

/-- **No bulk point with the pattern `(o, i)` has the property `R E v`**, while
`1 ≤ |E| ≤ M`. -/
lemma pr_pat_E (hv : Valid S ρ k) (hk : 1 ≤ k) (M : ℕ) (o i : ι → Bool)
    (R : Finset (Fin n) → Fin n → St n → Prop)
    (hR : ∀ E₀ v, Modal.Random.DependsOn (R E₀ v) ↑({v} ×ˢ E₀)) {cR : ℝ} (hcR0 : 0 ≤ cR)
    (hcR : ∀ E₀ : Finset (Fin n), ∀ v, 1 ≤ E₀.card → E₀.card ≤ M → cR ≤ pr (1 / 2) (R E₀ v))
    (hc1 : cR * (1 / 4) ^ Fintype.card ι / 2 ≤ 1) :
    pr (1 / 2) (fun x => D d S ρ x ∧ 1 ≤ (Eset d S ρ x).card ∧ (Eset d S ρ x).card ≤ M ∧
      ¬ ∃ v ∉ Zs S ρ, bulk S v x ∧ ob ρ v x = o ∧ ib ρ v x = i ∧ R (Eset d S ρ x) v x) ≤
      PD d n k * (1 - cR * (1 / 4) ^ Fintype.card ι / 2) ^
        (n - (k + Fintype.card ι) - M) := by
  classical
  set O := (Zs S ρ)ᶜ
  set c : ℝ := cR * (1 / 4) ^ Fintype.card ι / 2 with hcdef
  have hc0 : 0 ≤ c := by positivity
  set 𝓔 := O.powerset.filter fun E₀ => 1 ≤ E₀.card ∧ E₀.card ≤ M
  have hsub := pr_mono (p := (1 / 2 : ℝ)) half_pos' half_le_one'
    (A := fun x => D d S ρ x ∧ 1 ≤ (Eset d S ρ x).card ∧ (Eset d S ρ x).card ≤ M ∧
      ¬ ∃ v ∉ Zs S ρ, bulk S v x ∧ ob ρ v x = o ∧ ib ρ v x = i ∧ R (Eset d S ρ x) v x)
    (B := fun x => ∃ E₀ ∈ 𝓔, (D d S ρ x ∧ Eset d S ρ x = E₀) ∧
      ¬ ∃ v ∉ Zs S ρ, bulk S v x ∧ ob ρ v x = o ∧ ib ρ v x = i ∧ R E₀ v x)
    (fun x ⟨hD, h1, h2, h3⟩ =>
      ⟨Eset d S ρ x, mem_filter.2 ⟨mem_powerset.2 (Eset_sub x), h1, h2⟩, ⟨hD, rfl⟩, h3⟩)
  refine hsub.trans ((pr_exists_le half_pos' half_le_one' _ _).trans ?_)
  have hterm : ∀ E₀ ∈ 𝓔, pr (1 / 2) (fun x => (D d S ρ x ∧ Eset d S ρ x = E₀) ∧
      ¬ ∃ v ∉ Zs S ρ, bulk S v x ∧ ob ρ v x = o ∧ ib ρ v x = i ∧ R E₀ v x) ≤
      (1 - c) ^ (n - (k + Fintype.card ι) - M) *
        pr (1 / 2) (fun x => D d S ρ x ∧ Eset d S ρ x = E₀) := by
    intro E₀ hE₀
    obtain ⟨hE₀O, h1, h2⟩ := mem_filter.1 hE₀
    rw [mem_powerset] at hE₀O
    set B : Fin n → St n → Prop := fun v x => bulk S v x ∧ ob ρ v x = o ∧ ib ρ v x = i ∧
      R E₀ v x with hB
    have eL : pr (1 / 2) (fun x => (D d S ρ x ∧ Eset d S ρ x = E₀) ∧
        ¬ ∃ v ∉ Zs S ρ, bulk S v x ∧ ob ρ v x = o ∧ ib ρ v x = i ∧ R E₀ v x) =
        pr (1 / 2) (fun x => Pre d S ρ x ∧ ∀ v ∈ O, (ok d S ρ v x ∧
          (v ∈ E₀ ↔ inE d S ρ v x)) ∧ ¬ B v x) :=
      pr_congr fun x => by
        rw [D_Eset_iff hE₀O]
        constructor
        · rintro ⟨⟨hP, h⟩, hn⟩
          exact ⟨hP, fun v hv' => ⟨h v hv', fun hb => hn ⟨v, mem_compl.1 hv', hb⟩⟩⟩
        · rintro ⟨hP, h⟩
          exact ⟨⟨hP, fun v hv' => (h v hv').1⟩, fun ⟨v, hv', hb⟩ =>
            (h v (mem_compl.2 hv')).2 hb⟩
    have eR : pr (1 / 2) (fun x => D d S ρ x ∧ Eset d S ρ x = E₀) =
        pr (1 / 2) (fun x => Pre d S ρ x ∧ ∀ v ∈ O, ok d S ρ v x ∧
          (v ∈ E₀ ↔ inE d S ρ v x)) := pr_congr (D_Eset_iff hE₀O)
    rw [eL, eR]
    have hdepB : ∀ v ∉ Zs S ρ, Modal.Random.DependsOn (B v) ↑(Kp S ρ v ∪ {v} ×ˢ E₀) := by
      intro v hvZ x y h
      have h1 : ∀ a ∈ (↑(Kp S ρ v) : Set _), x a = y a := fun a ha =>
        h a (by simp only [coe_union]; exact Or.inl ha)
      have h2 : ∀ a ∈ (↑({v} ×ˢ E₀) : Set _), x a = y a := fun a ha =>
        h a (by simp only [coe_union]; exact Or.inr ha)
      simp only [hB]
      rw [dep_bulk v x y h1, ob_eq h1, ib_eq h1, hR E₀ v x y h2]
    have hc := pr_prod_le (d := d)
      (fun v x => (ok d S ρ v x ∧ (v ∈ E₀ ↔ inE d S ρ v x)) ∧ ¬ B v x)
      (fun v x => ok d S ρ v x ∧ (v ∈ E₀ ↔ inE d S ρ v x)) (fun v => {v} ×ˢ E₀)
      (fun _ => (∅ : Finset (Fin n × Fin n))) (regOK_row hE₀O) regOK_empty
      (fun v hvZ => by
        intro x y h
        have := dep_G (d := d) (S := S) (ρ := ρ) E₀ v ({v} ×ˢ E₀) x y h
        simp only at this ⊢
        rw [this, hdepB v hvZ x y h])
      (fun v _ => dep_G E₀ v _)
      (fun v => if v ∈ E₀ then 1 else 1 - c) (fun v hvZ => by
        by_cases hvE : v ∈ E₀
        · rw [if_pos hvE, one_mul]
          exact pr_mono half_pos' half_le_one' fun x h => h.1
        · rw [if_neg hvE]
          have hBG : ∀ x, B v x → ok d S ρ v x ∧ (v ∈ E₀ ↔ inE d S ρ v x) := fun x hb =>
            ⟨Or.inl hb.1, ⟨fun h => absurd h hvE, fun h => absurd hb.1 h.1⟩⟩
          have hsplit := pr_split (B v) (fun x => ok d S ρ v x ∧ (v ∈ E₀ ↔ inE d S ρ v x))
          rw [pr_congr (A := fun x => B v x ∧ (ok d S ρ v x ∧ (v ∈ E₀ ↔ inE d S ρ v x)))
            (B := B v) (fun x => ⟨fun h => h.1, fun h => ⟨h, hBG x h⟩⟩)] at hsplit
          rw [pr_congr (A := fun x => (ok d S ρ v x ∧ (v ∈ E₀ ↔ inE d S ρ v x)) ∧ ¬ B v x)
            (B := fun x => ¬ B v x ∧ (ok d S ρ v x ∧ (v ∈ E₀ ↔ inE d S ρ v x)))
            (fun x => and_comm)]
          have hPB : c ≤ pr (1 / 2) (B v) := by
            have hR' := hcR E₀ v h1 h2
            have e : pr (1 / 2) (B v) = (1 - (1 / 2) ^ k) * (1 / 4) ^ Fintype.card ι *
                pr (1 / 2) (R E₀ v) := by
              rw [← pr_bulk_pat hv hvZ o i]
              refine (pr_congr (fun x => by simp only [hB]; tauto)).trans
                (pr_and (A := fun x => bulk S v x ∧ ob ρ v x = o ∧ ib ρ v x = i)
                  (dep_pat v (fun b o' i' => b ∧ o' = o ∧ i' = i)) (hR E₀ v)
                  (disj_Kp_row hvZ hE₀O))
            rw [e, hcdef]
            have h3 : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num)
              (by omega)
            have h4 : (0 : ℝ) ≤ (1 / 4) ^ Fintype.card ι := by positivity
            have hP0 := pr_nonneg' (R E₀ v)
            have hA : cR * (1 / 4) ^ Fintype.card ι ≤ pr (1 / 2) (R E₀ v) *
                (1 / 4) ^ Fintype.card ι := mul_le_mul_of_nonneg_right hR' h4
            have hB' : (1 / 2) * (pr (1 / 2) (R E₀ v) * (1 / 4) ^ Fintype.card ι) ≤
                (1 - (1 / 2) ^ k) * (pr (1 / 2) (R E₀ v) * (1 / 4) ^ Fintype.card ι) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            have e2 : (1 - (1 / 2 : ℝ) ^ k) * (1 / 4) ^ Fintype.card ι * pr (1 / 2) (R E₀ v) =
                (1 - (1 / 2) ^ k) * (pr (1 / 2) (R E₀ v) * (1 / 4) ^ Fintype.card ι) := by ring
            rw [e2]
            linarith
          have hG1 : pr (1 / 2) (fun x => ok d S ρ v x ∧ (v ∈ E₀ ↔ inE d S ρ v x)) ≤ 1 :=
            pr_le_one' _
          have hG0 := pr_nonneg' (fun x => ok d S ρ v x ∧ (v ∈ E₀ ↔ inE d S ρ v x))
          nlinarith)
    refine hc.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pr_nonneg' _)
    rw [Finset.prod_ite, prod_const_one, one_mul, prod_const]
    have hc1' : 1 - c ≤ 1 := by linarith
    have hc0' : 0 ≤ 1 - c := by rw [hcdef]; linarith
    refine pow_le_pow_of_le_one hc0' hc1' ?_
    have hcard : (O.filter fun v => v ∉ E₀).card = O.card - E₀.card := by
      rw [Finset.filter_not, Finset.filter_mem_eq_inter, inter_eq_right.2 hE₀O,
        card_sdiff_of_subset hE₀O]
    rw [hcard, card_O hv]
    omega
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by
    have : 0 ≤ 1 - c := by rw [hcdef]; linarith
    positivity) |>.trans (le_of_eq (mul_comm _ _))
  rw [← pr_D hv]
  exact pr_part _ _

end Modal.S223
