import Maths.Random.S223Event

/-!
# S223: pattern probabilities, `P(D_Z)`, and the product formula as a ratio

For a valid configuration (`|S| = k`, `ρ` injective avoiding `S`) and an outside point `v`:

* `pr_pat_nb`, `pr_pat_b`: `P(¬bulk ∧ F(ob, ib)) = 2^{-k} #F / 4^s` and
  `P(bulk ∧ F(ob, ib)) = (1 - 2^{-k}) #F / 4^s`;
* `pr_ok`: `P(ok v) = 1 - 2^{-k} λ` (`pok`);
* `card_Zs`: `|Z| = k + s`; `pr_D`: `P(D_Z) = 2^{-|PreSet|} pok^{n-k-s}` (`PD`);
* `pr_prod_ratio`: `P(Pre ∧ ∀ v ∈ O, F v) = P(D) ∏_{v ∈ O} P(F v)/pok`;
* `pr_coin`: an arrow outside the support of an event is a fair coin independent of it.
-/

set_option linter.unusedSectionVars false

namespace Modal.S223

open Modal.Random Modal.S236 Modal.S209 Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : Dat ι} {n : ℕ}
variable {S : Finset (Fin n)} {ρ : ι → Fin n} {k : ℕ}

lemma half_pos' : (0 : ℝ) ≤ 1 / 2 := by norm_num
lemma half_le_one' : (1 / 2 : ℝ) ≤ 1 := by norm_num

/-- `P(A ∧ B) + P(¬A ∧ B) = P(B)`. -/
lemma pr_split {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (A B : (ι' → Bool) → Prop) :
    pr (1 / 2) (fun x => A x ∧ B x) + pr (1 / 2) (fun x => ¬ A x ∧ B x) = pr (1 / 2) B := by
  classical
  unfold pr
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hA : A x <;> by_cases hB : B x <;> simp [hA, hB]

/-- The arrows from and to the roles. -/
def roleArr (ρ : ι → Fin n) (v : Fin n) : ι ⊕ ι → Fin n × Fin n
  | Sum.inl j => (v, ρ j)
  | Sum.inr j => (ρ j, v)

lemma roleArr_inj (hv : Valid S ρ k) {v : Fin n} (hvZ : v ∉ Zs S ρ) :
    Function.Injective (roleArr ρ v) := by
  have hv' := notMem_Zs.1 hvZ
  rintro (a | a) (b | b) h <;> simp only [roleArr, Prod.mk.injEq] at h
  · rw [hv.2.1 h.2]
  · exact absurd h.1.symm (hv'.2 b)
  · exact absurd h.1 (hv'.2 a)
  · rw [hv.2.1 h.1]

/-- The number of patterns with `F`, through `ι ⊕ ι`. -/
lemma card_sum_filter (F : (ι → Bool) → (ι → Bool) → Prop) [∀ a b, Decidable (F a b)] :
    ((univ : Finset (ι ⊕ ι → Bool)).filter
        fun y => F (fun j => y (Sum.inl j)) (fun j => y (Sum.inr j))).card =
      ((univ : Finset ((ι → Bool) × (ι → Bool))).filter fun π => F π.1 π.2).card :=
  Finset.card_equiv (Equiv.sumArrowEquivProdArrow ι ι Bool) fun y => by
    simp only [mem_filter, mem_univ, true_and]; exact Iff.rfl

/-- The number of patterns with `F`, over `4^s`. -/
noncomputable def shareP (F : (ι → Bool) → (ι → Bool) → Prop) [∀ a b, Decidable (F a b)] : ℝ :=
  ((univ : Finset ((ι → Bool) × (ι → Bool))).filter fun π => F π.1 π.2).card /
    4 ^ Fintype.card ι

lemma shareP_nonneg (F : (ι → Bool) → (ι → Bool) → Prop) [∀ a b, Decidable (F a b)] :
    0 ≤ shareP F := by unfold shareP; positivity

lemma shareP_le_one (F : (ι → Bool) → (ι → Bool) → Prop) [∀ a b, Decidable (F a b)] :
    shareP F ≤ 1 := by
  unfold shareP
  rw [div_le_one (by positivity)]
  have h := Finset.card_filter_le (univ : Finset ((ι → Bool) × (ι → Bool)))
    fun π => F π.1 π.2
  have hc : (univ : Finset ((ι → Bool) × (ι → Bool))).card = 4 ^ Fintype.card ι := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, ← mul_pow]
    norm_num
  rw [hc] at h
  exact_mod_cast h

lemma shareP_ge (F : (ι → Bool) → (ι → Bool) → Prop) [∀ a b, Decidable (F a b)]
    (h : ∃ o i, F o i) : (1 / 4 : ℝ) ^ Fintype.card ι ≤ shareP F := by
  obtain ⟨o, i, h⟩ := h
  unfold shareP
  have : 1 ≤ ((univ : Finset ((ι → Bool) × (ι → Bool))).filter fun π => F π.1 π.2).card :=
    Finset.card_pos.2 ⟨(o, i), by simpa using h⟩
  rw [one_div_pow]
  exact div_le_div_of_nonneg_right (by exact_mod_cast this) (by positivity)

/-- The law of the arrows between `v` and the roles. -/
lemma pr_roles (hv : Valid S ρ k) {v : Fin n} (hvZ : v ∉ Zs S ρ)
    (F : (ι → Bool) → (ι → Bool) → Prop) [∀ a b, Decidable (F a b)] :
    pr (1 / 2) (fun x : St n => F (ob ρ v x) (ib ρ v x)) = shareP F := by
  classical
  have h := pr_comp (n := n) (roleArr ρ v) (roleArr_inj hv hvZ)
    (fun y => F (fun j => y (Sum.inl j)) (fun j => y (Sum.inr j)))
  simp only [roleArr] at h
  rw [show (fun x : St n => F (ob ρ v x) (ib ρ v x)) =
    fun x => F (fun j => x (v, ρ j)) (fun j => x (ρ j, v)) from rfl, h, card_sum_filter,
    shareP, Fintype.card_sum]
  have e : ((1 : ℝ) / 2) ^ (Fintype.card ι + Fintype.card ι) = (4 ^ Fintype.card ι)⁻¹ := by
    rw [← two_mul, pow_mul, ← inv_pow]; norm_num
  rw [e, div_eq_mul_inv]

lemma dep_noS (v : Fin n) :
    Modal.Random.DependsOn (fun x : St n => ∀ a ∈ S, x (v, a) = false) ↑({v} ×ˢ S) :=
  fun x y h => forall₂_congr fun a ha => by
    rw [h (v, a) (mem_coe.2 (mem_product.2 ⟨mem_singleton_self v, ha⟩))]

lemma dep_roles (v : Fin n) (F : (ι → Bool) → (ι → Bool) → Prop) :
    Modal.Random.DependsOn (fun x : St n => F (ob ρ v x) (ib ρ v x))
      (Set.range (roleArr ρ v)) := fun x y h => by
  have h1 : ob ρ v x = ob ρ v y := funext fun j => h _ ⟨Sum.inl j, rfl⟩
  have h2 : ib ρ v x = ib ρ v y := funext fun j => h _ ⟨Sum.inr j, rfl⟩
  simp only [h1, h2]

lemma disj_noS_roles (hv : Valid S ρ k) {v : Fin n} (hvZ : v ∉ Zs S ρ) :
    Disjoint (↑({v} ×ˢ S) : Set (Fin n × Fin n)) (Set.range (roleArr ρ v)) := by
  rw [Set.disjoint_left]
  rintro a ha ⟨c, rfl⟩
  simp only [coe_product, coe_singleton, Set.mem_prod, Set.mem_singleton_iff, mem_coe] at ha
  have hv' := notMem_Zs.1 hvZ
  cases c with
  | inl j => exact hv.2.2 j ha.2
  | inr j => exact hv'.2 j ha.1

lemma not_bulk_iff {v : Fin n} {x : St n} : ¬ bulk S v x ↔ ∀ a ∈ S, x (v, a) = false := by
  simp [bulk]

/-- `P(¬bulk ∧ F) = 2^{-k} #F/4^s`. -/
lemma pr_pat_nb (hv : Valid S ρ k) {v : Fin n} (hvZ : v ∉ Zs S ρ)
    (F : (ι → Bool) → (ι → Bool) → Prop) [∀ a b, Decidable (F a b)] :
    pr (1 / 2) (fun x => ¬ bulk S v x ∧ F (ob ρ v x) (ib ρ v x)) = (1 / 2) ^ k * shareP F := by
  rw [pr_congr (B := fun x => (∀ a ∈ S, x (v, a) = false) ∧ F (ob ρ v x) (ib ρ v x))
    (fun x => by rw [not_bulk_iff]), pr_and (dep_noS v) (dep_roles v F) (disj_noS_roles hv hvZ),
    pr_roles hv hvZ]
  congr 1
  rw [pr_congr (B := fun x : St n => ∀ i ∈ ({v} ×ˢ S), x i = false) (fun x => by simp),
    pr_allFalse, card_product, card_singleton, one_mul, hv.1]
  norm_num

/-- `P(bulk ∧ F) = (1 - 2^{-k}) #F/4^s`. -/
lemma pr_pat_b (hv : Valid S ρ k) {v : Fin n} (hvZ : v ∉ Zs S ρ)
    (F : (ι → Bool) → (ι → Bool) → Prop) [∀ a b, Decidable (F a b)] :
    pr (1 / 2) (fun x => bulk S v x ∧ F (ob ρ v x) (ib ρ v x)) =
      (1 - (1 / 2) ^ k) * shareP F := by
  have h := pr_split (bulk S v) (fun x => F (ob ρ v x) (ib ρ v x))
  rw [pr_pat_nb hv hvZ, pr_roles hv hvZ] at h
  linarith

lemma pr_bulk (hv : Valid S ρ k) {v : Fin n} (hvZ : v ∉ Zs S ρ) :
    pr (1 / 2) (bulk S v) = 1 - (1 / 2) ^ k := by
  have h := pr_pat_b hv hvZ (fun _ _ => True)
  have h1 : shareP (ι := ι) (fun _ _ => True) = 1 := by
    unfold shareP
    rw [Finset.filter_true_of_mem (fun _ _ => trivial), card_univ, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_bool,
      ← mul_pow]
    norm_num
  rw [h1, mul_one] at h
  rw [← h]; exact pr_congr fun x => by simp

lemma pr_nbulk (hv : Valid S ρ k) {v : Fin n} (hvZ : v ∉ Zs S ρ) :
    pr (1 / 2) (fun x => ¬ bulk S v x) = (1 / 2) ^ k := by
  have := pr_add_not (p := (1 / 2 : ℝ)) (bulk S v)
  rw [pr_bulk hv hvZ] at this; linarith

/-- `q₀ = 2^{-k} λ`, `pok = 1 - q₀`. -/
noncomputable def pok (d : Dat ι) (k : ℕ) : ℝ := 1 - (1 / 2) ^ k * d.lam

lemma lam_eq : d.lam = shareP (fun o i => d.forb o i = true) := by
  unfold Dat.lam Dat.nForb shareP; rfl

lemma me_eq : d.me = shareP (fun o i => d.e0like o ∧ d.forb o i = false) := by
  unfold Dat.me Dat.nE shareP; rfl

lemma lam_nonneg : 0 ≤ d.lam := by rw [lam_eq]; exact shareP_nonneg _
lemma lam_le_one : d.lam ≤ 1 := by rw [lam_eq]; exact shareP_le_one _
lemma me_nonneg : 0 ≤ d.me := by rw [me_eq]; exact shareP_nonneg _

lemma pok_ge (hk : 1 ≤ k) : 1 / 2 ≤ pok d k := by
  unfold pok
  have h1 : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  have h2 := lam_le_one (d := d)
  have h3 := lam_nonneg (d := d)
  have h4 : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
  nlinarith

lemma pok_pos (hk : 1 ≤ k) : 0 < pok d k := lt_of_lt_of_le (by norm_num) (pok_ge hk)

lemma pok_le_one : pok d k ≤ 1 := by
  unfold pok
  have := lam_nonneg (d := d)
  have : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
  nlinarith

lemma not_ok_iff {v : Fin n} {x : St n} :
    ¬ ok d S ρ v x ↔ ¬ bulk S v x ∧ d.forb (ob ρ v x) (ib ρ v x) = true := by
  unfold ok; simp

/-- `P(ok v) = 1 - 2^{-k} λ`. -/
lemma pr_ok (hv : Valid S ρ k) {v : Fin n} (hvZ : v ∉ Zs S ρ) :
    pr (1 / 2) (ok d S ρ v) = pok d k := by
  have h := pr_add_not (p := (1 / 2 : ℝ)) (ok d S ρ v)
  rw [pr_congr (fun x => not_ok_iff), pr_pat_nb hv hvZ (fun o i => d.forb o i = true),
    ← lam_eq] at h
  unfold pok; linarith

/-- `|Z| = k + s`. -/
lemma card_Zs (hv : Valid S ρ k) : (Zs S ρ).card = k + Fintype.card ι := by
  unfold Zs
  rw [card_union_of_disjoint, card_image_of_injective _ hv.2.1, hv.1, card_univ]
  rw [disjoint_left]; intro a ha hb
  obtain ⟨j, -, rfl⟩ := mem_image.1 hb
  exact hv.2.2 j ha

lemma card_O (hv : Valid S ρ k) : (Zs S ρ)ᶜ.card = n - (k + Fintype.card ι) := by
  rw [card_compl, Fintype.card_fin, card_Zs hv]

/-- `|PreSet|`. -/
def aPre (d : Dat ι) (k : ℕ) : ℕ := k ^ 2 +
    k * ((univ.filter fun j => d.cin j = true).card +
      (univ.filter fun j => d.cout j = true).card) + Fintype.card ι ^ 2

/-- `P(D_Z)`, the same for every configuration. -/
noncomputable def PD (d : Dat ι) (n k : ℕ) : ℝ :=
  (1 / 2) ^ aPre d k * pok d k ^ (n - (k + Fintype.card ι))

lemma pr_D (hv : Valid S ρ k) : pr (1 / 2) (D d S ρ) = PD d n k := by
  have h := pr_prod (d := d) (S := S) (ρ := ρ) (fun v => ok d S ρ v) (fun _ => ∅) regOK_empty
    (fun v _ => by simpa using dep_ok v)
  unfold D
  rw [h, pr_Pre, card_PreSet hv, Finset.prod_congr rfl fun v hv' => pr_ok hv (mem_compl.1 hv'),
    prod_const, card_O hv]
  rfl

/-- **The product formula as a ratio to `P(D)`.** -/
lemma pr_prod_ratio (hv : Valid S ρ k) (hk : 1 ≤ k) (F : Fin n → St n → Prop)
    (Kx : Fin n → Finset (Fin n × Fin n)) (hK : RegOK S ρ Kx)
    (hF : ∀ v ∉ Zs S ρ, Modal.Random.DependsOn (F v) ↑(Kp S ρ v ∪ Kx v)) :
    pr (1 / 2) (fun x => Pre d S ρ x ∧ ∀ v ∈ (Zs S ρ)ᶜ, F v x) =
      PD d n k * ∏ v ∈ (Zs S ρ)ᶜ, (pr (1 / 2) (F v) / pok d k) := by
  rw [pr_prod F Kx hK hF, ← pr_D hv]
  have h := pr_prod (d := d) (S := S) (ρ := ρ) (fun v => ok d S ρ v) (fun _ => ∅) regOK_empty
    (fun v _ => by simpa using dep_ok v)
  unfold D
  rw [h, Finset.prod_congr rfl fun v hv' => pr_ok hv (mem_compl.1 hv'), prod_div_distrib,
    prod_const]
  have := pok_pos (d := d) hk
  field_simp

/-- A bound for the product: every factor at most `c`. -/
lemma prod_le_pow {s : Finset (Fin n)} {f : Fin n → ℝ} {c : ℝ} (h0 : ∀ v ∈ s, 0 ≤ f v)
    (h : ∀ v ∈ s, f v ≤ c) : ∏ v ∈ s, f v ≤ c ^ s.card := by
  rw [← prod_const]
  exact Finset.prod_le_prod₀ h0 h

/-- **A coin.** An arrow outside the support of an event is a fair coin independent of it. -/
lemma pr_coin {A : St n → Prop} {K : Set (Fin n × Fin n)} (hA : Modal.Random.DependsOn A K)
    {a : Fin n × Fin n} (ha : a ∉ K) :
    pr (1 / 2) (fun x => A x ∧ x a = true) = pr (1 / 2) A / 2 := by
  have h := pr_and (p := (1 / 2 : ℝ)) hA (K' := {a}) (B := fun x => x a = true)
    (fun x y h => by simp only; rw [h a (Set.mem_singleton a)])
    (Set.disjoint_singleton_right.2 ha)
  rw [h, pr_congr (A := fun x : St n => x a = true)
    (B := fun x : St n => ∀ b ∈ ({a} : Finset _), x b = true) (fun x => by simp),
    pr_allTrue, card_singleton]
  ring

lemma pr_nonneg' (A : St n → Prop) : 0 ≤ pr (1 / 2) A := pr_nonneg half_pos' half_le_one' A

end Modal.S223
