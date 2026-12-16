import Maths.Random.S064Gen
import Maths.Random.S073Inner

/-!
# S64, part 2: the configurations of Theorem 64

At `p = 1/2`. A configuration is `ω : Fin 3 → Finset (Fin n)` with `ω 0 = S` (the seed, `k`
points), `ω 1 = C` (its class, `c` points) and `ω 2 = {v}` (the anchor), pairwise disjoint
(`s062Cfg n (s064s k c)`). Write `T = S ∪ C`. The prescribed arrows are
`A ω = T × (S ∪ {v}) ∪ {(v, v)}` (the book's `F_ω`), with the values `s064val`: absent into `S`;
`u → v` is `b₁` (the arrow `s → y` of the frame) for `u ∈ S`, `b₂` (`c → y`) for `u ∈ C`, and the
loop at `v` is `ℓ` (the loop at `y`). The event `s064Good` is (h1)–(h6) of the book: the prescribed
arrows have their values, every point outside `T` sends an arrow into `S` (this includes `v`), and
every point sends an arrow into `C`.

* `s064_valid`: the data satisfy `S064Valid`;
* `s064_pr_good`: `Pr(G_ω) = 2^{-|A|} (1 - 2^{-k})^{n-k-c} (1 - 2^{-c})^n` (three independent
  pieces), and the lower bound `s064_hπ` in the form of `s064_present_half`;
* `s064_Λ`: `2^{|A ∩ A'|} ≤ (2^{|S ∩ S'| + 2})^{|U ∩ U'|}`, since `A ⊆ U × (S ∪ {v})`.
-/

namespace Modal.Random

open Finset Modal.S045

variable {n : ℕ}

/-! ## Definitions -/

/-- The sizes `(k, c, 1)`. -/
def s064s (k c : ℕ) : Fin 3 → ℕ := ![k, c, 1]

/-- The requirements of an outside point: an arrow into `S` and an arrow into `C`. -/
def s064rq : Fin 2 → Fin 3 × Bool := ![(0, true), (1, true)]

/-- The prescribed arrows `T × (S ∪ {v}) ∪ {(v, v)}`. -/
def s064A (ω : Fin 3 → Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (ω 0 ∪ ω 1) ×ˢ (ω 0 ∪ ω 2) ∪ ω 2 ×ˢ ω 2

/-- The prescribed values. -/
def s064val (b₁ b₂ ℓ : Bool) (ω : Fin 3 → Finset (Fin n)) (i : Fin n × Fin n) : Bool :=
  if i.2 ∈ ω 0 then false else if i.1 ∈ ω 0 then b₁ else if i.1 ∈ ω 1 then b₂ else ℓ

/-- The event `G_ω`: (h1)–(h6) of the book. -/
def s064Good (b₁ b₂ ℓ : Bool) (ω : Fin 3 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ s064A ω, x i = s064val b₁ b₂ ℓ ω i) ∧
    (∀ u, u ∉ ω 0 ∪ ω 1 → ∃ w ∈ ω 0, x (u, w) = true) ∧ ∀ u, ∃ w ∈ ω 1, x (u, w) = true

/-- The data for the generic second moment. -/
def s064D (n : ℕ) (b₁ b₂ ℓ : Bool) (k c : ℕ) : S062Data n 3 2 :=
  ⟨s064s k c, 0, s064rq, s064A, s064Good b₁ b₂ ℓ⟩

/-! ## Basic facts -/

lemma s064_rq_inj : Function.Injective s064rq := by decide

lemma s064_sum_s (k c : ℕ) : ∑ a, s064s k c a = k + c + 1 := by
  simp [s064s, Fin.sum_univ_three]

lemma s064_e0 (k c : ℕ) :
    s062e0 (1 - 1 / 2 : ℝ) (s064s k c) s064rq =
      (1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ c) := by
  simp only [s062e0, s064s, s064rq, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num

section Cfg

variable {k c : ℕ} {ω : Fin 3 → Finset (Fin n)}

lemma s064_cfg (hω : ω ∈ s062Cfg n (s064s k c)) :
    (ω 0).card = k ∧ (ω 1).card = c ∧ (ω 2).card = 1 ∧ Disjoint (ω 0) (ω 1) ∧
      Disjoint (ω 0) (ω 2) ∧ Disjoint (ω 1) (ω 2) := by
  obtain ⟨h1, h2⟩ := s062_mem_cfg.1 hω
  exact ⟨by simpa [s064s] using h1 0, by simpa [s064s] using h1 1, by simpa [s064s] using h1 2,
    h2 0 1 (by decide), h2 0 2 (by decide), h2 1 2 (by decide)⟩

lemma s064_U (ω : Fin 3 → Finset (Fin n)) : s062U ω = ω 0 ∪ ω 1 ∪ ω 2 := by
  ext u; simp [s062_mem_U, Fin.exists_fin_succ]

lemma s064_A_sub (ω : Fin 3 → Finset (Fin n)) : s064A ω ⊆ s062U ω ×ˢ s062U ω := by
  rw [s064_U]
  intro i hi
  simp only [s064A, mem_union, mem_product] at hi ⊢
  tauto

lemma s064_card_A (hω : ω ∈ s062Cfg n (s064s k c)) :
    (s064A ω).card = (k + c) * (k + 1) + 1 := by
  obtain ⟨h0, h1, h2, d01, d02, d12⟩ := s064_cfg hω
  have dT : Disjoint (ω 0 ∪ ω 1) (ω 2) := disjoint_union_left.2 ⟨d02, d12⟩
  have hd : Disjoint ((ω 0 ∪ ω 1) ×ˢ (ω 0 ∪ ω 2)) (ω 2 ×ˢ ω 2) :=
    disjoint_product.2 (Or.inl dT)
  rw [s064A, card_union_of_disjoint hd, card_product, card_product,
    card_union_of_disjoint d01, card_union_of_disjoint d02, h0, h1, h2]

lemma s064_valid (b₁ b₂ ℓ : Bool) : S064Valid (s064D n b₁ b₂ ℓ k c) where
  rq_inj := s064_rq_inj
  A_sub := s064_A_sub
  good_A := fun ω _ => ⟨s064val b₁ b₂ ℓ ω, fun x hx => hx.1⟩
  good_E := by
    intro ω hω x hx v hv
    rw [s064_U] at hv
    simp only [mem_union, not_or] at hv
    intro r
    fin_cases r
    · obtain ⟨w, hw, h⟩ := hx.2.1 v (by simp [hv.1.1, hv.1.2])
      exact ⟨(v, w), by simp [s062H, s064rq, s064D, hw], h⟩
    · obtain ⟨w, hw, h⟩ := hx.2.2 v
      exact ⟨(v, w), by simp [s062H, s064rq, s064D, hw], h⟩

end Cfg

/-! ## The probability of one configuration -/

lemma s064_pr_some (u : Fin n) (V : Finset (Fin n)) :
    pr (1 / 2 : ℝ) (fun x => ∃ w ∈ V, x (u, w) = true) = 1 - (1 / 2 : ℝ) ^ V.card := by
  have h := pr_add_not (p := (1 / 2 : ℝ)) (fun x => ∃ w ∈ V, x (u, w) = true)
  have h2 : pr (1 / 2 : ℝ) (fun x => ¬ ∃ w ∈ V, x (u, w) = true) = (1 / 2 : ℝ) ^ V.card := by
    rw [← s073_pr_N u V]
    exact pr_congr fun x => by simp [s200N]
  linarith

lemma s064_dep_some (u : Fin n) (V : Finset (Fin n)) :
    DependsOn (fun x : Fin n × Fin n → Bool => ∃ w ∈ V, x (u, w) = true)
      {i | i.1 = u ∧ i.2 ∈ V} := fun x y h => by
  constructor
  · rintro ⟨w, hw, hx⟩; exact ⟨w, hw, by rw [← h (u, w) ⟨rfl, hw⟩]; exact hx⟩
  · rintro ⟨w, hw, hx⟩; exact ⟨w, hw, by rw [h (u, w) ⟨rfl, hw⟩]; exact hx⟩

lemma s064_disj_rows (V : Finset (Fin n)) (u u' : Fin n) (h : u ≠ u') :
    Disjoint ({i : Fin n × Fin n | i.1 = u ∧ i.2 ∈ V}) {i | i.1 = u' ∧ i.2 ∈ V} :=
  Set.disjoint_left.2 fun _i h1 h2 => h (h1.1.symm.trans h2.1)

/-- Every point of `W` sends an arrow into `V`. -/
lemma s064_pr_all_some (W V : Finset (Fin n)) :
    pr (1 / 2 : ℝ) (fun x => ∀ u ∈ W, ∃ w ∈ V, x (u, w) = true) =
      (1 - (1 / 2 : ℝ) ^ V.card) ^ W.card := by
  rw [pr_forall_finset W (fun u x => ∃ w ∈ V, x (u, w) = true)
    (fun u => {i | i.1 = u ∧ i.2 ∈ V}) (fun u _ => s064_dep_some u V)
    (fun u _ u' _ h => s064_disj_rows V u u' h)]
  rw [Finset.prod_congr rfl fun u _ => s064_pr_some u V, Finset.prod_const]

section Pr

variable {k c : ℕ} {ω : Fin 3 → Finset (Fin n)}

/-- **The probability of `G_ω`.** -/
theorem s064_pr_good (b₁ b₂ ℓ : Bool) (hω : ω ∈ s062Cfg n (s064s k c)) :
    pr (1 / 2 : ℝ) (s064Good b₁ b₂ ℓ ω) =
      (1 / 2 : ℝ) ^ ((k + c) * (k + 1) + 1) * (1 - (1 / 2 : ℝ) ^ k) ^ (n - (k + c)) *
        (1 - (1 / 2 : ℝ) ^ c) ^ n := by
  classical
  obtain ⟨h0, h1, h2, d01, d02, d12⟩ := s064_cfg hω
  set T := ω 0 ∪ ω 1 with hT
  have e : ∀ x, s064Good b₁ b₂ ℓ ω x ↔ (∀ i ∈ s064A ω, x i = s064val b₁ b₂ ℓ ω i) ∧
      ((∀ u ∈ Tᶜ, ∃ w ∈ ω 0, x (u, w) = true) ∧
        ∀ u ∈ (univ : Finset (Fin n)), ∃ w ∈ ω 1, x (u, w) = true) := fun x => by
    simp only [s064Good, mem_compl, mem_univ, forall_const]
    exact Iff.rfl
  rw [pr_congr e]
  have dep1 : DependsOn (fun x : Fin n × Fin n → Bool =>
      ∀ i ∈ s064A ω, x i = s064val b₁ b₂ ℓ ω i) ↑(s064A ω) :=
    fun x y h => forall₂_congr fun i hi => by rw [h i hi]
  have dep2 := DependsOn.forall_finset Tᶜ (fun u x => ∃ w ∈ ω 0, x (u, w) = true)
    (fun u => {i | i.1 = u ∧ i.2 ∈ ω 0}) (fun u _ => s064_dep_some u (ω 0))
  have dep3 := DependsOn.forall_finset univ (fun u x => ∃ w ∈ ω 1, x (u, w) = true)
    (fun u => {i | i.1 = u ∧ i.2 ∈ ω 1}) (fun u _ => s064_dep_some u (ω 1))
  have hd23 : Disjoint (⋃ u ∈ Tᶜ, {i : Fin n × Fin n | i.1 = u ∧ i.2 ∈ ω 0})
      (⋃ u ∈ (univ : Finset (Fin n)), {i : Fin n × Fin n | i.1 = u ∧ i.2 ∈ ω 1}) := by
    refine Set.disjoint_left.2 fun i hi hi' => ?_
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hi hi'
    obtain ⟨_, _, _, hi⟩ := hi
    obtain ⟨_, _, _, hi'⟩ := hi'
    exact Finset.disjoint_left.1 d01 hi hi'
  have hd1 : Disjoint (↑(s064A ω) : Set (Fin n × Fin n))
      ((⋃ u ∈ Tᶜ, {i : Fin n × Fin n | i.1 = u ∧ i.2 ∈ ω 0}) ∪
        ⋃ u ∈ (univ : Finset (Fin n)), {i : Fin n × Fin n | i.1 = u ∧ i.2 ∈ ω 1}) := by
    refine Set.disjoint_left.2 fun i hi hi' => ?_
    simp only [Finset.mem_coe, s064A, mem_union, mem_product] at hi
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_compl] at hi'
    rcases hi' with ⟨u, hu, rfl, hw⟩ | ⟨u, -, rfl, hw⟩
    · rcases hi with ⟨h1', h2'⟩ | ⟨-, h2'⟩
      · exact hu (by rw [hT]; exact mem_union.2 h1')
      · exact Finset.disjoint_left.1 d02 hw h2'
    · rcases hi with ⟨-, h2' | h2'⟩ | ⟨-, h2'⟩
      · exact Finset.disjoint_left.1 d01 h2' hw
      · exact Finset.disjoint_left.1 d12 hw h2'
      · exact Finset.disjoint_left.1 d12 hw h2'
  rw [pr_and dep1 (dep2.and dep3) hd1, pr_and dep2 dep3 hd23, s064_pr_all_some,
    s064_pr_all_some, pr_allEq]
  rw [Finset.prod_congr rfl fun i _ => (by cases s064val b₁ b₂ ℓ ω i <;> norm_num [af] :
    af (1 / 2 : ℝ) (s064val b₁ b₂ ℓ ω i) = 1 / 2), Finset.prod_const, s064_card_A hω,
    card_compl, card_union_of_disjoint d01, h0, h1, card_univ, Fintype.card_fin]
  ring

/-- `ι = (1 - 2^{-c})^{k+c+1} (1 - 2^{-k})`. -/
noncomputable def s064ι (k c : ℕ) : ℝ := (1 - (1 / 2 : ℝ) ^ c) ^ (k + c + 1) * (1 - (1 / 2 : ℝ) ^ k)

/-- The lower bound of `s064_present_half` (here an equality). -/
theorem s064_hπ (b₁ b₂ ℓ : Bool) (hkcn : k + c + 1 ≤ n) (hω : ω ∈ s062Cfg n (s064s k c)) :
    (1 - 1 / 2 : ℝ) ^ ((k + c) * (k + 1) + 1) * s064ι k c *
        s062e0 (1 - 1 / 2) (s064s k c) s064rq ^ (n - ∑ a, s064s k c a) ≤
      pr (1 / 2 : ℝ) (s064Good b₁ b₂ ℓ ω) := by
  rw [s064_pr_good b₁ b₂ ℓ hω, s064_e0, s064_sum_s, s064ι]
  have e1 : n - (k + c) = (n - (k + c + 1)) + 1 := by omega
  have e2 : n = (n - (k + c + 1)) + (k + c + 1) := by omega
  set a := (1 - (1 / 2 : ℝ) ^ k)
  set b := (1 - (1 / 2 : ℝ) ^ c)
  apply le_of_eq
  rw [e1]
  conv_rhs => rw [e2]
  rw [mul_pow, pow_add, pow_add]
  norm_num
  ring

/-! ## The bound for `Λ` -/

/-- `|A ∩ A'| ≤ (|S ∩ S'| + 2) |U ∩ U'|`. -/
theorem s064_Λ {ω' : Fin 3 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s064s k c))
    (hω' : ω' ∈ s062Cfg n (s064s k c)) :
    (s064A ω ∩ s064A ω').card ≤ ((ω 0 ∩ ω' 0).card + 2) * (s062U ω ∩ s062U ω').card := by
  classical
  have h2 := (s064_cfg hω).2.2.1
  have h2' := (s064_cfg hω').2.2.1
  have hsub : s064A ω ∩ s064A ω' ⊆
      (s062U ω ∩ s062U ω') ×ˢ ((ω 0 ∩ ω' 0) ∪ ω 2 ∪ ω' 2) := by
    intro i hi
    have hA := (Finset.mem_inter.1 hi)
    have hU := s064_A_sub ω hA.1
    have hU' := s064_A_sub ω' hA.2
    simp only [mem_product] at hU hU'
    simp only [s064A, mem_union, mem_product] at hA
    simp only [mem_product, mem_inter, mem_union]
    refine ⟨⟨hU.1, hU'.1⟩, ?_⟩
    tauto
  calc (s064A ω ∩ s064A ω').card ≤ _ := card_le_card hsub
    _ = (s062U ω ∩ s062U ω').card * ((ω 0 ∩ ω' 0) ∪ ω 2 ∪ ω' 2).card := card_product _ _
    _ ≤ (s062U ω ∩ s062U ω').card * ((ω 0 ∩ ω' 0).card + 2) := by
        refine Nat.mul_le_mul_left _ ?_
        calc ((ω 0 ∩ ω' 0) ∪ ω 2 ∪ ω' 2).card ≤ ((ω 0 ∩ ω' 0) ∪ ω 2).card + (ω' 2).card :=
              card_union_le _ _
          _ ≤ (ω 0 ∩ ω' 0).card + (ω 2).card + (ω' 2).card := by
              have := card_union_le (ω 0 ∩ ω' 0) (ω 2); omega
          _ = _ := by rw [h2, h2']
    _ = _ := Nat.mul_comm _ _

end Pr

end Modal.Random
