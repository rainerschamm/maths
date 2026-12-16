import Maths.Random.S200W2

/-!
# S73, part 1: the configurations of Theorem 73 and their rows

At `p = 1/2`. A configuration is `ω = (S, D, v)`: a `k`-set `S`, a set `D` disjoint from `S`
(the class `Z(S) \ S`, the book's `C ∪ {v}`) and an anchor `v ∈ D`. Write `R = S ∪ D` (the
book's `T⁺`) and `J = S ∪ {v}` (the book's `S⁺`). The event `s073Q b ℓ S D v` says:

* every `u ∈ R` has the prescribed arrows to `J`: none into `S`, and `u → v` is `b` for
  `u ∈ S`, `ℓ` for `u = v` and absent for `u ∈ D \ {v}` (`s073Pat`);
* every `u ∉ R` sends an arrow into `S`.

So `s073Q` is (h1)–(h3) of the book; (h4) is moved into the failure event (`s073Fail`). It is a
conjunction over the rows, and
`Pr(Q) = (2^{-(k+1)})^{|R|} (1 - 2^{-k})^{n - |R|}` (`s073_pr_Q`).

Pair bounds, all row by row:
* `s073_pr_QQ_le`: `Pr(Q_ω ∧ Q_ω') ≤ Pr(Q_ω) Pr(Q_ω') (2^{|J ∩ J'|})^{|R ∩ R'|}
  ((1-2^{-k})^{-1})^{|R| + |R'|} (1 + 4·2^{-|S ∪ S'|})^n`;
* `s073_pr_QP_le`: with the pattern of a second configuration on the rows of `T' = S' ∪ {v'}`
  only (`s073PatRows`), `Pr ≤ Pr(Q_ω) ∏_{u ∈ T'} φ(u)`, `φ = 2^{-|T' \ J|}` on `R`, `θ` outside;
* `s073_pr_QG_le`: the event `G` (no point outside `T'` that sends no arrow into `S'` sends one
  to `v'`) when `T' = J`, `v' ∈ S`: factor `(1 - 2^{-(k+1)})^{n - |R|}`;
* `s073_pr_Q_fail`: the failure event is independent of `Q`.
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-! ## Definitions -/

/-- The prescribed value of the arrow `u → a` (`a ∈ S ∪ {v}`). -/
def s073val (b ℓ : Bool) (S : Finset (Fin n)) (v u a : Fin n) : Bool :=
  if a = v then (if u ∈ S then b else if u = v then ℓ else false) else false

/-- The row pattern of `u` on the columns `insert v S`. -/
def s073Pat (b ℓ : Bool) (S : Finset (Fin n)) (v u : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ a ∈ insert v S, x (u, a) = s073val b ℓ S v u a

/-- The row event of `u`. -/
def s073Row (b ℓ : Bool) (S D : Finset (Fin n)) (v u : Fin n) (x : Fin n × Fin n → Bool) :
    Prop :=
  (u ∈ S ∪ D → s073Pat b ℓ S v u x) ∧ (u ∉ S ∪ D → ¬ s200N u S x)

/-- The event `Q_ω`: (h1)–(h3) of the book. -/
def s073Q (b ℓ : Bool) (S D : Finset (Fin n)) (v : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ u, s073Row b ℓ S D v u x

/-- The pattern of `(S', v')` on the rows of `T' = insert v' S'`. -/
def s073PatRows (b ℓ : Bool) (S : Finset (Fin n)) (v : Fin n) (x : Fin n × Fin n → Bool) :
    Prop :=
  ∀ u ∈ insert v S, s073Pat b ℓ S v u x

/-- No point outside `insert v S` that sends no arrow into `S` sends an arrow to `v`. -/
def s073G (S : Finset (Fin n)) (v : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ u, u ∉ insert v S → s200N u S x → x (u, v) = false

/-- The single-row weight. -/
noncomputable def s073w (k : ℕ) (R : Finset (Fin n)) (u : Fin n) : ℝ :=
  if u ∈ R then (1 / 2 : ℝ) ^ (k + 1) else 1 - (1 / 2 : ℝ) ^ k

/-- `Pr(Q_ω)` for `|S| = k`, `|R| = r`. -/
noncomputable def s073pi (n k r : ℕ) : ℝ :=
  ((1 / 2 : ℝ) ^ (k + 1)) ^ r * (1 - (1 / 2 : ℝ) ^ k) ^ (n - r)

/-! ## Generic row tools -/

lemma s073_ite_pos {α : Type*} {c : Prop} [Decidable c] (h : c) {a b : α} :
    (if c then a else b) = a := by simp [h]

lemma s073_ite_neg {α : Type*} {c : Prop} [Decidable c] (h : ¬ c) {a b : α} :
    (if c then a else b) = b := by simp [h]

lemma s073_dep_of (E : (Fin n × Fin n → Bool) → Prop) (u : Fin n)
    (h : ∀ x y : Fin n × Fin n → Bool, (∀ a, x (u, a) = y (u, a)) → (E x ↔ E y)) :
    DependsOn E {i | i.1 = u} := fun x y hxy => h x y fun a => hxy (u, a) rfl

lemma s073_pr_rows (E : Fin n → (Fin n × Fin n → Bool) → Prop)
    (hE : ∀ u, DependsOn (E u) {i | i.1 = u}) :
    pr (1 / 2 : ℝ) (fun x => ∀ u, E u x) = ∏ u, pr (1 / 2 : ℝ) (E u) := by
  rw [← pr_forall_finset univ E (fun u => {i | i.1 = u}) (fun u _ => hE u)
    (fun u _ u' _ h => s200_rows_disj u u' h)]
  exact pr_congr fun x => by simp

lemma s073_prod_rows_le (E : Fin n → (Fin n × Fin n → Bool) → Prop)
    (hE : ∀ u, DependsOn (E u) {i | i.1 = u}) (f : Fin n → ℝ)
    (hf : ∀ u, pr (1 / 2 : ℝ) (E u) ≤ f u) :
    pr (1 / 2 : ℝ) (fun x => ∀ u, E u x) ≤ ∏ u, f u := by
  rw [s073_pr_rows E hE]
  exact Finset.prod_le_prod₀ (fun u _ => pr_nonneg (by norm_num) (by norm_num) _)
    fun u _ => hf u

lemma s073_af_half (b : Bool) : af (1 / 2 : ℝ) b = 1 / 2 := by
  cases b <;> norm_num [af]

/-- A pattern on the columns `J` of row `u`. -/
lemma s073_pr_pat (u : Fin n) (J : Finset (Fin n)) (f : Fin n → Bool) :
    pr (1 / 2 : ℝ) (fun x => ∀ a ∈ J, x (u, a) = f a) = (1 / 2 : ℝ) ^ J.card := by
  have hinj : Function.Injective (fun a : Fin n => (u, a)) := fun a a' h => by
    simpa using congrArg Prod.snd h
  have h := pr_allEq (p := (1 / 2 : ℝ)) (J.image fun a => (u, a)) (fun i => f i.2)
  rw [Finset.prod_congr rfl fun i _ => s073_af_half _, Finset.prod_const,
    Finset.card_image_of_injective J hinj] at h
  rw [← h]
  exact pr_congr fun x => by simp

lemma s073_dep_pat (u : Fin n) (J : Finset (Fin n)) (f : Fin n → Bool) :
    DependsOn (fun x : Fin n × Fin n → Bool => ∀ a ∈ J, x (u, a) = f a)
      {i | i.1 = u ∧ i.2 ∈ J} := fun x y h =>
  forall₂_congr fun a ha => by rw [h (u, a) ⟨rfl, ha⟩]

/-- Two patterns on the same row. -/
lemma s073_pr_pat_two (u : Fin n) (J J' : Finset (Fin n)) (f f' : Fin n → Bool) :
    pr (1 / 2 : ℝ) (fun x => (∀ a ∈ J, x (u, a) = f a) ∧ ∀ a ∈ J', x (u, a) = f' a) ≤
      (1 / 2 : ℝ) ^ (J ∪ J').card := by
  have h1 : pr (1 / 2 : ℝ) (fun x => (∀ a ∈ J, x (u, a) = f a) ∧ ∀ a ∈ J', x (u, a) = f' a) ≤
      pr (1 / 2 : ℝ) (fun x => (∀ a ∈ J, x (u, a) = f a) ∧ ∀ a ∈ J' \ J, x (u, a) = f' a) :=
    pr_mono (by norm_num) (by norm_num) fun x h =>
      ⟨h.1, fun a ha => h.2 a (Finset.mem_sdiff.1 ha).1⟩
  refine h1.trans (le_of_eq ?_)
  rw [pr_and (s073_dep_pat u J f) (s073_dep_pat u (J' \ J) f'), s073_pr_pat, s073_pr_pat,
    ← pow_add]
  · congr 1
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
  · refine Set.disjoint_left.2 fun i h h' => ?_
    exact (Finset.mem_sdiff.1 h'.2).2 h.2

lemma s073_pr_N (u : Fin n) (S : Finset (Fin n)) :
    pr (1 / 2 : ℝ) (s200N u S) = (1 / 2 : ℝ) ^ S.card := by
  rw [s200_pr_N]; norm_num

lemma s073_pr_notN (u : Fin n) (S : Finset (Fin n)) :
    pr (1 / 2 : ℝ) (fun x => ¬ s200N u S x) = 1 - (1 / 2 : ℝ) ^ S.card := by
  have h := pr_add_not (p := (1 / 2 : ℝ)) (s200N u S)
  rw [s073_pr_N] at h
  linarith

lemma s073_dep_N (u : Fin n) (S : Finset (Fin n)) :
    DependsOn (s200N u S) {i | i.1 = u ∧ i.2 ∈ S} := fun x y h =>
  forall₂_congr fun a ha => by rw [h (u, a) ⟨rfl, ha⟩]

/-! ## Single configurations -/

section One

variable {b ℓ : Bool} {S D : Finset (Fin n)} {v : Fin n} {k : ℕ}

lemma s073_v_notMem (hD : Disjoint D S) (hv : v ∈ D) : v ∉ S :=
  fun h => Finset.disjoint_left.1 hD hv h

lemma s073_card_J (hS : S.card = k) (hD : Disjoint D S) (hv : v ∈ D) :
    (insert v S).card = k + 1 := by
  rw [Finset.card_insert_of_notMem (s073_v_notMem hD hv), hS]

lemma s073_card_R (hS : S.card = k) (hD : Disjoint D S) : (S ∪ D).card = k + D.card := by
  rw [Finset.card_union_of_disjoint hD.symm, hS]

lemma s073_dep_Pat (u : Fin n) : DependsOn (s073Pat b ℓ S v u) {i | i.1 = u} :=
  s073_dep_of _ u fun x y h => forall₂_congr fun a _ => by rw [h a]

lemma s073_dep_Row (u : Fin n) : DependsOn (s073Row b ℓ S D v u) {i | i.1 = u} :=
  s073_dep_of _ u fun x y h => by
    unfold s073Row s073Pat s200N
    simp only [h]

lemma s073_pr_Pat (hS : S.card = k) (hD : Disjoint D S) (hv : v ∈ D) (u : Fin n) :
    pr (1 / 2 : ℝ) (s073Pat b ℓ S v u) = (1 / 2 : ℝ) ^ (k + 1) := by
  rw [← s073_card_J hS hD hv]
  exact s073_pr_pat u _ _

lemma s073_pr_Row (hS : S.card = k) (hD : Disjoint D S) (hv : v ∈ D) (u : Fin n) :
    pr (1 / 2 : ℝ) (s073Row b ℓ S D v u) = s073w k (S ∪ D) u := by
  unfold s073w
  by_cases hu : u ∈ S ∪ D
  · simp only [hu, ↓reduceIte]
    rw [← s073_pr_Pat (b := b) (ℓ := ℓ) hS hD hv u]
    exact pr_congr fun x => by simp [s073Row, hu]
  · simp only [hu, ↓reduceIte]
    rw [← hS, ← s073_pr_notN u S]
    exact pr_congr fun x => by simp [s073Row, hu]

lemma s073_prod_ite (A : Finset (Fin n)) (a c : ℝ) :
    ∏ u : Fin n, (if u ∈ A then a else c) = a ^ A.card * c ^ (n - A.card) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  · congr 1; ext u; simp
  · have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun u => u ∈ A)
    have e : (univ.filter fun u => u ∈ A).card = A.card := by congr 1; ext u; simp
    rw [e, Finset.card_univ, Fintype.card_fin] at h
    omega

lemma s073_prod_w (k : ℕ) (R : Finset (Fin n)) :
    ∏ u, s073w k R u = s073pi n k R.card := by
  unfold s073w s073pi
  exact s073_prod_ite R _ _

/-- `Pr(Q_ω) = (2^{-(k+1)})^{|R|} (1 - 2^{-k})^{n-|R|}`. -/
theorem s073_pr_Q (hS : S.card = k) (hD : Disjoint D S) (hv : v ∈ D) :
    pr (1 / 2 : ℝ) (s073Q b ℓ S D v) = s073pi n k (S ∪ D).card := by
  unfold s073Q
  rw [s073_pr_rows _ fun u => s073_dep_Row u, ← s073_prod_w]
  exact Finset.prod_congr rfl fun u _ => s073_pr_Row hS hD hv u

lemma s073_w_nonneg (k : ℕ) (R : Finset (Fin n)) (u : Fin n) : 0 ≤ s073w k R u := by
  unfold s073w
  have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  split_ifs
  · positivity
  · linarith

lemma s073_pi_nonneg (n k r : ℕ) : 0 ≤ s073pi n k r := by
  unfold s073pi
  have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have : 0 ≤ 1 - (1 / 2 : ℝ) ^ k := by linarith
  positivity

/-- **What `Q_ω` says about `S`**: `S` is independent, its class is `D`, and the pattern. -/
theorem s073_Q_iff (hD : Disjoint D S) (hv : v ∈ D) (x : Fin n × Fin n → Bool) :
    s073Q b ℓ S D v x ↔
      (s055Ind S x ∧ s055cls x S = D) ∧ ∀ u ∈ S ∪ D, x (u, v) = s073val b ℓ S v u v := by
  have hvS := s073_v_notMem hD hv
  have hval : ∀ u a, a ∈ S → s073val b ℓ S v u a = false := fun u a ha => by
    have : a ≠ v := fun h => hvS (h ▸ ha)
    simp [s073val, this]
  constructor
  · intro h
    have hN : ∀ u ∈ S ∪ D, s200N u S x := fun u hu a ha => by
      rw [(h u).1 hu a (Finset.mem_insert_of_mem ha), hval u a ha]
    refine ⟨⟨fun u hu a ha => hN u (Finset.mem_union_left _ hu) a ha, ?_⟩,
      fun u hu => (h u).1 hu v (Finset.mem_insert_self _ _)⟩
    ext u
    rw [s055_mem_cls, s055_mem_Z]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hu
      have hu' : u ∉ S ∪ D := by simp [h2, hu]
      exact (h u).2 hu' h1
    · intro hu
      exact ⟨hN u (Finset.mem_union_right _ hu), fun h' => Finset.disjoint_left.1 hD hu h'⟩
  · rintro ⟨⟨hI, hC⟩, hp⟩ u
    refine ⟨fun hu a ha => ?_, fun hu hN => ?_⟩
    · rcases Finset.mem_insert.1 ha with rfl | ha
      · exact hp u hu
      · rw [hval u a ha]
        rcases Finset.mem_union.1 hu with hu | hu
        · exact hI u hu a ha
        · rw [← hC, s055_mem_cls, s055_mem_Z] at hu
          exact hu.1 a ha
    · have hu1 : u ∉ S := fun h => hu (Finset.mem_union_left _ h)
      have : u ∈ s055cls x S := by rw [s055_mem_cls, s055_mem_Z]; exact ⟨hN, hu1⟩
      rw [hC] at this
      exact hu (Finset.mem_union_right _ this)

/-- `Q_ω` gives the pattern of `(S, v)` on the rows of `insert v S`, and `G`. -/
theorem s073_Q_imp (hv : v ∈ D) {x : Fin n × Fin n → Bool}
    (h : s073Q b ℓ S D v x) : s073PatRows b ℓ S v x ∧ s073G S v x := by
  have hvR : v ∈ S ∪ D := Finset.mem_union_right _ hv
  refine ⟨fun u hu => (h u).1 ?_, fun u hu hN => ?_⟩
  · rcases Finset.mem_insert.1 hu with rfl | hu
    · exact hvR
    · exact Finset.mem_union_left _ hu
  · have huS : u ∉ S := fun h' => hu (Finset.mem_insert_of_mem h')
    have huv : u ≠ v := fun h' => hu (h' ▸ Finset.mem_insert_self _ _)
    have huD : u ∈ S ∪ D := by
      by_contra h'
      exact (h u).2 h' hN
    rw [(h u).1 huD v (Finset.mem_insert_self _ _)]
    simp [s073val, huS, huv]

end One

/-! ## Two configurations -/

section Two

variable {b ℓ : Bool} {S D S' D' : Finset (Fin n)} {v v' : Fin n} {k : ℕ}

lemma s073_half_pow_card_union (J J' : Finset (Fin n)) :
    (1 / 2 : ℝ) ^ (J ∪ J').card = (1 / 2 : ℝ) ^ (J.card + J'.card) * 2 ^ (J ∩ J').card := by
  rw [← Finset.card_union_add_card_inter J J', pow_add, mul_assoc, ← mul_pow]
  norm_num

lemma s073_pr_notN_two (u : Fin n) (hS : S.card = k) (hS' : S'.card = k) (hk : 1 ≤ k) :
    pr (1 / 2 : ℝ) (fun x => ¬ s200N u S x ∧ ¬ s200N u S' x) ≤
      (1 - (1 / 2 : ℝ) ^ k) ^ 2 * (1 + 4 * (1 / 2 : ℝ) ^ (S ∪ S').card) := by
  have h := s200_pr_notNnotN (p := (1 / 2 : ℝ)) u S S'
  rw [hS, hS'] at h
  have e : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  rw [e] at h
  rw [h]
  have ht : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1 / 2 := by norm_num
  have hs : 0 ≤ (1 / 2 : ℝ) ^ (S ∪ S').card := by positivity
  set t := (1 / 2 : ℝ) ^ k
  have h14 : 1 / 4 ≤ (1 - t) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h14 hs, sq_nonneg t]

/-- **The pair bound** (range I). -/
theorem s073_pr_QQ_le (hS : S.card = k) (hD : Disjoint D S) (hv : v ∈ D)
    (hS' : S'.card = k) (hD' : Disjoint D' S') (hv' : v' ∈ D') (hk : 1 ≤ k) :
    pr (1 / 2 : ℝ) (fun x => s073Q b ℓ S D v x ∧ s073Q b ℓ S' D' v' x) ≤
      s073pi n k (S ∪ D).card * s073pi n k (S' ∪ D').card *
        ((2 ^ (insert v S ∩ insert v' S').card) ^ ((S ∪ D) ∩ (S' ∪ D')).card *
          ((1 - (1 / 2 : ℝ) ^ k)⁻¹) ^ ((S ∪ D).card + (S' ∪ D').card) *
          (1 + 4 * (1 / 2 : ℝ) ^ (S ∪ S').card) ^ n) := by
  set R := S ∪ D
  set R' := S' ∪ D'
  set t := (1 / 2 : ℝ) ^ k with ht
  set c := (1 - t)⁻¹ with hc
  set E0 := 1 + 4 * (1 / 2 : ℝ) ^ (S ∪ S').card with hE0
  set j := (insert v S ∩ insert v' S').card with hj
  have ht1 : t ≤ 1 / 2 := by
    calc t ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1 / 2 := by norm_num
  have ht0 : 0 < t := by positivity
  have h1t : 0 < 1 - t := by linarith
  have hc1 : 1 ≤ c := by rw [hc]; exact one_le_inv₀ h1t |>.2 (by linarith)
  have hct : (1 - t) * c = 1 := by rw [hc]; field_simp
  have hE1 : 1 ≤ E0 := by have : 0 ≤ (1 / 2 : ℝ) ^ (S ∪ S').card := by positivity
                          linarith
  have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hJ := s073_card_J hS hD hv
  have hJ' := s073_card_J hS' hD' hv'
  have hw : ∀ u, 0 ≤ s073w k R u := s073_w_nonneg k R
  have hw' : ∀ u, 0 ≤ s073w k R' u := s073_w_nonneg k R'
  let g : Fin n → ℝ := fun u => if u ∈ R ∩ R' then 2 ^ j else 1
  let h : Fin n → ℝ := fun u => (if u ∈ R then c else 1) * (if u ∈ R' then c else 1)
  have e : (fun x => s073Q b ℓ S D v x ∧ s073Q b ℓ S' D' v' x) =
      fun x => ∀ u, s073Row b ℓ S D v u x ∧ s073Row b ℓ S' D' v' u x := by
    funext x; simp only [s073Q, forall_and]
  rw [e]
  have hrow : ∀ u, pr (1 / 2 : ℝ) (fun x => s073Row b ℓ S D v u x ∧ s073Row b ℓ S' D' v' u x) ≤
      s073w k R u * s073w k R' u * (g u * h u * E0) := by
    intro u
    simp only [g, h, s073w]
    by_cases hu : u ∈ R <;> by_cases hu' : u ∈ R'
    · have hin : u ∈ R ∩ R' := Finset.mem_inter.2 ⟨hu, hu'⟩
      simp only [hu, hu', hin, ↓reduceIte]
      have h1 : pr (1 / 2 : ℝ) (fun x => s073Row b ℓ S D v u x ∧ s073Row b ℓ S' D' v' u x) ≤
          (1 / 2 : ℝ) ^ (insert v S ∪ insert v' S').card := by
        refine le_trans (pr_mono (by norm_num) (by norm_num) fun x hx => ?_)
          (s073_pr_pat_two u (insert v S) (insert v' S') (s073val b ℓ S v u)
            (s073val b ℓ S' v' u))
        exact ⟨hx.1.1 hu, hx.2.1 hu'⟩
      have h2 := s073_half_pow_card_union (insert v S) (insert v' S')
      rw [hJ, hJ', ← hj] at h2
      have h3 : (1 / 2 : ℝ) ^ (insert v S ∪ insert v' S').card ≤
          (1 / 2) ^ (k + 1) * (1 / 2) ^ (k + 1) * 2 ^ j := by
        rw [h2, pow_add]
      refine h1.trans (h3.trans ?_)
      have : 2 ^ j ≤ 2 ^ j * (c * c) * E0 := by
        have : 1 ≤ c * c := by nlinarith
        calc (2 : ℝ) ^ j = 2 ^ j * 1 * 1 := by ring
          _ ≤ 2 ^ j * (c * c) * E0 := by gcongr
      have hpos : (0 : ℝ) ≤ (1 / 2) ^ (k + 1) * (1 / 2) ^ (k + 1) := by positivity
      calc (1 / 2 : ℝ) ^ (k + 1) * (1 / 2) ^ (k + 1) * 2 ^ j
          ≤ (1 / 2) ^ (k + 1) * (1 / 2) ^ (k + 1) * (2 ^ j * (c * c) * E0) :=
            mul_le_mul_of_nonneg_left this hpos
        _ = _ := by ring
    · have hin : u ∉ R ∩ R' := fun h' => hu' (Finset.mem_inter.1 h').2
      simp only [hu, hu', hin, ↓reduceIte]
      have h1 : pr (1 / 2 : ℝ) (fun x => s073Row b ℓ S D v u x ∧ s073Row b ℓ S' D' v' u x) ≤
          (1 / 2 : ℝ) ^ (k + 1) := by
        rw [← s073_pr_Pat (b := b) (ℓ := ℓ) hS hD hv u]
        exact pr_mono (by norm_num) (by norm_num) fun x hx => hx.1.1 hu
      refine h1.trans ?_
      have : (1 / 2 : ℝ) ^ (k + 1) * (1 - t) * (1 * (c * 1) * E0) =
          (1 / 2 : ℝ) ^ (k + 1) * E0 := by
        rw [show (1 / 2 : ℝ) ^ (k + 1) * (1 - t) * (1 * (c * 1) * E0) =
          (1 / 2 : ℝ) ^ (k + 1) * ((1 - t) * c) * E0 by ring, hct]; ring
      rw [this]
      have : (0 : ℝ) ≤ (1 / 2) ^ (k + 1) := by positivity
      nlinarith
    · have hin : u ∉ R ∩ R' := fun h' => hu (Finset.mem_inter.1 h').1
      simp only [hu, hu', hin, ↓reduceIte]
      have h1 : pr (1 / 2 : ℝ) (fun x => s073Row b ℓ S D v u x ∧ s073Row b ℓ S' D' v' u x) ≤
          (1 / 2 : ℝ) ^ (k + 1) := by
        rw [← s073_pr_Pat (b := b) (ℓ := ℓ) hS' hD' hv' u]
        exact pr_mono (by norm_num) (by norm_num) fun x hx => hx.2.1 hu'
      refine h1.trans ?_
      have : (1 - t) * (1 / 2 : ℝ) ^ (k + 1) * (1 * (1 * c) * E0) =
          (1 / 2 : ℝ) ^ (k + 1) * E0 := by
        rw [show (1 - t) * (1 / 2 : ℝ) ^ (k + 1) * (1 * (1 * c) * E0) =
          (1 / 2 : ℝ) ^ (k + 1) * ((1 - t) * c) * E0 by ring, hct]; ring
      rw [this]
      have : (0 : ℝ) ≤ (1 / 2) ^ (k + 1) := by positivity
      nlinarith
    · have hin : u ∉ R ∩ R' := fun h' => hu (Finset.mem_inter.1 h').1
      simp only [hu, hu', hin, ↓reduceIte]
      have h1 := s073_pr_notN_two (k := k) u hS hS' hk
      refine le_trans (pr_mono (by norm_num) (by norm_num) fun x hx => ?_) (h1.trans ?_)
      · exact ⟨hx.1.2 hu, hx.2.2 hu'⟩
      · rw [← ht, ← hE0]; exact le_of_eq (by ring)
  refine (s073_prod_rows_le _ (fun u => (s073_dep_Row u).and (s073_dep_Row u) |>.mono
    (by simp)) _ hrow).trans (le_of_eq ?_)
  simp only [Finset.prod_mul_distrib]
  rw [s073_prod_w, s073_prod_w]
  have hg : ∏ u : Fin n, g u = (2 ^ j) ^ (R ∩ R').card := by
    simp only [g]; rw [s073_prod_ite]; simp
  have hh1 : ∏ u : Fin n, (if u ∈ R then c else 1) = c ^ R.card := by
    rw [s073_prod_ite]; simp
  have hh2 : ∏ u : Fin n, (if u ∈ R' then c else 1) = c ^ R'.card := by
    rw [s073_prod_ite]; simp
  simp only [h]
  rw [Finset.prod_mul_distrib, hg, hh1, hh2, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, pow_add]

/-- **The pattern bound** (ranges II and III): `T' = insert v' S'`, `μ = |T' \ J|`. -/
theorem s073_pr_QP_le (hS : S.card = k) (hD : Disjoint D S) (hv : v ∈ D)
    (hS' : S'.card = k) (hv' : v' ∉ S') (hk : 1 ≤ k) :
    pr (1 / 2 : ℝ) (fun x => s073Q b ℓ S D v x ∧ s073PatRows b ℓ S' v' x) ≤
      s073pi n k (S ∪ D).card * ∏ u ∈ insert v' S',
        (if u ∈ S ∪ D then (1 / 2 : ℝ) ^ (insert v' S' \ insert v S).card
          else (1 / 2 : ℝ) ^ (k + 1) / (1 - (1 / 2 : ℝ) ^ k)) := by
  set R := S ∪ D
  set T' := insert v' S'
  set J := insert v S
  set t := (1 / 2 : ℝ) ^ k with ht
  set θ := (1 / 2 : ℝ) ^ (k + 1) / (1 - t) with hθ
  have ht1 : t ≤ 1 / 2 := by
    calc t ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1 / 2 := by norm_num
  have h1t : 0 < 1 - t := by linarith
  have hJ := s073_card_J hS hD hv
  let φ : Fin n → ℝ := fun u =>
    if u ∈ T' then (if u ∈ R then (1 / 2 : ℝ) ^ (T' \ J).card else θ) else 1
  have e : (fun x => s073Q b ℓ S D v x ∧ s073PatRows b ℓ S' v' x) =
      fun x => ∀ u, s073Row b ℓ S D v u x ∧ (u ∈ T' → s073Pat b ℓ S' v' u x) := by
    funext x; simp only [s073Q, s073PatRows, forall_and]; rfl
  rw [e]
  have hdep : ∀ u, DependsOn (fun x => s073Row b ℓ S D v u x ∧ (u ∈ T' → s073Pat b ℓ S' v' u x))
      {i | i.1 = u} := fun u =>
    s073_dep_of _ u fun x y h => and_congr (s073_dep_Row u x y fun i hi => by
      rw [show i = (u, i.2) from Prod.ext hi rfl]; exact h _)
      (imp_congr_right fun _ => s073_dep_Pat u x y fun i hi => by
        rw [show i = (u, i.2) from Prod.ext hi rfl]; exact h _)
  have hrow : ∀ u, pr (1 / 2 : ℝ)
      (fun x => s073Row b ℓ S D v u x ∧ (u ∈ T' → s073Pat b ℓ S' v' u x)) ≤
      s073w k R u * φ u := by
    intro u
    simp only [φ, s073w]
    by_cases hu' : u ∈ T'
    · by_cases hu : u ∈ R
      · rw [s073_ite_pos hu', s073_ite_pos hu, s073_ite_pos hu]
        refine le_trans (pr_mono (by norm_num) (by norm_num) fun x hx => ?_)
          ((s073_pr_pat_two u J T' (s073val b ℓ S v u) (s073val b ℓ S' v' u)).trans
            (le_of_eq ?_))
        · exact ⟨hx.1.1 hu, hx.2 hu'⟩
        · rw [← Finset.union_sdiff_self_eq_union,
            Finset.card_union_of_disjoint Finset.disjoint_sdiff, pow_add, hJ]
      · rw [s073_ite_pos hu', s073_ite_neg hu, s073_ite_neg hu]
        refine le_trans (pr_mono (by norm_num) (by norm_num) fun x hx => hx.2 hu')
          (le_of_eq ?_)
        rw [show s073Pat b ℓ S' v' u = fun x => ∀ a ∈ T', x (u, a) = s073val b ℓ S' v' u a
          from rfl, s073_pr_pat u T' _, Finset.card_insert_of_notMem hv', hS', hθ, ← ht]
        field_simp
    · rw [s073_ite_neg hu', mul_one]
      rw [← s073w, ← s073_pr_Row (b := b) (ℓ := ℓ) hS hD hv u]
      exact pr_mono (by norm_num) (by norm_num) fun x hx => hx.1
  refine (s073_prod_rows_le _ hdep _ hrow).trans (le_of_eq ?_)
  rw [Finset.prod_mul_distrib, s073_prod_w]
  congr 1
  simp only [φ]
  rw [Finset.prod_ite_mem, Finset.univ_inter]

/-- **The event `G`** for `T' = J`, `v' ∈ S`: factor `(1 - 2^{-(k+1)})^{n - |R|}`. -/
theorem s073_pr_QG_le (hS : S.card = k) (hD : Disjoint D S) (hv : v ∈ D)
    (hS' : S'.card = k) (hv'S : v' ∈ S) (hT : insert v' S' = insert v S) (_hk : 1 ≤ k) :
    pr (1 / 2 : ℝ) (fun x => s073Q b ℓ S D v x ∧ s073G S' v' x) ≤
      s073pi n k (S ∪ D).card * (1 - (1 / 2 : ℝ) ^ (k + 1)) ^ (n - (S ∪ D).card) := by
  set R := S ∪ D
  set t := (1 / 2 : ℝ) ^ k with ht
  have hv' : v' ∉ S' := by
    intro h
    have : (insert v' S').card = k := by rw [Finset.insert_eq_of_mem h, hS']
    rw [hT, s073_card_J hS hD hv] at this; omega
  have e : (fun x => s073Q b ℓ S D v x ∧ s073G S' v' x) =
      fun x => ∀ u, s073Row b ℓ S D v u x ∧
        (u ∉ insert v' S' → s200N u S' x → x (u, v') = false) := by
    funext x; simp only [s073Q, s073G, forall_and]
  rw [e]
  have hdep : ∀ u, DependsOn (fun x => s073Row b ℓ S D v u x ∧
      (u ∉ insert v' S' → s200N u S' x → x (u, v') = false)) {i | i.1 = u} := fun u =>
    s073_dep_of _ u fun x y h => by
      refine and_congr (s073_dep_Row u x y fun i hi => by
        rw [show i = (u, i.2) from Prod.ext hi rfl]; exact h _) ?_
      unfold s200N
      simp only [h]
  have hrow : ∀ u, pr (1 / 2 : ℝ) (fun x => s073Row b ℓ S D v u x ∧
      (u ∉ insert v' S' → s200N u S' x → x (u, v') = false)) ≤
      s073w k R u * (if u ∈ R then 1 else 1 - (1 / 2 : ℝ) ^ (k + 1)) := by
    intro u
    by_cases hu : u ∈ R
    · simp only [hu, ↓reduceIte, mul_one]
      rw [← s073_pr_Row (b := b) (ℓ := ℓ) hS hD hv u]
      exact pr_mono (by norm_num) (by norm_num) fun x hx => hx.1
    · simp only [s073w, hu, ↓reduceIte]
      have huT : u ∉ insert v' S' := by
        rw [hT]; intro h
        rcases Finset.mem_insert.1 h with rfl | h
        · exact hu (Finset.mem_union_right _ hv)
        · exact hu (Finset.mem_union_left _ h)
      -- `B` : `u` sends no arrow into `S'` and one to `v'`
      let B : (Fin n × Fin n → Bool) → Prop := fun x =>
        ∀ a ∈ insert v' S', x (u, a) = decide (a = v')
      have hB : pr (1 / 2 : ℝ) B = (1 / 2 : ℝ) ^ (k + 1) := by
        rw [s073_pr_pat, Finset.card_insert_of_notMem hv', hS']
      have hBS : ∀ x, B x → ¬ s200N u S x := fun x hx hN => by
        have h1 := hx v' (Finset.mem_insert_self _ _)
        have h2 := hN v' hv'S
        simp at h1; rw [h1] at h2; exact Bool.noConfusion h2
      have hiff : ∀ x, (s073Row b ℓ S D v u x ∧
          (u ∉ insert v' S' → s200N u S' x → x (u, v') = false)) ↔
          (¬ s200N u S x ∧ ¬ B x) := by
        intro x
        have hr : s073Row b ℓ S D v u x ↔ ¬ s200N u S x := by simp [s073Row, hu, R]
        rw [hr]
        refine and_congr_right fun _ => ?_
        simp only [huT, not_false_eq_true, true_implies, B]
        constructor
        · intro h hB'
          have h1 := hB' v' (Finset.mem_insert_self _ _)
          have hN : s200N u S' x := fun a ha => by
            have := hB' a (Finset.mem_insert_of_mem ha)
            rw [this]; simp; rintro rfl; exact hv' ha
          rw [h hN] at h1; simp at h1
        · intro h hN
          by_contra hx
          apply h
          intro a ha
          rcases Finset.mem_insert.1 ha with rfl | ha
          · simpa using hx
          · rw [hN a ha]
            have : a ≠ v' := fun h' => hv' (h' ▸ ha)
            simp [this]
      have e2 : pr (1 / 2 : ℝ) (fun x => ¬ s200N u S x ∧ B x) = pr (1 / 2 : ℝ) B :=
        pr_congr fun x => ⟨fun h => h.2, fun h => ⟨hBS x h, h⟩⟩
      rw [pr_congr hiff, s200_pr_and_not, e2, hB, s073_pr_notN, hS]
      have : (1 / 2 : ℝ) ^ (k + 1) = t / 2 := by rw [ht, pow_succ]; ring
      rw [this]
      have ht0 : 0 ≤ t := by positivity
      nlinarith
  refine (s073_prod_rows_le _ hdep _ hrow).trans (le_of_eq ?_)
  rw [Finset.prod_mul_distrib, s073_prod_w, s073_prod_ite, one_pow, one_mul]

end Two

/-! ## The failure event -/

/-- The failure event: (h4) fails, or some point sends no arrow to the points outside `R` that
miss `v`, or none to those outside `R` that see `v`. -/
def s073Fail (S D : Finset (Fin n)) (v : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  (∃ w, ∀ a ∈ D.erase v, x (w, a) = false) ∨
    (∃ w, ∀ a ∈ (S ∪ D)ᶜ, ¬ (x (w, a) = true ∧ x (a, v) = false)) ∨
    (∃ w, ∀ a ∈ (S ∪ D)ᶜ, ¬ (x (w, a) = true ∧ x (a, v) = true))

section Fail

variable {b ℓ : Bool} {S D : Finset (Fin n)} {v : Fin n} {k : ℕ}

/-- The coordinates that `Q_ω` reads. -/
def s073K (S D : Finset (Fin n)) (v : Fin n) : Set (Fin n × Fin n) :=
  {i | i.2 ∈ S ∨ (i.2 = v ∧ i.1 ∈ S ∪ D)}

lemma s073_dep_Q : DependsOn (s073Q b ℓ S D v) (s073K S D v) := fun x y h => by
  refine forall_congr' fun u => and_congr (imp_congr_right fun hu => ?_)
    (imp_congr_right fun hu => ?_)
  · refine forall₂_congr fun a ha => ?_
    rw [h (u, a) ?_]
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact Or.inr ⟨rfl, hu⟩
    · exact Or.inl ha
  · exact not_congr (forall₂_congr fun a ha => by rw [h (u, a) (Or.inl ha)])

lemma s073_pr_two_coords {w a v : Fin n} (hav : a ≠ v) (β γ : Bool) :
    pr (1 / 2 : ℝ) (fun x => x (w, a) = β ∧ x (a, v) = γ) = 1 / 4 := by
  have h1 : DependsOn (fun x : Fin n × Fin n → Bool => x (w, a) = β) {(w, a)} :=
    fun x y h => by beta_reduce; rw [h (w, a) rfl]
  have h2 : DependsOn (fun x : Fin n × Fin n → Bool => x (a, v) = γ) {(a, v)} :=
    fun x y h => by beta_reduce; rw [h (a, v) rfl]
  rw [pr_and h1 h2]
  · have e1 : pr (1 / 2 : ℝ) (fun x : Fin n × Fin n → Bool => x (w, a) = β) = 1 / 2 := by
      have := s073_pr_pat (n := n) w {a} (fun _ => β)
      simp only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one] at this
      exact this
    have e2 : pr (1 / 2 : ℝ) (fun x : Fin n × Fin n → Bool => x (a, v) = γ) = 1 / 2 := by
      have := s073_pr_pat (n := n) a {v} (fun _ => γ)
      simp only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one] at this
      exact this
    rw [e1, e2]; norm_num
  · rw [Set.disjoint_singleton]
    intro h; exact hav (Prod.ext_iff.1 h).2

lemma s073_pr_noTwo (w : Fin n) (A : Finset (Fin n)) (hvA : v ∉ A) (γ : Bool) :
    pr (1 / 2 : ℝ) (fun x => ∀ a ∈ A, ¬ (x (w, a) = true ∧ x (a, v) = γ)) =
      (3 / 4 : ℝ) ^ A.card := by
  have hdep : ∀ a ∈ A, DependsOn (fun x : Fin n × Fin n → Bool => ¬ (x (w, a) = true ∧
      x (a, v) = γ)) ({(w, a), (a, v)} : Set (Fin n × Fin n)) := fun a _ x y h => by
    beta_reduce
    rw [h (w, a) (by simp), h (a, v) (by simp)]
  rw [pr_forall_finset A _ _ hdep]
  · rw [Finset.prod_congr rfl fun a ha => ?_, Finset.prod_const]
    have hav : a ≠ v := fun h => hvA (h ▸ ha)
    have := pr_add_not (p := (1 / 2 : ℝ)) (fun x : Fin n × Fin n → Bool =>
      x (w, a) = true ∧ x (a, v) = γ)
    rw [s073_pr_two_coords hav] at this
    linarith
  · intro a ha a' ha' haa
    have hav : a ≠ v := fun h => hvA (h ▸ ha)
    have hav' : a' ≠ v := fun h => hvA (h ▸ ha')
    rw [Set.disjoint_left]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro i (rfl | rfl) (h | h) <;> simp only [Prod.ext_iff] at h
    · exact haa h.2
    · exact hav h.2
    · exact hav' h.2.symm
    · exact haa h.1

lemma s073_dep_Fail (hD : Disjoint D S) (hv : v ∈ D) :
    DependsOn (s073Fail S D v) (s073K S D v)ᶜ := fun x y h => by
  have hvS := s073_v_notMem hD hv
  have hK1 : ∀ w a, a ∉ S → a ≠ v → (w, a) ∈ (s073K S D v)ᶜ := fun w a h1 h2 => by
    simp only [s073K, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_and]
    exact ⟨h1, fun h => absurd h h2⟩
  have hK2 : ∀ a, a ∉ S ∪ D → (a, v) ∈ (s073K S D v)ᶜ := fun a ha => by
    simp only [s073K, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_and]
    exact ⟨hvS, fun _ => ha⟩
  have hR : ∀ a, a ∈ (S ∪ D)ᶜ → a ∉ S ∧ a ≠ v := fun a ha => by
    rw [Finset.mem_compl, Finset.mem_union, not_or] at ha
    exact ⟨ha.1, fun h => ha.2 (h ▸ hv)⟩
  unfold s073Fail
  refine or_congr (exists_congr fun w => forall₂_congr fun a ha => ?_)
    (or_congr (exists_congr fun w => forall₂_congr fun a ha => ?_)
      (exists_congr fun w => forall₂_congr fun a ha => ?_))
  · have ha' := Finset.mem_erase.1 ha
    rw [h _ (hK1 w a (fun h' => Finset.disjoint_left.1 hD ha'.2 h') ha'.1)]
  · rw [h _ (hK1 w a (hR a ha).1 (hR a ha).2), h _ (hK2 a (Finset.mem_compl.1 ha))]
  · rw [h _ (hK1 w a (hR a ha).1 (hR a ha).2), h _ (hK2 a (Finset.mem_compl.1 ha))]

/-- **The failure event is independent of `Q_ω`**, and has probability at most
`n 2^{-(|D|-1)} + 2 n (3/4)^{n-|R|}`. -/
theorem s073_pr_Q_fail (hD : Disjoint D S) (hv : v ∈ D) :
    pr (1 / 2 : ℝ) (fun x => s073Q b ℓ S D v x ∧ s073Fail S D v x) ≤
      pr (1 / 2 : ℝ) (s073Q b ℓ S D v) *
        (n * (1 / 2 : ℝ) ^ (D.card - 1) + 2 * (n * (3 / 4 : ℝ) ^ (n - (S ∪ D).card))) := by
  rw [pr_and s073_dep_Q (s073_dep_Fail hD hv) disjoint_compl_right]
  refine mul_le_mul_of_nonneg_left ?_ (pr_nonneg (by norm_num) (by norm_num) _)
  have hvR : v ∉ (S ∪ D)ᶜ := by simp [hv]
  have hRc : ((S ∪ D)ᶜ).card = n - (S ∪ D).card := by
    rw [Finset.card_compl, Fintype.card_fin]
  unfold s073Fail
  have o1 := pr_or_le (ι := Fin n × Fin n) (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (fun x => ∃ w, ∀ a ∈ D.erase v, x (w, a) = false)
    (fun x => (∃ w, ∀ a ∈ (S ∪ D)ᶜ, ¬ (x (w, a) = true ∧ x (a, v) = false)) ∨
      (∃ w, ∀ a ∈ (S ∪ D)ᶜ, ¬ (x (w, a) = true ∧ x (a, v) = true)))
  have o2 := pr_or_le (ι := Fin n × Fin n) (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (fun x => ∃ w, ∀ a ∈ (S ∪ D)ᶜ, ¬ (x (w, a) = true ∧ x (a, v) = false))
    (fun x => ∃ w, ∀ a ∈ (S ∪ D)ᶜ, ¬ (x (w, a) = true ∧ x (a, v) = true))
  have e1 : ∀ w : Fin n, pr (1 / 2 : ℝ) (fun x => ∀ a ∈ D.erase v, x (w, a) = false) =
      (1 / 2 : ℝ) ^ (D.card - 1) := fun w => by
    rw [s073_pr_pat w (D.erase v) (fun _ => false), Finset.card_erase_of_mem hv]
  have h1 := pr_exists_le (ι := Fin n × Fin n) (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (univ : Finset (Fin n))
    (fun w x => ∀ a ∈ D.erase v, x (w, a) = false)
  have h2 := pr_exists_le (ι := Fin n × Fin n) (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (univ : Finset (Fin n))
    (fun w x => ∀ a ∈ (S ∪ D)ᶜ, ¬ (x (w, a) = true ∧ x (a, v) = false))
  have h3 := pr_exists_le (ι := Fin n × Fin n) (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (univ : Finset (Fin n))
    (fun w x => ∀ a ∈ (S ∪ D)ᶜ, ¬ (x (w, a) = true ∧ x (a, v) = true))
  simp only [Finset.mem_univ, true_and] at h1 h2 h3
  rw [Finset.sum_congr rfl fun w _ => e1 w] at h1
  rw [Finset.sum_congr rfl fun w _ => s073_pr_noTwo w _ hvR false] at h2
  rw [Finset.sum_congr rfl fun w _ => s073_pr_noTwo w _ hvR true] at h3
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hRc] at h1 h2 h3
  linarith

end Fail

end Modal.Random
