import Maths.Random.S207Event

/-!
# S207: the conditions `G` given `D` (the last part of the book's proof)

`pr_bad_le`: for `|S| = k`, `w ∈ S`, `N = |Sᶜ|`, `π = 2^{-k}/β`, `μ = Nπ`, a natural `m < μ`
and a natural `M ≥ 2μ - m`,

  `P(D_{S,w} ∧ ¬G_{S,w}) ≤ P(D_{S,w}) (μ/(μ-m)² + n 2^{-m} + n 2^{-(N-M)} + k (1/(2β))^N)`.

The four terms: `|U|` deviates from its conditional mean `μ` by at least `μ - m` (Chebyshev for
`|U|` restricted to `D`, `s207_cheb`); some point outside `S` has no arrow into `U` while
`|U| ≥ m`; some point outside `S` has no arrow into `T` while `|U| ≤ M`; some point of `S` has no
arrow out of `S`. The second and third are the book's "fair coins given `U`" (conditioning,
`s055_pr_condition_mul`); the book's Chernoff bounds for `|U|` are replaced by Chebyshev, and
its separate bound for `|T| ≥ n/2` by the upper deviation of `|U|`.
-/

namespace Modal.S207

open Modal.Random Modal.S236 Modal.S209 Finset

variable {n : ℕ}

/-! ## Chebyshev restricted to an event -/

section cheb

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- **Chebyshev on an event `H`**: if `P(H ∧ A u) = t P(H)` and `P(H ∧ A u ∧ A w) = t² P(H)`
(`u ≠ w`), then `P(H ∧ s ≤ |#{u : A u} - |R| t|) ≤ P(H) |R| t / s²`. -/
theorem s207_cheb {κ : Type*} (R : Finset κ) (H : (ι → Bool) → Prop)
    (A : κ → (ι → Bool) → Prop) {t : ℝ} (ht0 : 0 ≤ t)
    (h1 : ∀ u ∈ R, pr (1 / 2) (fun x => H x ∧ A u x) = t * pr (1 / 2) H)
    (h2 : ∀ u ∈ R, ∀ w ∈ R, u ≠ w →
      pr (1 / 2) (fun x => H x ∧ A u x ∧ A w x) = t ^ 2 * pr (1 / 2) H)
    {s : ℝ} (hs : 0 < s) :
    pr (1 / 2) (fun x => H x ∧ s ≤ |((R.filter fun u => A u x).card : ℝ) - R.card * t|) ≤
      pr (1 / 2) H * (R.card * t / s ^ 2) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set μ : ℝ := R.card * t with hμdef
  have hμ0 : 0 ≤ μ := mul_nonneg (Nat.cast_nonneg _) ht0
  set PH := pr (1 / 2) H with hPH
  let X : (ι → Bool) → ℝ := fun x => ((R.filter fun u => A u x).card : ℝ)
  let h : (ι → Bool) → ℝ := fun x => if H x then 1 else 0
  have hX : ∀ x, X x = ∑ u ∈ R, (if A u x then (1 : ℝ) else 0) := by
    intro x
    simp only [X, Finset.card_filter]
    push_cast
    rfl
  have hwt : ∀ x : ι → Bool, 0 ≤ wt (1 / 2) x := wt_nonneg hp hp1
  have hh : ∀ x, 0 ≤ h x := fun x => by simp only [h]; split_ifs <;> norm_num
  have hPHs : ∑ x, wt (1 / 2) x * h x = PH := by rw [hPH, pr_eq_sum_ind]
  have hS1 : ∑ x, wt (1 / 2) x * h x * X x = μ * PH := by
    simp only [hX, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ u ∈ R, ∑ x, wt (1 / 2) x * h x * (if A u x then (1 : ℝ) else 0) = t * PH := by
      intro u hu
      rw [← h1 u hu, pr_eq_sum_ind]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [h]; split_ifs <;> simp_all
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, hμdef]; ring
  have hS2 : ∑ x, wt (1 / 2) x * h x * X x ^ 2 ≤ (μ ^ 2 + μ) * PH := by
    have hsq : ∀ x, X x ^ 2 = ∑ u ∈ R, ∑ w ∈ R,
        (if (A u x ∧ A w x) then (1 : ℝ) else 0) := by
      intro x
      rw [hX, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
      by_cases h1 : A u x <;> by_cases h2 : A w x <;> simp [h1, h2]
    simp only [hsq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ u ∈ R, ∀ w ∈ R,
        ∑ x, wt (1 / 2) x * h x * (if (A u x ∧ A w x) then (1 : ℝ) else 0) ≤
          t ^ 2 * PH + (if u = w then t * PH else 0) := by
      intro u hu w hw
      have e : ∑ x, wt (1 / 2) x * h x * (if (A u x ∧ A w x) then (1 : ℝ) else 0) =
          pr (1 / 2) (fun x => H x ∧ A u x ∧ A w x) := by
        rw [pr_eq_sum_ind]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [h]; split_ifs <;> simp_all
      rw [e]
      have hPH0 : 0 ≤ PH := pr_nonneg hp hp1 _
      by_cases huw : u = w
      · subst huw
        simp only [↓reduceIte]
        have : pr (1 / 2) (fun x => H x ∧ A u x ∧ A u x) = t * PH := by
          rw [← h1 u hu]; exact pr_congr fun x => by simp
        rw [this]; nlinarith
      · simp only [huw, ↓reduceIte]
        rw [h2 u hu w hw huw, add_zero]
    calc ∑ u ∈ R, ∑ x, ∑ w ∈ R, wt (1 / 2) x * h x * (if (A u x ∧ A w x) then (1 : ℝ) else 0)
        = ∑ u ∈ R, ∑ w ∈ R, ∑ x, wt (1 / 2) x * h x *
            (if (A u x ∧ A w x) then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ ≤ ∑ u ∈ R, ∑ w ∈ R, (t ^ 2 * PH + (if u = w then t * PH else 0)) :=
          Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun w hw => hterm u hu w hw
      _ = (μ ^ 2 + μ) * PH := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            Finset.sum_ite_eq]
          simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
          rw [hμdef]; ring
  have hvar : ∑ x, wt (1 / 2) x * h x * (X x - μ) ^ 2 ≤ μ * PH := by
    have e : ∑ x, wt (1 / 2) x * h x * (X x - μ) ^ 2 =
        ∑ x, wt (1 / 2) x * h x * X x ^ 2 - 2 * μ * ∑ x, wt (1 / 2) x * h x * X x +
          μ ^ 2 * ∑ x, wt (1 / 2) x * h x := by
      calc ∑ x, wt (1 / 2) x * h x * (X x - μ) ^ 2
          = ∑ x, (wt (1 / 2) x * h x * X x ^ 2 - 2 * μ * (wt (1 / 2) x * h x * X x) +
              μ ^ 2 * (wt (1 / 2) x * h x)) := Finset.sum_congr rfl fun x _ => by ring
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              ← Finset.mul_sum]
    rw [e, hS1, hPHs]; nlinarith
  have hcheb : pr (1 / 2) (fun x => H x ∧ s ≤ |X x - μ|) * s ^ 2 ≤ μ * PH := by
    refine le_trans ?_ hvar
    rw [pr_eq_sum_ind, Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with hx
    · have : s ^ 2 ≤ (X x - μ) ^ 2 := by
        have := sq_le_sq' (by linarith [abs_nonneg (X x - μ), neg_abs_le (X x - μ)]) hx.2
        rwa [sq_abs] at this
      have hhx : h x = 1 := by simp [h, hx.1]
      rw [hhx]; nlinarith [hwt x]
    · simp only [mul_zero, zero_mul]
      exact mul_nonneg (mul_nonneg (hwt x) (hh x)) (sq_nonneg _)
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  linarith

end cheb

/-! ## The four failure events -/

variable {S : Finset (Fin n)} {w : Fin n}

/-- `π = 2^{-k}/β`. -/
noncomputable def piK (k : ℕ) : ℝ := (1 / 2) ^ k / beta k

lemma beta_pos (k : ℕ) : 0 < beta k := by
  unfold beta
  have : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 := by norm_num
  linarith

lemma beta_ge (k : ℕ) : 1 / 2 ≤ beta k := by
  unfold beta
  have : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 := by norm_num
  linarith

lemma pr_Dev_inU_one (hw : w ∈ S) {v : Fin n} (hv : v ∈ Sᶜ) :
    pr (1 / 2) (fun x => Dev S w x ∧ inU S v x) = piK S.card * pr (1 / 2) (Dev S w) := by
  have h := pr_Dev_inU hw {v} (by simpa using hv)
  rw [pr_congr (B := fun x => Dev S w x ∧ ∀ u ∈ ({v} : Finset _), inU S u x)
    (fun x => by simp), h, pr_Dev hw, piK]
  have hN : 1 ≤ Sᶜ.card := Finset.card_pos.2 ⟨v, hv⟩
  have hb := (beta_pos S.card).ne'
  obtain ⟨N', hN'⟩ : ∃ N', Sᶜ.card = N' + 1 := ⟨Sᶜ.card - 1, by omega⟩
  rw [card_singleton, hN', Nat.add_sub_cancel, pow_succ]
  field_simp
  ring

lemma pr_Dev_inU_two (hw : w ∈ S) {v v' : Fin n} (hv : v ∈ Sᶜ) (hv' : v' ∈ Sᶜ) (h : v ≠ v') :
    pr (1 / 2) (fun x => Dev S w x ∧ inU S v x ∧ inU S v' x) =
      piK S.card ^ 2 * pr (1 / 2) (Dev S w) := by
  have hsub : ({v, v'} : Finset (Fin n)) ⊆ Sᶜ := by
    intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
  have h2 := pr_Dev_inU hw {v, v'} hsub
  rw [pr_congr (B := fun x => Dev S w x ∧ ∀ u ∈ ({v, v'} : Finset _), inU S u x)
    (fun x => by simp), h2, pr_Dev hw, piK]
  have hN : 2 ≤ Sᶜ.card := by
    have := Finset.card_le_card hsub; rwa [card_pair h] at this
  have hb := (beta_pos S.card).ne'
  obtain ⟨N', hN'⟩ : ∃ N', Sᶜ.card = N' + 2 := ⟨Sᶜ.card - 2, by omega⟩
  rw [card_pair h, hN', Nat.add_sub_cancel, pow_add]
  field_simp

/-- The coordinates with an endpoint in `S`. -/
def Kin (S : Finset (Fin n)) : Set (Fin n × Fin n) := {i | i.1 ∈ S ∨ i.2 ∈ S}

lemma dep_Dev (hw : w ∈ S) : Modal.Random.DependsOn (Dev S w) (Kin S) := by
  intro x y h
  simp only [Dev, Ain, cond]
  refine and_congr (forall₂_congr fun u hu => forall₂_congr fun v _ => by
    rw [h (u, v) (Or.inl hu)]) (forall₂_congr fun v _ => not_congr (and_congr ?_ ?_))
  · rw [h (w, v) (Or.inl hw)]
  · exact forall₂_congr fun s hs => by rw [h (v, s) (Or.inr hs)]

lemma Uset_dep {x y : St n} (h : ∀ i ∈ Kin S, x i = y i) : Uset S x = Uset S y := by
  ext v
  simp only [mem_Uset, inU]
  exact and_congr_right fun _ => forall₂_congr fun s hs => by rw [h (s, v) (Or.inl hs)]

lemma Uset_sub (x : St n) : Uset S x ⊆ Sᶜ := fun v hv => mem_compl.2 (mem_Uset.1 hv).1

/-- No arrow from `v` to the points of `Q` (a union bound over `v ∈ Sᶜ`). -/
lemma pr_noArrow_le (Q : Finset (Fin n)) :
    pr (1 / 2) (fun x : St n => ∃ v ∈ Sᶜ, ∀ u ∈ Q, x (v, u) = false) ≤
      n * (1 / 2) ^ Q.card := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  refine (pr_exists_le hp hp1 _ _).trans ?_
  have : ∀ v ∈ Sᶜ, pr (1 / 2) (fun x : St n => ∀ u ∈ Q, x (v, u) = false) = (1 / 2) ^ Q.card :=
    fun v _ => by
      have := s055_pr_noSee (p := (1 / 2 : ℝ)) v Q
      rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at this
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc (Sᶜ.card : ℝ) ≤ (univ : Finset (Fin n)).card := by exact_mod_cast card_le_univ _
    _ = n := by simp

lemma dep_noArrow (Q : Finset (Fin n)) (hQ : Q ⊆ Sᶜ) :
    Modal.Random.DependsOn (fun x : St n => ∃ v ∈ Sᶜ, ∀ u ∈ Q, x (v, u) = false) (Kin S)ᶜ := by
  intro x y h
  show (∃ v ∈ Sᶜ, ∀ u ∈ Q, x (v, u) = false) ↔ (∃ v ∈ Sᶜ, ∀ u ∈ Q, y (v, u) = false)
  refine exists_congr fun v => and_congr_right fun hv => forall₂_congr fun u hu => ?_
  have : (v, u) ∈ (Kin S)ᶜ := by
    simp only [Kin, Set.mem_compl_iff, Set.mem_setOf_eq, not_or]
    exact ⟨mem_compl.1 hv, mem_compl.1 (hQ hu)⟩
  rw [h _ this]

/-- `P(D ∧ |U| ≥ m ∧ some v ∉ S misses U) ≤ P(D) n 2^{-m}`. -/
lemma pr_F3 (hw : w ∈ S) (m : ℕ) :
    pr (1 / 2) (fun x => Dev S w x ∧ m ≤ (Uset S x).card ∧
      ∃ v ∈ Sᶜ, ∀ u ∈ Uset S x, x (v, u) = false) ≤
      pr (1 / 2) (Dev S w) * (n * (1 / 2) ^ m) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have key := s055_pr_condition_mul hp hp1 (K := Kin S) (Dev S w) (dep_Dev hw) (Uset S)
    (fun x y h => Uset_dep h) (fun Q => m ≤ Q.card ∧ Q ⊆ Sᶜ)
    (fun Q x => ∃ v ∈ Sᶜ, ∀ u ∈ Q, x (v, u) = false)
    (fun Q hQ => dep_noArrow Q hQ.2) (ε := n * (1 / 2) ^ m) (by positivity)
    (fun Q hQ => (pr_noArrow_le Q).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hQ.1) (by positivity)))
  refine le_trans (pr_mono hp hp1 fun x hx => ?_) key
  exact ⟨hx.1, ⟨hx.2.1, Uset_sub x⟩, hx.2.2⟩

/-- `P(D ∧ |U| ≤ M ∧ some v ∉ S misses T) ≤ P(D) n 2^{-(N-M)}`. -/
lemma pr_F4 (hw : w ∈ S) (M : ℕ) :
    pr (1 / 2) (fun x => Dev S w x ∧ (Uset S x).card ≤ M ∧
      ∃ v ∈ Sᶜ, ∀ t ∈ Sᶜ \ Uset S x, x (v, t) = false) ≤
      pr (1 / 2) (Dev S w) * (n * (1 / 2) ^ (Sᶜ.card - M)) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have key := s055_pr_condition_mul hp hp1 (K := Kin S) (Dev S w) (dep_Dev hw) (Uset S)
    (fun x y h => Uset_dep h) (fun Q => Q.card ≤ M ∧ Q ⊆ Sᶜ)
    (fun Q x => ∃ v ∈ Sᶜ, ∀ t ∈ Sᶜ \ Q, x (v, t) = false)
    (fun Q _ => dep_noArrow (Sᶜ \ Q) sdiff_subset) (ε := n * (1 / 2) ^ (Sᶜ.card - M))
    (by positivity)
    (fun Q hQ => (pr_noArrow_le (Sᶜ \ Q)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (by rw [card_sdiff_of_subset hQ.2]; omega)) (by positivity)))
  refine le_trans (pr_mono hp hp1 fun x hx => ?_) key
  exact ⟨hx.1, ⟨hx.2.1, Uset_sub x⟩, hx.2.2⟩

/-- `P(D ∧ some s ∈ S has no arrow out of S) ≤ P(D) k (1/(2β))^N`. -/
lemma pr_F5 (hw : w ∈ S) :
    pr (1 / 2) (fun x => Dev S w x ∧ ∃ s0 ∈ S, ∀ v ∈ Sᶜ, x (s0, v) = false) ≤
      pr (1 / 2) (Dev S w) * (S.card * (1 / (2 * beta S.card)) ^ Sᶜ.card) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hb := beta_pos S.card
  calc pr (1 / 2) (fun x => Dev S w x ∧ ∃ s0 ∈ S, ∀ v ∈ Sᶜ, x (s0, v) = false)
      ≤ pr (1 / 2) (fun x => ∃ s0 ∈ S, Dev S w x ∧ ∀ v ∈ Sᶜ, x (s0, v) = false) :=
        pr_mono hp hp1 fun x ⟨h1, s0, hs0, h2⟩ => ⟨s0, hs0, h1, h2⟩
    _ ≤ ∑ s0 ∈ S, pr (1 / 2) (fun x => Dev S w x ∧ ∀ v ∈ Sᶜ, x (s0, v) = false) :=
        pr_exists_le hp hp1 _ _
    _ ≤ ∑ _s0 ∈ S, (1 / 2) ^ (S.card ^ 2) * (1 / 2) ^ Sᶜ.card := by
        refine Finset.sum_le_sum fun s0 hs0 => ?_
        rw [pr_congr (B := fun x => Ain S x ∧ ∀ v ∈ Sᶜ, cond S w v x ∧ x (s0, v) = false)
          (fun x => by simp only [Dev]; constructor
                       · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, fun v hv => ⟨h2 v hv, h3 v hv⟩⟩
                       · rintro ⟨h1, h2⟩
                         exact ⟨⟨h1, fun v hv => (h2 v hv).1⟩, fun v hv => (h2 v hv).2⟩)]
        rw [pr_prod S _ (fun v _ =>
          ((dep_cond hw v).and (dep_col s0 hs0 v)).mono (Set.union_subset le_rfl le_rfl))]
        gcongr
        rw [← Finset.prod_const]
        refine Finset.prod_le_prod₀ (fun v _ => pr_nonneg hp hp1 _) fun v _ => ?_
        refine (pr_mono hp hp1 fun x hx => hx.2).trans (le_of_eq ?_)
        rw [pr_congr (B := fun x : St n => ∀ i ∈ ({(s0, v)} : Finset _), x i = false)
          (fun x => by simp), pr_allFalse]
        norm_num
    _ = pr (1 / 2) (Dev S w) * (S.card * (1 / (2 * beta S.card)) ^ Sᶜ.card) := by
        have hC : (1 / (2 * beta S.card)) ^ Sᶜ.card * beta S.card ^ Sᶜ.card =
            (1 / 2) ^ Sᶜ.card := by
          rw [← mul_pow]; congr 1; field_simp
        rw [pr_Dev hw, Finset.sum_const, nsmul_eq_mul]
        linear_combination (-((S.card : ℝ) * (1 / 2 : ℝ) ^ (S.card ^ 2))) * hC

open Classical in
/-- **The conditions `G` given `D`.** -/
theorem pr_bad_le (hw : w ∈ S) (m M : ℕ)
    (hm : (m : ℝ) < Sᶜ.card * piK S.card)
    (hM : 2 * (Sᶜ.card * piK S.card) - m ≤ M) :
    pr (1 / 2) (fun x => Dev S w x ∧ ¬ Gev S x) ≤ pr (1 / 2) (Dev S w) *
      ((Sᶜ.card * piK S.card) / (Sᶜ.card * piK S.card - m) ^ 2 + n * (1 / 2) ^ m +
        n * (1 / 2) ^ (Sᶜ.card - M) + S.card * (1 / (2 * beta S.card)) ^ Sᶜ.card) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set μ := (Sᶜ.card : ℝ) * piK S.card with hμ
  have hpi0 : 0 ≤ piK S.card := div_nonneg (by positivity) (beta_pos _).le
  have hs : 0 < μ - m := by linarith
  -- Chebyshev
  have hC := s207_cheb (Sᶜ) (Dev S w) (fun v x => inU S v x) hpi0
    (fun v hv => pr_Dev_inU_one hw hv)
    (fun v hv v' hv' h => pr_Dev_inU_two hw hv hv' h) hs
  have hUcard : ∀ x, (Uset S x).card = (Sᶜ.filter fun v => inU S v x).card := by
    intro x; simp only [Uset]
  -- the decomposition
  have hsplit : ∀ x, (Dev S w x ∧ ¬ Gev S x) →
      ((Dev S w x ∧ μ - m ≤ |((Sᶜ.filter fun v => inU S v x).card : ℝ) - Sᶜ.card * piK S.card|) ∨
       (Dev S w x ∧ m ≤ (Uset S x).card ∧ ∃ v ∈ Sᶜ, ∀ u ∈ Uset S x, x (v, u) = false)) ∨
      ((Dev S w x ∧ (Uset S x).card ≤ M ∧ ∃ v ∈ Sᶜ, ∀ t ∈ Sᶜ \ Uset S x, x (v, t) = false) ∨
       (Dev S w x ∧ ∃ s0 ∈ S, ∀ v ∈ Sᶜ, x (s0, v) = false)) := by
    rintro x ⟨hD, hG⟩
    by_cases hdev : μ - m ≤ |((Sᶜ.filter fun v => inU S v x).card : ℝ) - Sᶜ.card * piK S.card|
    · exact Or.inl (Or.inl ⟨hD, hdev⟩)
    push Not at hdev
    rw [← hUcard, ← hμ] at hdev
    have habs := abs_lt.1 hdev
    have hlo : m ≤ (Uset S x).card := by
      have : (m : ℝ) < (Uset S x).card := by linarith [habs.1]
      exact_mod_cast this.le
    have hhi : (Uset S x).card ≤ M := by
      have : ((Uset S x).card : ℝ) < M := by linarith [habs.2]
      exact_mod_cast this.le
    simp only [Gev, not_and_or, not_forall, not_exists, exists_prop] at hG
    rcases hG with hG | hG
    · obtain ⟨v, hv, hno⟩ := hG
      refine Or.inl (Or.inr ⟨hD, hlo, v, hv, fun u hu => ?_⟩)
      rcases hno u with h | h
      · exact absurd hu h
      · simpa using h
    · obtain ⟨v, hno⟩ := hG
      by_cases hvS : v ∈ S
      · refine Or.inr (Or.inr ⟨hD, v, hvS, fun v' hv' => ?_⟩)
        by_contra hx
        have hx' : x (v, v') = true := by simpa using hx
        have hT : v' ∈ Tset S x := mem_Tset.2 ⟨mem_compl.1 hv', fun hU => by
          have := hU v hvS; rw [this] at hx'; exact Bool.noConfusion hx'⟩
        rcases hno v' with h | h
        · exact h hT
        · exact h hx'
      · refine Or.inr (Or.inl ⟨hD, hhi, v, mem_compl.2 hvS, fun t ht => ?_⟩)
        have ht' : t ∈ Tset S x := by
          rw [mem_sdiff] at ht
          exact mem_Tset.2 ⟨mem_compl.1 ht.1, fun h => ht.2 (mem_Uset.2 ⟨mem_compl.1 ht.1, h⟩)⟩
        rcases hno t with h | h
        · exact absurd ht' h
        · simpa using h
  refine (pr_mono hp hp1 hsplit).trans ?_
  refine (pr_or_le hp hp1 _ _).trans ?_
  have h12 := (pr_or_le hp hp1 _ _).trans (add_le_add hC (pr_F3 hw m))
  have h34 := (pr_or_le hp hp1 _ _).trans (add_le_add (pr_F4 hw M) (pr_F5 hw))
  have : pr (1 / 2) (Dev S w) * (Sᶜ.card * piK S.card / (μ - m) ^ 2) =
      pr (1 / 2) (Dev S w) * (μ / (μ - m) ^ 2) := by rw [hμ]
  rw [this] at h12
  nlinarith [h12, h34]

end Modal.S207
