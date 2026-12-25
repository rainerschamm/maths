import Maths.Statements.S199cE4

/-!
# S199(c), the congruences in which the special points are blocks (monograph Theorem 10.41(c))

With the notation of `Maths/Statements/S199cOmega.lean` and `S199cConf.lean`. A *witness*
is a non-empty set `U ⊆ W₀` with a map `t` that sends each `u ∈ U` to `none` or to a point
`t u ∈ W₀ ∖ U` (`s199cT U`). Its set `Q` (`s199cQ U t`) is the set of the non-coordinates
(`q ≥ h`) outside `U` and outside the image of `t`; its event (`s199cEv U t`): every `u ∈ U` has
an arrow to every `q ∈ Q` if `t u = none`, and the same arrows to `Q` as `t u` otherwise.
In the final count a congruence with the special points as blocks, at least two blocks and a
block with two points gives a witness (`U` the points that are with `x` or are not the least of
their block, `t` the least point of the block); this is the book's `D`, `r_P` and `Q'`.

* `s199c_pr_copy`: `pr(event of (U, t)) = 2^{-|U| |Q|}` (the book's "conditioning on the arrows
  of the points `r_P`").
* `s199c_card_Q`: `|Q| ≥ s - h` and `|Q| ≥ k - h - 2|U|` (the book's `σ ≥ K₀` and
  `σ = k - d - h`, with `d ≤ 2|U|`).
* `s199c_pr_wit`: if `32 k (k+1) 2^h 4^u ≤ 2^k` for all `8u ≤ k` and `2^13 (k+1) ≤ 2^{s-h}`,
  then `pr(Ω_c ∧ some witness event) ≤ pr(Ω_c)/31`, and `s199c_pr_wit_avg` the same for `Ω`.

**Proof.** The union bound over the witnesses: at most `(k+1)^{|U|}` maps `t` for each `U`; with
`|U| = u` a term is at most `C(n₀, u) (k+1)^u 2^{-u max(s-h, k-h-2u)} ≤ 32^{-u}` (for `8u ≤ k` by
`C(n₀,u) ≤ k^u` and the first hypothesis, for `8u > k` by `C(n₀,u) ≤ 2^k < 2^{8u}` and the
second), and `∑_{u ≥ 1} 32^{-u} = 1/31`. This replaces the book's count by `d, d_P, b` and the
computation of regime 1 of Theorem 189(b); the event of a witness is independent of `Ω_c` as its
arrows go from `W₀` to non-coordinates.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Modal.Random

variable {k s h : ℕ} {cvB : ℕ → Fin h → Bool}

open Classical in
/-- The set `Q` of a witness. -/
noncomputable def s199cQ (h : ℕ) (U : Finset (Fin k)) (t : Fin k → Option (Fin k)) :
    Finset (Fin k) :=
  univ.filter fun q => h ≤ q.val ∧ q ∉ U ∧ ∀ u ∈ U, t u ≠ some q

/-- The event of a witness. -/
def s199cEv (h : ℕ) (U : Finset (Fin k)) (t : Fin k → Option (Fin k))
    (e : Fin k × Fin k → Bool) : Prop :=
  ∀ u ∈ U, ∀ q ∈ s199cQ h U t, e (u, q) = (t u).elim true fun r => e (r, q)

open Classical in
/-- The maps `t` of a witness with set `U`. -/
noncomputable def s199cT (s : ℕ) (U : Finset (Fin k)) : Finset (Fin k → Option (Fin k)) :=
  Fintype.piFinset fun v => if v ∈ U then insertNone (s199cW0 s \ U) else {none}

/-- Some witness event holds. -/
def s199cWit (s h : ℕ) (e : Fin k × Fin k → Bool) : Prop :=
  ∃ U ∈ (s199cW0 (k := k) s).powerset.filter Finset.Nonempty, ∃ t ∈ s199cT s U,
    s199cEv h U t e

/-- **The probability of a witness event**: `2^{-|U| |Q|}`. -/
lemma s199c_pr_copy (U Q : Finset (Fin k)) (t : Fin k → Option (Fin k))
    (ht : ∀ u ∈ U, ∀ r, t u = some r → r ∉ U) :
    pr (1 / 2) (fun e => ∀ u ∈ U, ∀ q ∈ Q, e (u, q) = (t u).elim true fun r => e (r, q)) =
      (1 / 2 : ℝ) ^ (U.card * Q.card) := by
  classical
  let g : (Fin k × Fin k → Bool) → (Fin k → Fin k → Bool) :=
    fun e r q => if r ∉ U then e (r, q) else false
  rw [s199_pr_partition g]
  have hterm : ∀ ρ : Fin k → Fin k → Bool, pr (1 / 2) (fun e => g e = ρ ∧
      ∀ u ∈ U, ∀ q ∈ Q, e (u, q) = (t u).elim true fun r => e (r, q)) =
      pr (1 / 2) (fun e => g e = ρ) * (1 / 2 : ℝ) ^ (U.card * Q.card) := by
    intro ρ
    have hiff : ∀ e : Fin k × Fin k → Bool, (g e = ρ ∧
        ∀ u ∈ U, ∀ q ∈ Q, e (u, q) = (t u).elim true fun r => e (r, q)) ↔
        (g e = ρ ∧ ∀ p ∈ U ×ˢ Q, e (id p) = (t p.1).elim true fun r => ρ r p.2) := by
      intro e
      refine and_congr_right fun hg => ?_
      have hρ : ∀ u ∈ U, ∀ q, (t u).elim true (fun r => e (r, q)) =
          (t u).elim true fun r => ρ r q := by
        intro u hu q
        cases htu : t u with
        | none => rfl
        | some r =>
          have hr := ht u hu r htu
          simp only [Option.elim]
          rw [← hg]
          simp [g, hr]
      constructor
      · intro H p hp
        obtain ⟨h1, h2⟩ := mem_product.1 hp
        rw [id, H p.1 h1 p.2 h2, hρ p.1 h1]
      · intro H u hu q hq
        rw [hρ u hu, ← H (u, q) (mem_product.2 ⟨hu, hq⟩)]
        rfl
    rw [pr_congr hiff, pr_and (K := {p | p.1 ∉ U}) (K' := ((U ×ˢ Q : Finset _) : Set _))]
    · rw [s199_pr_forall_single (U ×ˢ Q) id (fun _ _ _ _ h => h), card_product]
    · intro e e' he
      have : g e = g e' := by
        funext r q
        by_cases hr : r ∈ U
        · simp [g, hr]
        · simp only [g, hr, not_false_eq_true, ↓reduceIte]
          exact he (r, q) hr
      change g e = ρ ↔ g e' = ρ
      rw [this]
    · intro e e' he
      refine forall₂_congr fun p hp => ?_
      change e p = _ ↔ e' p = _
      rw [he p hp]
    · rw [Set.disjoint_left]
      intro p hp hp'
      exact hp (mem_product.1 (mem_coe.1 hp')).1
  rw [sum_congr rfl fun ρ _ => hterm ρ, ← sum_mul]
  have h1 : ∑ ρ : Fin k → Fin k → Bool, pr (1 / 2) (fun e => g e = ρ) = 1 := by
    have := s199_pr_partition (p := (1 / 2 : ℝ)) g (fun _ => True)
    rw [pr_true] at this
    refine Eq.trans ?_ this.symm
    exact sum_congr rfl fun ρ _ => pr_congr fun e => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  rw [h1, one_mul]

lemma s199c_mem_T {U : Finset (Fin k)} {t : Fin k → Option (Fin k)} (ht : t ∈ s199cT s U)
    {u : Fin k} (hu : u ∈ U) {r : Fin k} (hr : t u = some r) : r ∈ s199cW0 s ∧ r ∉ U := by
  classical
  have := Fintype.mem_piFinset.1 ht u
  rw [ite_eq_left hu, hr] at this
  exact mem_sdiff.1 ((mem_insertNone.1 this) r rfl)

/-- **The size of `Q`**: at least `s - h` and at least `k - h - 2|U|`. -/
lemma s199c_card_Q (hhs : h < s) (hs : s ≤ k) {U : Finset (Fin k)} (hU : U ⊆ s199cW0 s)
    {t : Fin k → Option (Fin k)} (ht : t ∈ s199cT s U) :
    s - h ≤ (s199cQ h U t).card ∧ k - h - 2 * U.card ≤ (s199cQ h U t).card := by
  classical
  constructor
  · have hsub : (univ.filter fun q : Fin k => h ≤ q.val ∧ q.val < s) ⊆ s199cQ h U t := by
      intro q hq
      have hq' := (mem_filter.1 hq).2
      refine mem_filter.2 ⟨mem_univ _, hq'.1, fun hqU => ?_, fun u hu htu => ?_⟩
      · have := (mem_filter.1 (hU hqU)).2; omega
      · have := (mem_filter.1 (s199c_mem_T ht hu htu).1).2; omega
    refine le_trans (le_of_eq ?_) (card_le_card hsub)
    rw [s199c_card_fin (fun i => h ≤ i ∧ i < s)]
    have : (range k).filter (fun i => h ≤ i ∧ i < s) = Ico h s := by
      ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
    rw [this, Nat.card_Ico]
  · let H := (univ : Finset (Fin k)).filter fun q => h ≤ q.val
    let I := U.biUnion fun u => (t u).toFinset
    have hH : H.card = k - h := by
      rw [s199c_card_fin (fun i => h ≤ i)]
      have : (range k).filter (fun i => h ≤ i) = Ico h k := by
        ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
      rw [this, Nat.card_Ico]
    have hI : I.card ≤ U.card := by
      refine card_biUnion_le.trans ?_
      calc ∑ u ∈ U, (t u).toFinset.card ≤ ∑ _u ∈ U, 1 :=
            sum_le_sum fun u _ => by cases t u <;> simp
        _ = U.card := by simp
    have hsub : H \ (U ∪ I) ⊆ s199cQ h U t := by
      intro q hq
      obtain ⟨hqH, hqUI⟩ := mem_sdiff.1 hq
      refine mem_filter.2 ⟨mem_univ _, (mem_filter.1 hqH).2, fun h' => hqUI (mem_union_left _ h'),
        fun u hu htu => hqUI (mem_union_right _ (mem_biUnion.2 ⟨u, hu, ?_⟩))⟩
      rw [htu]; simp
    have h1 := le_card_sdiff (U ∪ I) H
    have h2 := card_union_le U I
    have h3 := card_le_card hsub
    omega

lemma s199c_card_T (U : Finset (Fin k)) : (s199cT s U).card ≤ (k + 1) ^ U.card := by
  classical
  unfold s199cT
  rw [Fintype.card_piFinset]
  have : ∀ v, (if v ∈ U then insertNone (s199cW0 (k := k) s \ U) else {none}).card =
      if v ∈ U then (s199cW0 (k := k) s \ U).card + 1 else 1 := by
    intro v; split_ifs <;> simp
  rw [prod_congr rfl fun v _ => this v, prod_ite_mem, univ_inter, prod_const]
  refine Nat.pow_le_pow_left ?_ _
  have := card_le_univ (s199cW0 (k := k) s \ U)
  rw [Fintype.card_fin] at this
  omega

/-- The per-size bound of the union bound. -/
lemma s199c_term (hs : s ≤ k)
    (hC1 : ∀ u, 8 * u ≤ k → 32 * k * (k + 1) * 2 ^ h * 4 ^ u ≤ 2 ^ k)
    (hC2 : 2 ^ 13 * (k + 1) ≤ 2 ^ (s - h)) {u : ℕ} (hu : 1 ≤ u) (M : ℕ)
    (hM1 : s - h ≤ M) (hM2 : k - h - 2 * u ≤ M) :
    ((k - s).choose u : ℝ) * ((k + 1 : ℝ) ^ u * (1 / 2 : ℝ) ^ (u * M)) ≤ (1 / 32 : ℝ) ^ u := by
  rcases Nat.lt_or_ge k (8 * u) with hbig | hsmall
  · -- `8u > k`: `C(n₀,u) ≤ 2^k ≤ 256^u` and `M ≥ s - h`
    have hch : ((k - s).choose u : ℝ) ≤ 256 ^ u := by
      have h1 : (k - s).choose u ≤ 2 ^ k :=
        (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h2 : 2 ^ k ≤ 256 ^ u := by
        rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast h1.trans h2
    have hM : (1 / 2 : ℝ) ^ (u * M) ≤ ((1 / 2 : ℝ) ^ (s - h)) ^ u := by
      rw [← pow_mul, mul_comm]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_right u hM1)
    have hbase : (256 : ℝ) * ((k + 1) * (1 / 2) ^ (s - h)) ≤ 1 / 32 := by
      have : ((2 ^ 13 * (k + 1) : ℕ) : ℝ) ≤ ((2 ^ (s - h) : ℕ) : ℝ) := by exact_mod_cast hC2
      push_cast at this
      rw [one_div_pow]
      have hp : (0 : ℝ) < 2 ^ (s - h) := by positivity
      rw [show (256 : ℝ) * ((k + 1) * (1 / 2 ^ (s - h))) = 256 * (k + 1) / 2 ^ (s - h) by ring,
        div_le_iff₀ hp]
      nlinarith
    calc ((k - s).choose u : ℝ) * ((k + 1 : ℝ) ^ u * (1 / 2 : ℝ) ^ (u * M))
        ≤ 256 ^ u * ((k + 1 : ℝ) ^ u * ((1 / 2 : ℝ) ^ (s - h)) ^ u) := by
          gcongr
      _ = (256 * ((k + 1) * (1 / 2) ^ (s - h))) ^ u := by rw [mul_pow, mul_pow]
      _ ≤ (1 / 32 : ℝ) ^ u := pow_le_pow_left₀ (by positivity) hbase u
  · -- `8u ≤ k`: `C(n₀,u) ≤ k^u` and `M ≥ k - h - 2u`
    have hch : ((k - s).choose u : ℝ) ≤ (k : ℝ) ^ u := by
      have := (Nat.choose_le_pow (k - s) u).trans (Nat.pow_le_pow_left (Nat.sub_le k s) u)
      exact_mod_cast this
    have hkh : h + 2 * u ≤ k := by
      have h1 := hC1 u hsmall
      have hk1 : 1 ≤ k := by omega
      have h2 : 2 ^ (h + 2 * u) ≤ 32 * k * (k + 1) * 2 ^ h * 4 ^ u := by
        rw [pow_add, pow_mul]
        norm_num
        nlinarith [Nat.one_le_two_pow (n := h), Nat.one_le_pow u 4 (by norm_num)]
      exact (Nat.pow_le_pow_iff_right (by norm_num)).1 (h2.trans h1)
    have hM : (1 / 2 : ℝ) ^ (u * M) ≤ ((1 / 2 : ℝ) ^ (k - h - 2 * u)) ^ u := by
      rw [← pow_mul, mul_comm]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_right u hM2)
    have hbase : (k : ℝ) * ((k + 1) * (1 / 2) ^ (k - h - 2 * u)) ≤ 1 / 32 := by
      have := hC1 u hsmall
      have : ((32 * k * (k + 1) * 2 ^ h * 4 ^ u : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at this
      have h4 : (4 : ℝ) ^ u = 2 ^ (2 * u) := by rw [pow_mul]; norm_num
      have h2k : (2 : ℝ) ^ k = 2 ^ (k - h - 2 * u) * 2 ^ h * 2 ^ (2 * u) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [h4, h2k] at this
      rw [one_div_pow]
      have hp : (0 : ℝ) < 2 ^ (k - h - 2 * u) := by positivity
      have hp2 : (0 : ℝ) < 2 ^ h * 2 ^ (2 * u) := by positivity
      rw [show (k : ℝ) * ((k + 1) * (1 / 2 ^ (k - h - 2 * u))) =
        k * (k + 1) / 2 ^ (k - h - 2 * u) by ring, div_le_iff₀ hp]
      nlinarith
    calc ((k - s).choose u : ℝ) * ((k + 1 : ℝ) ^ u * (1 / 2 : ℝ) ^ (u * M))
        ≤ (k : ℝ) ^ u * ((k + 1 : ℝ) ^ u * ((1 / 2 : ℝ) ^ (k - h - 2 * u)) ^ u) := by
          gcongr
      _ = (k * ((k + 1) * (1 / 2) ^ (k - h - 2 * u))) ^ u := by rw [mul_pow, mul_pow]
      _ ≤ (1 / 32 : ℝ) ^ u := pow_le_pow_left₀ (by positivity) hbase u

/-- **The union bound over the witnesses**: `pr(Ω_c ∧ some witness event) ≤ pr(Ω_c)/31`. -/
theorem s199c_pr_wit (hk : h ≤ k) (hhs : h < s) (hs : s ≤ k)
    (hC1 : ∀ u, 8 * u ≤ k → 32 * k * (k + 1) * 2 ^ h * 4 ^ u ≤ 2 ^ k)
    (hC2 : 2 ^ 13 * (k + 1) ≤ 2 ^ (s - h)) (c : Fin k → Fin h → Bool) :
    pr (1 / 2) (fun e => s199cA s cvB hk c e ∧ s199cWit s h e) ≤
      1 / 31 * pr (1 / 2) (s199cA s cvB hk c) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set PA := pr (1 / 2) (s199cA s cvB hk c)
  have hPA : 0 ≤ PA := pr_nonneg hp hp1 _
  let 𝒰 := (s199cW0 (k := k) s).powerset.filter Finset.Nonempty
  -- one witness
  have hone : ∀ U ∈ 𝒰, ∀ t ∈ s199cT s U, pr (1 / 2) (fun e => s199cA s cvB hk c e ∧
      s199cEv h U t e) = PA * (1 / 2 : ℝ) ^ (U.card * (s199cQ h U t).card) := by
    intro U hU t ht
    have hUW : U ⊆ s199cW0 s := mem_powerset.1 (mem_filter.1 hU).1
    rw [s199c_pr_A_and hk c (K' := {p | s ≤ p.1.val ∧ h ≤ p.2.val})]
    · unfold s199cEv
      rw [s199c_pr_copy U _ t fun u hu r hr => (s199c_mem_T ht hu hr).2]
    · intro e e' he
      refine forall₂_congr fun u hu => forall₂_congr fun q hq => ?_
      have hq' : h ≤ q.val := (mem_filter.1 hq).2.1
      have hus : s ≤ u.val := (mem_filter.1 (hUW hu)).2
      rw [he (u, q) ⟨hus, hq'⟩]
      cases htu : t u with
      | none => rfl
      | some r =>
        have hrs : s ≤ r.val := (mem_filter.1 (s199c_mem_T ht hu htu).1).2
        simp only [Option.elim]
        rw [he (r, q) ⟨hrs, hq'⟩]
    · rw [Set.disjoint_left]
      rintro q hq ⟨hq1, hq2⟩
      rcases hq with ((hq | hq) | hq) | hq
      · have : q.1.val = 0 := hq; omega
      · have : q.1.val < s := hq.2.1; omega
      · have : q.2.val < h := hq.2; omega
      · have : q.1.val < s := hq.2.1; omega
  -- the sum for one `U`
  have hU1 : ∀ U ∈ 𝒰, ∑ t ∈ s199cT s U, PA * (1 / 2 : ℝ) ^ (U.card * (s199cQ h U t).card) ≤
      PA * ((k + 1 : ℝ) ^ U.card * (1 / 2 : ℝ) ^ (U.card * max (s - h) (k - h - 2 * U.card))) := by
    intro U hU
    have hUW : U ⊆ s199cW0 s := mem_powerset.1 (mem_filter.1 hU).1
    calc ∑ t ∈ s199cT s U, PA * (1 / 2 : ℝ) ^ (U.card * (s199cQ h U t).card)
        ≤ ∑ _t ∈ s199cT s U, PA * (1 / 2 : ℝ) ^ (U.card * max (s - h) (k - h - 2 * U.card)) := by
          refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_left _ ?_)) hPA
          obtain ⟨h1, h2⟩ := s199c_card_Q hhs hs hUW ht
          exact max_le h1 h2
      _ = (s199cT s U).card * (PA * (1 / 2 : ℝ) ^ (U.card * max (s - h) (k - h - 2 * U.card))) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (k + 1 : ℝ) ^ U.card * (PA * (1 / 2 : ℝ) ^ (U.card *
            max (s - h) (k - h - 2 * U.card))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast s199c_card_T U
      _ = _ := by ring
  -- the sum over the sizes
  let G : ℕ → ℝ := fun u => if 1 ≤ u then
    (k + 1 : ℝ) ^ u * (1 / 2 : ℝ) ^ (u * max (s - h) (k - h - 2 * u)) else 0
  have hsumU : ∑ U ∈ 𝒰, (k + 1 : ℝ) ^ U.card *
      (1 / 2 : ℝ) ^ (U.card * max (s - h) (k - h - 2 * U.card)) ≤ 1 / 31 := by
    have h1 : ∑ U ∈ 𝒰, (k + 1 : ℝ) ^ U.card *
        (1 / 2 : ℝ) ^ (U.card * max (s - h) (k - h - 2 * U.card)) =
        ∑ U ∈ (s199cW0 (k := k) s).powerset, G U.card := by
      rw [sum_filter]
      refine sum_congr rfl fun U _ => ?_
      simp only [G, Nat.one_le_iff_ne_zero, ne_eq, card_eq_zero, ← not_nonempty_iff_eq_empty,
        not_not]
    rw [h1, sum_powerset_apply_card, s199c_card_W0]
    have h2 : ∀ u ∈ range (k - s + 1), (k - s).choose u • G u ≤
        if 1 ≤ u then (1 / 32 : ℝ) ^ u else 0 := by
      intro u _
      simp only [G, nsmul_eq_mul]
      split_ifs with hu
      · exact s199c_term hs hC1 hC2 hu _ (le_max_left _ _) (le_max_right _ _)
      · simp
    refine (sum_le_sum h2).trans ?_
    have h3 : ∑ u ∈ range (k - s + 1), (if 1 ≤ u then (1 / 32 : ℝ) ^ u else 0) =
        ∑ u ∈ range (k - s + 1), (1 / 32 : ℝ) ^ u - 1 := by
      rw [sum_range_succ', sum_range_succ']
      simp
    rw [h3, geom_sum_eq (by norm_num)]
    have : (0 : ℝ) ≤ (1 / 32) ^ (k - s + 1) := by positivity
    rw [div_sub_one (by norm_num)]
    rw [div_le_iff_of_neg (by norm_num)]
    nlinarith
  calc pr (1 / 2) (fun e => s199cA s cvB hk c e ∧ s199cWit s h e)
      ≤ pr (1 / 2) (fun e => ∃ U ∈ 𝒰, ∃ t ∈ s199cT s U,
          s199cA s cvB hk c e ∧ s199cEv h U t e) :=
        pr_mono hp hp1 fun e ⟨he, U, hU, t, ht, hev⟩ => ⟨U, hU, t, ht, he, hev⟩
    _ ≤ ∑ U ∈ 𝒰, pr (1 / 2) (fun e => ∃ t ∈ s199cT s U,
          s199cA s cvB hk c e ∧ s199cEv h U t e) := pr_exists_le hp hp1 _ _
    _ ≤ ∑ U ∈ 𝒰, ∑ t ∈ s199cT s U, PA * (1 / 2 : ℝ) ^ (U.card * (s199cQ h U t).card) := by
        refine sum_le_sum fun U hU => (pr_exists_le hp hp1 _ _).trans (le_of_eq ?_)
        exact sum_congr rfl fun t ht => hone U hU t ht
    _ ≤ ∑ U ∈ 𝒰, PA * ((k + 1 : ℝ) ^ U.card *
          (1 / 2 : ℝ) ^ (U.card * max (s - h) (k - h - 2 * U.card))) := sum_le_sum hU1
    _ = PA * ∑ U ∈ 𝒰, (k + 1 : ℝ) ^ U.card *
          (1 / 2 : ℝ) ^ (U.card * max (s - h) (k - h - 2 * U.card)) := by rw [mul_sum]
    _ ≤ PA * (1 / 31) := mul_le_mul_of_nonneg_left hsumU hPA
    _ = 1 / 31 * PA := mul_comm _ _

/-- **The witnesses, averaged**: `pr(Ω ∧ good ∧ some witness event) ≤ pr(Ω)/31`. -/
theorem s199c_pr_wit_avg (hk : h ≤ k) (hhs : h < s) (hs : s ≤ k)
    (hC1 : ∀ u, 8 * u ≤ k → 32 * k * (k + 1) * 2 ^ h * 4 ^ u ≤ 2 ^ k)
    (hC2 : 2 ^ 13 * (k + 1) ≤ 2 ^ (s - h)) (G : (Fin k → Fin h → Bool) → Prop) :
    pr (1 / 2) (fun e => s199cΩ s cvB hk e ∧ G (s199cConf s hk e) ∧ s199cWit s h e) ≤
      1 / 31 * pr (1 / 2) (s199cΩ s cvB hk) :=
  s199c_cond_bound hk G _ (by norm_num) fun c _ => s199c_pr_wit hk hhs hs hC1 hC2 c

end Modal
