import Maths.Statements.S199a
import Maths.Statements.S199Weight

/-!
# S199(b) (monograph Theorem 10.41(b), `thm:simple-share`): the upper bound for the simple frames

Labelled frames with `k` non-central points are the maps `e : Fin k × Fin k → Bool` read by
`s198Frame` (central point `none`); `S_k = s198S k` is the number of simple ones
(`Maths/Statements/S198.lean`).

**Theorem 199(b).** For `m ≥ 1` and `k - m > 2^m`,
`S_k ≤ k^{m+1} 2^{m(m+1)/2} ((2 + 4^{-m})/3)^{k-m-1} 2^{k(k-1)}`.

* `S199b`: this bound, for every `m` with `m + 2^m < k` (also `m = 0`), in `ℝ`.
* `s199E w q`: the event of the count, for distinct points `w 0, …, w m` (`w 0` the point
  without arrows) and initial segments `q j ∈ {0,1}^{j+1}` (`j < m`): row `w 0` is empty, and for
  every `u` outside the `w i` and every `j < m`, if the arrows of `u` to `w 0, …, w j` are `q j`,
  then `w (j+1)` has no arrow to `u`.
* `s199_pr_E`: its probability at `p = 1/2` is `2^{-k} (2^{-m} ∑_s 2^{-c(s)})^{k-m-1}`
  (exactly, by independence); `s199_pr_E_le`: at most `2^{-k} ((2 + 4^{-m})/3)^{k-m-1}` (the weight
  lemma, `s199_weight`).
* `s199_simple_E`: every simple labelled frame lies in some `s199E w q` with `w` injective
  (Theorem 199(a), `S199a`, with Lemma 10.38 for `w 0`).

**Proof.** The book's: the union bound over the `w` (at most `k^{m+1}` maps) and the `q` (exactly
`2^{m(m+1)/2}`), with the probability of one event computed with `pr` at `p = 1/2`
(`Maths/Random/Indep.lean`; the count is the probability times `2^{k²}`, `s198_pr_half`). The
probability of the condition at one point `u` is split by the arrows of `u` to `w 0, …, w (m-1)`
(`s199_pr_partition`).

The asymptotic form `S_k ≤ 2^{k² - k log₂ 3 + log₂² k}` is in `Maths/Statements/S199bAsym.lean`.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Modal.Random Modal.S225

/-! ## Probability tools -/

section tools

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Splitting an event by the value of a function of the state. -/
lemma s199_pr_partition {p : ℝ} {σ : Type*} [Fintype σ]
    (g : (ι → Bool) → σ) (A : (ι → Bool) → Prop) :
    pr p A = ∑ s, pr p (fun x => g x = s ∧ A x) := by
  classical
  unfold pr
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases hA : A x
  · simp [hA]
  · simp [hA]

/-- Prescribing the states of `|J|` distinct coordinates has probability `2^{-|J|}` at `1/2`. -/
lemma s199_pr_forall_single {κ : Type*} (J : Finset κ) (c : κ → ι)
    (hc : ∀ j ∈ J, ∀ j' ∈ J, c j = c j' → j = j') (b : κ → Bool) :
    pr (1 / 2) (fun e => ∀ j ∈ J, e (c j) = b j) = (1 / 2) ^ J.card := by
  classical
  have h1 : ∀ j, pr (1 / 2) (fun e : ι → Bool => e (c j) = b j) = 1 / 2 := fun j => by
    have := pr_allEq (p := (1 / 2 : ℝ)) {c j} (fun _ => b j)
    rw [pr_congr (fun e => (by simp : (∀ i ∈ ({c j} : Finset ι), e i = b j) ↔ e (c j) = b j))]
      at this
    rw [this]
    cases b j <;> norm_num [af]
  rw [pr_forall_finset J (fun j e => e (c j) = b j) (fun j => {c j})]
  · rw [prod_congr rfl fun j _ => h1 j]
    simp
  · intro j _ e e' h
    change e (c j) = b j ↔ e' (c j) = b j
    rw [h (c j) (Set.mem_singleton _)]
  · intro j hj j' hj' hne
    simp only [Set.disjoint_singleton]
    exact fun h => hne (hc j hj j' hj' h)

end tools

/-! ## The event -/

variable {k m : ℕ}

/-- The arrows of `u` to `w 0, …, w (m-1)`. -/
def s199Vec (w : Fin (m + 1) → Fin k) (e : Fin k × Fin k → Bool) (u : Fin k) : Fin m → Bool :=
  fun i => e (u, w i.castSucc)

/-- The condition at `u`: for `j < m`, if the arrows of `u` to `w 0, …, w j` are `q j`, then
`w (j+1)` has no arrow to `u`. -/
def s199Cond (w : Fin (m + 1) → Fin k) (q : (j : Fin m) → Fin (j + 1) → Bool) (u : Fin k)
    (e : Fin k × Fin k → Bool) : Prop :=
  ∀ j : Fin m, s199Match q (s199Vec w e u) j → e (w j.succ, u) = false

/-- The points outside the chain. -/
def s199U (w : Fin (m + 1) → Fin k) : Finset (Fin k) := univ.filter fun u => ∀ i, w i ≠ u

/-- The event of the count (Theorem 199(b)). -/
def s199E (w : Fin (m + 1) → Fin k) (q : (j : Fin m) → Fin (j + 1) → Bool)
    (e : Fin k × Fin k → Bool) : Prop :=
  (∀ v ∈ (univ : Finset (Fin k)), e (w 0, v) = false) ∧ ∀ u ∈ s199U w, s199Cond w q u e

/-- The coordinates of the condition at `u`. -/
def s199Ku (w : Fin (m + 1) → Fin k) (u : Fin k) : Set (Fin k × Fin k) :=
  {c | ∃ i : Fin m, c = (u, w i.castSucc)} ∪ {c | ∃ j : Fin m, c = (w j.succ, u)}

lemma s199Cond_dep (w : Fin (m + 1) → Fin k) (q : (j : Fin m) → Fin (j + 1) → Bool) (u : Fin k) :
    Random.DependsOn (s199Cond w q u) (s199Ku w u) := by
  intro e e' h
  have hv : s199Vec w e u = s199Vec w e' u := funext fun i =>
    h _ (Or.inl ⟨i, rfl⟩)
  unfold s199Cond
  rw [hv]
  refine forall_congr' fun j => imp_congr_right fun _ => ?_
  rw [h _ (Or.inr ⟨j, rfl⟩)]

/-- The probability of the condition at one point `u` outside the chain. -/
lemma s199_pr_Cond {w : Fin (m + 1) → Fin k} (hw : Function.Injective w)
    (q : (j : Fin m) → Fin (j + 1) → Bool) {u : Fin k} (hu : ∀ i, w i ≠ u) :
    pr (1 / 2) (s199Cond w q u) =
      (1 / 2 : ℝ) ^ m * ∑ s : Fin m → Bool, (1 / 2 : ℝ) ^ s199c q s := by
  classical
  rw [s199_pr_partition (fun e => s199Vec w e u), mul_sum]
  refine sum_congr rfl fun s _ => ?_
  have hiff : ∀ e : Fin k × Fin k → Bool, (s199Vec w e u = s ∧ s199Cond w q u e) ↔
      ((∀ i ∈ (univ : Finset (Fin m)), e ((fun i : Fin m => (u, w i.castSucc)) i) = s i) ∧
       ∀ j ∈ (univ.filter (s199Match q s)),
         e ((fun j : Fin m => (w j.succ, u)) j) = (fun _ => false) j) := by
    intro e
    constructor
    · rintro ⟨rfl, hc⟩
      exact ⟨fun i _ => rfl, fun j hj => hc j (mem_filter.1 hj).2⟩
    · rintro ⟨h1, h2⟩
      have hv : s199Vec w e u = s := funext fun i => h1 i (mem_univ i)
      exact ⟨hv, fun j hj => h2 j (mem_filter.2 ⟨mem_univ j, hv ▸ hj⟩)⟩
  rw [pr_congr hiff]
  rw [pr_and (K := {c | ∃ i : Fin m, c = (u, w i.castSucc)})
    (K' := {c | ∃ j : Fin m, c = (w j.succ, u)})]
  · rw [s199_pr_forall_single _ _ ?_ s, s199_pr_forall_single _ _ ?_ (fun _ => false)]
    · simp only [card_univ, Fintype.card_fin, s199c]
    · intro j _ j' _ h
      exact Fin.succ_injective _ (hw (Prod.mk.inj h).1)
    · intro i _ i' _ h
      exact Fin.castSucc_injective _ (hw (Prod.mk.inj h).2)
  · intro e e' h
    refine forall₂_congr fun i _ => ?_
    rw [h _ ⟨i, rfl⟩]
  · intro e e' h
    refine forall₂_congr fun j _ => ?_
    rw [h _ ⟨j, rfl⟩]
  · rw [Set.disjoint_left]
    rintro c ⟨i, rfl⟩ ⟨j, hj⟩
    exact hu j.succ (Prod.mk.inj hj).1.symm

/-- **The probability of the event** at `p = 1/2`. -/
theorem s199_pr_E {w : Fin (m + 1) → Fin k} (hw : Function.Injective w)
    (q : (j : Fin m) → Fin (j + 1) → Bool) :
    pr (1 / 2) (s199E w q) = (1 / 2 : ℝ) ^ k *
      ((1 / 2 : ℝ) ^ m * ∑ s : Fin m → Bool, (1 / 2 : ℝ) ^ s199c q s) ^ (s199U w).card := by
  classical
  unfold s199E
  rw [pr_and (K := {c | c.1 = w 0}) (K' := ⋃ u ∈ s199U w, s199Ku w u)]
  · congr 1
    · rw [s199_pr_forall_single (univ : Finset (Fin k)) (fun v => (w 0, v)) ?_ (fun _ => false)]
      · simp
      · intro v _ v' _ h; exact (Prod.mk.inj h).2
    · rw [pr_forall_finset _ _ _ (fun u _ => s199Cond_dep w q u)]
      · rw [prod_congr rfl fun u hu => s199_pr_Cond hw q (by simpa [s199U] using hu)]
        simp
      · intro u hu u' hu' hne
        have hu1 := (mem_filter.1 hu).2
        have hu2 := (mem_filter.1 hu').2
        rw [Set.disjoint_left]
        rintro c (⟨i, rfl⟩ | ⟨j, rfl⟩) (⟨i', hi'⟩ | ⟨j', hj'⟩)
        · exact hne (Prod.mk.inj hi').1
        · exact hu1 j'.succ (Prod.mk.inj hj').1.symm
        · exact hu2 j.succ (Prod.mk.inj hi').1
        · exact hne (Prod.mk.inj hj').2
  · intro e e' h
    refine forall₂_congr fun v _ => ?_
    rw [h _ rfl]
  · exact DependsOn.forall_finset _ _ _ fun u _ => s199Cond_dep w q u
  · rw [Set.disjoint_left]
    rintro c hc hc'
    simp only [Set.mem_ofPred_eq] at hc
    simp only [Set.mem_iUnion] at hc'
    obtain ⟨u, hu, hc'⟩ := hc'
    have hu1 := (mem_filter.1 hu).2
    rcases hc' with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact hu1 0 hc.symm
    · exact Fin.succ_ne_zero j (hw hc)

lemma s199_card_U {w : Fin (m + 1) → Fin k} (hw : Function.Injective w) :
    (s199U w).card = k - (m + 1) := by
  classical
  have : s199U w = univ \ univ.image w := by
    ext u; simp [s199U]
  rw [this, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    card_image_of_injective _ hw, card_univ, Fintype.card_fin]

/-- The probability of the event is at most `2^{-k} ((2 + 4^{-m})/3)^{k-m-1}`. -/
theorem s199_pr_E_le {w : Fin (m + 1) → Fin k} (hw : Function.Injective w)
    (q : (j : Fin m) → Fin (j + 1) → Bool) :
    pr (1 / 2) (s199E w q) ≤ (1 / 2 : ℝ) ^ k * ((2 + (1 / 4 : ℝ) ^ m) / 3) ^ (k - (m + 1)) := by
  rw [s199_pr_E hw, s199_card_U hw]
  have h := s199_weight m q
  rw [s199_weight_closed] at h
  have h0 : 0 ≤ (1 / 2 : ℝ) ^ m * ∑ s : Fin m → Bool, (1 / 2 : ℝ) ^ s199c q s := by positivity
  gcongr

/-! ## Every simple frame lies in some event -/

theorem s199_simple_E {e : Fin k × Fin k → Bool} (hm : m + 2 ^ m < k)
    (hs : S225Simple (s198Frame e) none) :
    ∃ w : Fin (m + 1) → Fin k, Function.Injective w ∧
      ∃ q : (j : Fin m) → Fin (j + 1) → Bool, s199E w q e := by
  classical
  have hx := s198Frame_central e
  have hk2 : 2 ≤ k := by
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  obtain ⟨zo, ⟨hzx, hz⟩, -⟩ := s197_point_z hx hs (y1 := some ⟨0, by omega⟩)
    (y2 := some ⟨1, by omega⟩) (by simp) (by simp) (by simp)
  have hcardV : (univ.filter fun v : Option (Fin k) => v ≠ none).card = k := by
    have : (univ.filter fun v : Option (Fin k) => v ≠ none) = univ.image some := by
      ext v; cases v <;> simp
    rw [this, card_image_of_injective _ (Option.some_injective _), card_univ, Fintype.card_fin]
  obtain ⟨w', hw0, hwx, hwinj, hchain⟩ := S199a hx hs hzx (m := m) (by rw [hcardV]; exact hm)
  let w : Fin (m + 1) → Fin k := fun i => (w' i).get (Option.ne_none_iff_isSome.1
    (hwx i (Nat.lt_succ_iff.1 i.isLt)))
  have hw : ∀ i : Fin (m + 1), some (w i) = w' i := fun i => Option.some_get _
  have hwinj' : Function.Injective w := by
    intro i i' h
    have := hwinj i (Nat.lt_succ_iff.1 i.isLt) i' (Nat.lt_succ_iff.1 i'.isLt)
      (by rw [← hw i, ← hw i', h])
    exact Fin.ext this
  -- the cells
  have hc : ∀ j : Fin m, ∃ c : Fin k, ∀ u : Fin k, (∀ i, w i ≠ u) →
      (∀ i : Fin (j + 1), e (u, w (Fin.castLE (by omega) i)) =
        e (c, w (Fin.castLE (by omega) i))) →
      e (w j.succ, u) = false := by
    intro j
    obtain ⟨co, hcx, -, hmiss⟩ := hchain j j.isLt
    obtain ⟨c, rfl⟩ := Option.ne_none_iff_exists'.1 hcx
    refine ⟨c, fun u hu hsame => ?_⟩
    have := hmiss (some u) (by simp) (fun i hi h => ?_) (fun i hi => ?_)
    · have h' := hw j.succ
      simp only [Fin.val_succ] at h'
      rw [← h'] at this
      simpa [s198Frame] using this
    · have := hw ⟨i, by omega⟩
      rw [← h] at this
      exact hu ⟨i, by omega⟩ (Option.some_injective _ this)
    · have h1 := hsame ⟨i, by omega⟩
      have h2 := hw ⟨i, by omega⟩
      simp only [Fin.castLE_mk] at h1
      rw [← h2]
      simp only [s198Frame]
      rw [h1]
  choose c hc using hc
  refine ⟨w, hwinj', fun j i => e (c j, w (Fin.castLE (by omega) i)), ?_, fun u hu j hj => ?_⟩
  · intro v _
    have h0 : zo = some (w 0) := by rw [← hw0]; exact (hw 0).symm
    have := hz (some v) (by simp)
    rw [h0] at this
    simpa [s198Frame] using this
  · refine hc j u (mem_filter.1 hu).2 fun i => ?_
    have := congrFun hj i
    simpa [Fin.take, s199Vec] using this

/-! ## The bound -/

/-- **Theorem 199(b)**: for `m + 2^m < k`,
`S_k ≤ k^{m+1} 2^{m(m+1)/2} ((2 + 4^{-m})/3)^{k-m-1} 2^{k(k-1)}`. -/
theorem S199b (hm : m + 2 ^ m < k) :
    (s198S k : ℝ) ≤ (k : ℝ) ^ (m + 1) * 2 ^ (m * (m + 1) / 2) *
      ((2 + (1 / 4 : ℝ) ^ m) / 3) ^ (k - m - 1) * 2 ^ (k * (k - 1)) := by
  classical
  let Q := (j : Fin m) → Fin (j + 1) → Bool
  let Wi := (univ : Finset (Fin (m + 1) → Fin k)).filter Function.Injective
  -- the count of one event
  have hcount : ∀ w ∈ Wi, ∀ q : Q, ((univ.filter (s199E w q)).card : ℝ) ≤
      ((2 + (1 / 4 : ℝ) ^ m) / 3) ^ (k - m - 1) * 2 ^ (k * (k - 1)) := by
    intro w hw q
    have h := s199_pr_E_le (mem_filter.1 hw).2 q
    rw [s198_pr_half, Fintype.card_prod, Fintype.card_fin] at h
    rw [div_le_iff₀ (by positivity)] at h
    have hkk : k * k = k * (k - 1) + k := by
      cases k with
      | zero => omega
      | succ n => simp [Nat.mul_succ]
    have hsub : k - (m + 1) = k - m - 1 := by omega
    rw [hkk, pow_add, hsub] at h
    have h2k : ((1 : ℝ) / 2) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
    calc _ ≤ (1 / 2 : ℝ) ^ k * ((2 + (1 / 4 : ℝ) ^ m) / 3) ^ (k - m - 1) *
          (2 ^ (k * (k - 1)) * 2 ^ k) := h
      _ = _ := by linear_combination ((2 + (1 / 4 : ℝ) ^ m) / 3) ^ (k - m - 1) *
            2 ^ (k * (k - 1)) * h2k
  have hsub : univ.filter (fun e : Fin k × Fin k → Bool => S225Simple (s198Frame e) none) ⊆
      Wi.biUnion fun w => (univ : Finset Q).biUnion fun q => univ.filter (s199E w q) := by
    intro e he
    obtain ⟨w, hw, q, hE⟩ := s199_simple_E hm (mem_filter.1 he).2
    exact mem_biUnion.2 ⟨w, mem_filter.2 ⟨mem_univ _, hw⟩,
      mem_biUnion.2 ⟨q, mem_univ _, mem_filter.2 ⟨mem_univ _, hE⟩⟩⟩
  have hle : (s198S k : ℝ) ≤ ∑ w ∈ Wi, ∑ q : Q, ((univ.filter (s199E w q)).card : ℝ) := by
    unfold s198S
    have := (card_le_card hsub).trans (card_biUnion_le.trans
      (sum_le_sum fun w _ => card_biUnion_le))
    exact_mod_cast this
  have hWi : (Wi.card : ℝ) ≤ (k : ℝ) ^ (m + 1) := by
    have : Wi.card ≤ k ^ (m + 1) := (card_filter_le _ _).trans (by simp)
    exact_mod_cast this
  have hQ : (Fintype.card Q : ℝ) = 2 ^ (m * (m + 1) / 2) := by
    have h1 : Fintype.card Q = ∏ j : Fin m, 2 ^ (j.val + 1) := by
      simp [Q, Fintype.card_pi]
    have h2 : ∑ j : Fin m, (j.val + 1) = m * (m + 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => j + 1) m]
      have hg : ∀ n : ℕ, (∑ i ∈ range n, (i + 1)) * 2 = n * (n + 1) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [sum_range_succ, add_mul, ih]; ring
      rw [← hg m, Nat.mul_div_cancel _ (by norm_num)]
    rw [h1, prod_pow_eq_pow_sum, h2]
    push_cast; rfl
  calc (s198S k : ℝ) ≤ ∑ w ∈ Wi, ∑ q : Q, ((univ.filter (s199E w q)).card : ℝ) := hle
    _ ≤ ∑ w ∈ Wi, ∑ q : Q, ((2 + (1 / 4 : ℝ) ^ m) / 3) ^ (k - m - 1) * 2 ^ (k * (k - 1)) :=
        sum_le_sum fun w hw => sum_le_sum fun q _ => hcount w hw q
    _ = Wi.card * (Fintype.card Q * (((2 + (1 / 4 : ℝ) ^ m) / 3) ^ (k - m - 1) *
          2 ^ (k * (k - 1)))) := by simp [sum_const, card_univ]
    _ ≤ (k : ℝ) ^ (m + 1) * (Fintype.card Q * (((2 + (1 / 4 : ℝ) ^ m) / 3) ^ (k - m - 1) *
          2 ^ (k * (k - 1)))) := by gcongr
    _ = _ := by rw [hQ]; ring

end Modal
