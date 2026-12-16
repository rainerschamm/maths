import Maths.Random.S227Prob

/-!
# S227: the set `W`: its size and the points that miss it (the book's (W1))

`Wset x`: the outside points in `W`. Given `D_Z`, the events "`v ∈ W`" are independent with the
same probability `qW/pok` (`pr_D_inW`, the factorial moments), so `|W|` is concentrated
(`pr_cheb_W`, Chebyshev, the book's Chernoff bound). Given `D_Z` and `W = W₀`, the arrows from an
outside point `u` to `W₀` are fair coins (they are column arrows of the points of `W₀`, outside
their patterns and their arrows from `S`), so `u` misses `W₀` with probability `2^{-|W₀|}`
(`pr_w1_miss`, the book's (W1) for the points outside `Z`).

`qW = 2^{-k} ((1 - 2^{-k}) wsh + 2^{-k} wsh')`, with `wsh` the share of the patterns without an
arrow from an excluded role (`= 2^{-e}`) and `wsh'` those of them that are not forbidden.
-/

set_option linter.unusedSectionVars false

namespace Modal.S227

open Modal.Random Modal.S236 Modal.S209 Modal.S223 Finset
open Modal.S207 hiding St

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : Dat7 ι} {n : ℕ}
variable {S : Finset (Fin n)} {ρ : ι → Fin n} {k : ℕ}

variable (e S ρ) in
/-- The set `W`. -/
noncomputable def Wset (x : St n) : Finset (Fin n) := (Zs S ρ)ᶜ.filter fun v => inW e S ρ v x

lemma mem_Wset {x : St n} {v : Fin n} : v ∈ Wset e S ρ x ↔ v ∉ Zs S ρ ∧ inW e S ρ v x := by
  unfold Wset; simp

lemma Wset_sub (x : St n) : Wset e S ρ x ⊆ (Zs S ρ)ᶜ := fun _v h =>
  mem_compl.2 (mem_Wset.1 h).1

/-- The events `W = W₀` partition the space. -/
lemma pr_partW (B : St n → Prop) (s : Finset (Finset (Fin n))) :
    ∑ W₀ ∈ s, pr (1 / 2) (fun x => B x ∧ Wset e S ρ x = W₀) ≤ pr (1 / 2) B := by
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

lemma D_Wset_iff {W₀ : Finset (Fin n)} (hW₀ : W₀ ⊆ (Zs S ρ)ᶜ) (x : St n) :
    (D e.d S ρ x ∧ Wset e S ρ x = W₀) ↔
      Pre e.d S ρ x ∧ ∀ v ∈ (Zs S ρ)ᶜ, ok e.d S ρ v x ∧ (v ∈ W₀ ↔ inW e S ρ v x) := by
  constructor
  · rintro ⟨⟨hP, hok⟩, rfl⟩
    exact ⟨hP, fun v hv => ⟨hok v hv, by rw [mem_Wset]; exact ⟨fun h => h.2,
      fun h => ⟨mem_compl.1 hv, h⟩⟩⟩⟩
  · rintro ⟨hP, h⟩
    refine ⟨⟨hP, fun v hv => (h v hv).1⟩, ?_⟩
    ext v
    rw [mem_Wset]
    constructor
    · rintro ⟨hv, hW⟩; exact ((h v (mem_compl.2 hv)).2).2 hW
    · intro hv
      have hv' := hW₀ hv
      exact ⟨mem_compl.1 hv', ((h v hv').2).1 hv⟩

lemma dep_GW (W₀ : Finset (Fin n)) (v : Fin n) (K : Finset (Fin n × Fin n)) :
    Modal.Random.DependsOn (fun x => ok e.d S ρ v x ∧ (v ∈ W₀ ↔ inW e S ρ v x))
      ↑(Kp S ρ v ∪ S ×ˢ {v} ∪ K) := by
  intro x y h
  have h1 : ∀ a ∈ (↑(Kp S ρ v) : Set _), x a = y a := fun a ha =>
    h a (by simp only [coe_union]; exact Or.inl (Or.inl ha))
  have h2 : ∀ a ∈ (↑(Kp S ρ v ∪ S ×ˢ {v}) : Set _), x a = y a := fun a ha =>
    h a (by simp only [coe_union] at ha ⊢; exact Or.inl ha)
  simp only
  rw [dep_ok v x y h1, dep_inW v x y h2]

/-- A coin, absent. -/
lemma pr_coin_false {A : St n → Prop} {K : Set (Fin n × Fin n)}
    (hA : Modal.Random.DependsOn A K) {a : Fin n × Fin n} (ha : a ∉ K) :
    pr (1 / 2) (fun x => A x ∧ x a = false) = pr (1 / 2) A / 2 := by
  have h1 := pr_coin hA ha
  have h2 := pr_split (fun x : St n => x a = true) A
  rw [pr_congr (A := fun x => x a = true ∧ A x) (B := fun x => A x ∧ x a = true)
    (fun x => and_comm), h1] at h2
  rw [pr_congr (B := fun x => ¬ x a = true ∧ A x) (fun x => by
    rw [and_comm, Bool.not_eq_true])]
  linarith

/-- **Some outside point misses `W`, while `|W| ≥ m`**: `≤ N 2^{-m}`. -/
lemma pr_w1_miss (hv : Valid S ρ k) (m : ℕ) :
    pr (1 / 2) (fun x => D e.d S ρ x ∧ m ≤ (Wset e S ρ x).card ∧
      ∃ u ∉ Zs S ρ, ∀ v ∈ Wset e S ρ x, x (u, v) = false) ≤
      PD e.d n k * (((n - (k + Fintype.card ι) : ℕ) : ℝ) * (1 / 2) ^ m) := by
  classical
  set O := (Zs S ρ)ᶜ
  set 𝓦 := O.powerset.filter fun W₀ => m ≤ W₀.card
  have hsub := pr_mono (p := (1 / 2 : ℝ)) half_pos' half_le_one'
    (A := fun x => D e.d S ρ x ∧ m ≤ (Wset e S ρ x).card ∧
      ∃ u ∉ Zs S ρ, ∀ v ∈ Wset e S ρ x, x (u, v) = false)
    (B := fun x => ∃ u ∈ O, ∃ W₀ ∈ 𝓦, (D e.d S ρ x ∧ Wset e S ρ x = W₀) ∧
      ∀ v ∈ W₀, x (u, v) = false) (fun x ⟨hD, hm, u, hu, hmiss⟩ =>
      ⟨u, mem_compl.2 hu, Wset e S ρ x, mem_filter.2 ⟨mem_powerset.2 (Wset_sub x), hm⟩,
        ⟨hD, rfl⟩, hmiss⟩)
  refine hsub.trans ((pr_exists_le half_pos' half_le_one' _ _).trans ?_)
  refine (sum_le_card _ _ ((1 / 2) ^ m * PD e.d n k) fun u hu => ?_).trans
    (le_of_eq (by rw [card_O hv]; ring))
  refine (pr_exists_le half_pos' half_le_one' _ _).trans ?_
  have huZ := mem_compl.1 hu
  have hur : u ∉ univ.image ρ := fun h => huZ (image_sub_Zs h)
  have hterm : ∀ W₀ ∈ 𝓦, pr (1 / 2) (fun x => (D e.d S ρ x ∧ Wset e S ρ x = W₀) ∧
      ∀ v ∈ W₀, x (u, v) = false) ≤
      (1 / 2) ^ m * pr (1 / 2) (fun x => D e.d S ρ x ∧ Wset e S ρ x = W₀) := by
    intro W₀ hW₀
    obtain ⟨hW₀O, hm⟩ := mem_filter.1 hW₀
    rw [mem_powerset] at hW₀O
    have eL : pr (1 / 2) (fun x => (D e.d S ρ x ∧ Wset e S ρ x = W₀) ∧
        ∀ v ∈ W₀, x (u, v) = false) =
        pr (1 / 2) (fun x => Pre e.d S ρ x ∧ ∀ v ∈ O, (ok e.d S ρ v x ∧
          (v ∈ W₀ ↔ inW e S ρ v x)) ∧ (v ∈ W₀ → x (u, v) = false)) :=
      pr_congr fun x => by
        rw [D_Wset_iff hW₀O]
        constructor
        · rintro ⟨⟨hP, h⟩, hmi⟩
          exact ⟨hP, fun v hv => ⟨h v hv, hmi v⟩⟩
        · rintro ⟨hP, h⟩
          exact ⟨⟨hP, fun v hv => (h v hv).1⟩, fun v hv => (h v (hW₀O hv)).2 hv⟩
    have eR : pr (1 / 2) (fun x => D e.d S ρ x ∧ Wset e S ρ x = W₀) =
        pr (1 / 2) (fun x => Pre e.d S ρ x ∧ ∀ v ∈ O, ok e.d S ρ v x ∧
          (v ∈ W₀ ↔ inW e S ρ v x)) := pr_congr (D_Wset_iff hW₀O)
    rw [eL, eR]
    have hreg : RegOK S ρ (fun v => S ×ˢ {v} ∪ {(u, v)}) :=
      Or.inl fun v _ a ha => by
        rcases mem_union.1 ha with ha | ha
        · obtain ⟨h1, h2⟩ := mem_product.1 ha
          exact ⟨mem_singleton.1 h2, S_notRole hv h1⟩
        · rw [mem_singleton.1 ha]; exact ⟨rfl, hur⟩
    have hc := pr_prod_le (d := e.d)
      (fun v x => (ok e.d S ρ v x ∧ (v ∈ W₀ ↔ inW e S ρ v x)) ∧ (v ∈ W₀ → x (u, v) = false))
      (fun v x => ok e.d S ρ v x ∧ (v ∈ W₀ ↔ inW e S ρ v x)) (fun v => S ×ˢ {v} ∪ {(u, v)})
      (fun v => S ×ˢ {v}) hreg (regOK_KS hv)
      (fun v hvZ => by
        intro x y h
        have := dep_GW (e := e) (S := S) (ρ := ρ) W₀ v {(u, v)} x y (by
          intro a ha; exact h a (by simpa [Set.union_assoc] using ha))
        simp only at this ⊢
        rw [this, h (u, v) (by simp)])
      (fun v _ => by
        have := dep_GW (e := e) (S := S) (ρ := ρ) W₀ v ∅
        simpa using this)
      (fun v => if v ∈ W₀ then 1 / 2 else 1) (fun v hvZ => by
        by_cases hvW : v ∈ W₀
        · rw [if_pos hvW]
          have hnot : (u, v) ∉ (↑(Kp S ρ v ∪ S ×ˢ {v} ∪ ∅) : Set (Fin n × Fin n)) := by
            simp only [union_empty, coe_union, Set.mem_union, mem_coe, not_or]
            refine ⟨notMem_Kp_col' hur hvZ, fun h => ?_⟩
            exact huZ (S_sub_Zs (mem_product.1 h).1)
          rw [pr_congr (B := fun x => (ok e.d S ρ v x ∧ (v ∈ W₀ ↔ inW e S ρ v x)) ∧
            x (u, v) = false) (fun x => by simp [hvW]), pr_coin_false (dep_GW W₀ v ∅) hnot]
          ring_nf; rfl
        · rw [if_neg hvW, one_mul]
          exact (pr_congr (fun x => by simp [hvW])).le)
    refine hc.trans ?_
    rw [Finset.prod_ite, prod_const_one, mul_one, prod_const, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pr_nonneg' _)
    have hcard : (O.filter fun v => v ∈ W₀).card = W₀.card := by
      rw [Finset.filter_mem_eq_inter, inter_eq_right.2 hW₀O]
    rw [hcard]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← pr_D hv]
  exact pr_partW _ _

/-! ## The size of `W` -/

variable (e) in
/-- The share of the patterns without an arrow from an excluded role (`= 2^{-e}`). -/
noncomputable def wsh : ℝ := shareP (ι := ι) fun _ i => ∀ j, e.exc j = true → i j = false

variable (e) in
/-- The share of those that are not forbidden. -/
noncomputable def wsh' : ℝ :=
  shareP (ι := ι) fun o i => (∀ j, e.exc j = true → i j = false) ∧ e.d.forb o i = false

variable (e) in
/-- `P(ok v ∧ v ∈ W)`. -/
noncomputable def qW (k : ℕ) : ℝ :=
  (1 / 2) ^ k * ((1 - (1 / 2) ^ k) * wsh e + (1 / 2) ^ k * wsh' e)

lemma qW_nonneg : 0 ≤ qW e k := by
  unfold qW wsh wsh'
  have := shareP_nonneg (ι := ι) fun _ i => ∀ j, e.exc j = true → i j = false
  have := shareP_nonneg (ι := ι) fun o i =>
    (∀ j, e.exc j = true → i j = false) ∧ e.d.forb o i = false
  have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
  have : 0 ≤ 1 - (1 / 2 : ℝ) ^ k := by linarith
  positivity

lemma pr_okW (hv : Valid S ρ k) {v : Fin n} (hvZ : v ∉ Zs S ρ) :
    pr (1 / 2) (fun x => ok e.d S ρ v x ∧ inW e S ρ v x) = qW e k := by
  have hsplit : ∀ x, (ok e.d S ρ v x ∧ inW e S ρ v x) ↔
      ((bulk S v x ∧ (∀ j, e.exc j = true → ib ρ v x j = false)) ∨
        (¬ bulk S v x ∧ ((∀ j, e.exc j = true → ib ρ v x j = false) ∧
          e.d.forb (ob ρ v x) (ib ρ v x) = false))) ∧ ∀ a ∈ S, x (a, v) = false := by
    intro x
    unfold ok inW
    simp only [ib]
    by_cases hb : bulk S v x <;> simp [hb] <;> tauto
  rw [pr_congr hsplit]
  have hdepP : Modal.Random.DependsOn (fun x => (bulk S v x ∧
      (∀ j, e.exc j = true → ib ρ v x j = false)) ∨ (¬ bulk S v x ∧
        ((∀ j, e.exc j = true → ib ρ v x j = false) ∧
          e.d.forb (ob ρ v x) (ib ρ v x) = false))) ↑(Kp S ρ v) :=
    dep_pat v (fun b o i => (b ∧ (∀ j, e.exc j = true → i j = false)) ∨
      (¬ b ∧ ((∀ j, e.exc j = true → i j = false) ∧ e.d.forb o i = false)))
  rw [pr_and hdepP (K' := ↑(S ×ˢ {v})) (fun x z h => forall₂_congr fun a ha => by
    rw [h (a, v) (by simp [ha])]) (disj_Kp_KS hvZ hv)]
  have hor : pr (1 / 2) (fun x => (bulk S v x ∧ (∀ j, e.exc j = true → ib ρ v x j = false)) ∨
      (¬ bulk S v x ∧ ((∀ j, e.exc j = true → ib ρ v x j = false) ∧
        e.d.forb (ob ρ v x) (ib ρ v x) = false))) =
      (1 - (1 / 2) ^ k) * wsh e + (1 / 2) ^ k * wsh' e := by
    have h := pr_and_add_or (p := (1 / 2 : ℝ))
      (fun x => bulk S v x ∧ (∀ j, e.exc j = true → ib ρ v x j = false))
      (fun x => ¬ bulk S v x ∧ ((∀ j, e.exc j = true → ib ρ v x j = false) ∧
        e.d.forb (ob ρ v x) (ib ρ v x) = false))
    rw [pr_congr (A := fun x => (bulk S v x ∧ _) ∧ (¬ bulk S v x ∧ _)) (B := fun _ => False)
      (fun x => by tauto), pr_false,
      pr_pat_b hv hvZ (fun _ i => ∀ j, e.exc j = true → i j = false),
      pr_pat_nb hv hvZ (fun o i => (∀ j, e.exc j = true → i j = false) ∧
        e.d.forb o i = false)] at h
    unfold wsh wsh'
    linarith
  rw [hor, pr_congr (B := fun x : St n => ∀ c ∈ S ×ˢ {v}, x c = false) (fun x => by simp),
    pr_allFalse, card_product, card_singleton, mul_one, hv.1]
  unfold qW; ring_nf

/-- **The factorial moments of `|W|`**: `P(D ∧ X ⊆ W) = P(D) (qW/pok)^{|X|}`. -/
lemma pr_D_inW (hv : Valid S ρ k) (hk : 1 ≤ k) (X : Finset (Fin n)) (hX : X ⊆ (Zs S ρ)ᶜ) :
    pr (1 / 2) (fun x => D e.d S ρ x ∧ ∀ u ∈ X, inW e S ρ u x) =
      PD e.d n k * (qW e k / pok e.d k) ^ X.card := by
  have h := pr_prod_ratio (d := e.d) hv hk
    (fun v x => ok e.d S ρ v x ∧ (v ∈ X → inW e S ρ v x))
    (fun v => S ×ˢ {v}) (regOK_KS hv) (fun v _ => by
      intro x y h
      have h1 : ∀ a ∈ (↑(Kp S ρ v) : Set _), x a = y a := fun a ha =>
        h a (by simp only [coe_union]; exact Or.inl ha)
      simp only
      rw [dep_ok v x y h1, dep_inW v x y h])
  have e' : ∀ v ∈ (Zs S ρ)ᶜ, pr (1 / 2) (fun x => ok e.d S ρ v x ∧
      (v ∈ X → inW e S ρ v x)) / pok e.d k = if v ∈ X then qW e k / pok e.d k else 1 := by
    intro v hv'
    have hpos := pok_pos (d := e.d) hk
    by_cases hvX : v ∈ X
    · rw [if_pos hvX, pr_congr (B := fun x => ok e.d S ρ v x ∧ inW e S ρ v x)
        (fun x => by simp [hvX]), pr_okW hv (mem_compl.1 hv')]
    · rw [if_neg hvX, pr_congr (B := ok e.d S ρ v) (fun x => by simp [hvX]),
        pr_ok hv (mem_compl.1 hv'), div_self hpos.ne']
  rw [Finset.prod_congr rfl e', Finset.prod_ite, prod_const, prod_const_one, mul_one,
    Finset.filter_mem_eq_inter, inter_eq_right.2 hX] at h
  rw [← h]
  refine pr_congr fun x => ⟨fun h => ⟨h.1.1, fun v hv' => ⟨h.1.2 v hv', fun hvX => h.2 v hvX⟩⟩,
    fun h => ⟨⟨h.1, fun v hv' => (h.2 v hv').1⟩, fun u hu => (h.2 u (hX hu)).2 hu⟩⟩

variable (e) in
/-- The mean `μ_W = N qW/pok`. -/
noncomputable def muW (n k : ℕ) : ℝ :=
  ((n - (k + Fintype.card ι) : ℕ) : ℝ) * (qW e k / pok e.d k)

/-- **Chebyshev for `|W|`.** -/
lemma pr_cheb_W (hv : Valid S ρ k) (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s) :
    pr (1 / 2) (fun x => D e.d S ρ x ∧ s ≤ |((Wset e S ρ x).card : ℝ) - muW e n k|) ≤
      PD e.d n k * (muW e n k / s ^ 2) := by
  classical
  have ht0 : 0 ≤ qW e k / pok e.d k := div_nonneg qW_nonneg (pok_pos hk).le
  have h := s207_cheb ((Zs S ρ)ᶜ) (D e.d S ρ) (fun u x => inW e S ρ u x) ht0
    (fun u hu => by
      have := pr_D_inW (e := e) hv hk {u} (by simpa using hu)
      rw [pr_congr (B := fun x => D e.d S ρ x ∧ ∀ v ∈ ({u} : Finset _), inW e S ρ v x)
        (fun x => by simp), this, pr_D hv, card_singleton, pow_one]; ring)
    (fun u hu w hw huw => by
      have := pr_D_inW (e := e) hv hk {u, w} (by
        intro v hv'; simp only [mem_insert, mem_singleton] at hv'
        rcases hv' with rfl | rfl <;> assumption)
      rw [pr_congr (B := fun x => D e.d S ρ x ∧ ∀ v ∈ ({u, w} : Finset _), inW e S ρ v x)
        (fun x => by simp), this, pr_D hv, card_pair huw]; ring) hs
  rw [card_O hv, pr_D hv] at h
  have hmono : ∀ x, (D e.d S ρ x ∧ s ≤ |((Wset e S ρ x).card : ℝ) - muW e n k|) →
      (D e.d S ρ x ∧ s ≤ |(((Zs S ρ)ᶜ.filter fun u => inW e S ρ u x).card : ℝ) -
        ((n - (k + Fintype.card ι) : ℕ) : ℝ) * (qW e k / pok e.d k)|) := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    have h2 := hx.2
    unfold muW at h2
    unfold Wset at h2
    convert h2 using 4
  refine le_trans (pr_mono half_pos' half_le_one' hmono) ?_
  convert h using 1
  all_goals first | (unfold muW; ring) | congr!

end Modal.S227
