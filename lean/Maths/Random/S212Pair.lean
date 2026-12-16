import Maths.Random.S212Good

/-!
# S212: the second moment, the probability of a pair

The configurations: `S` a `k`-subset of `P = {v : q ≤ v}`, and `x₀ ≠ r` in `Q = {v : v < q}`
(`Q` and `P` disjoint; the book lets `x₀, r` range over all points, which only adds the cases
`r ∈ S'` of its Case I; here they do not occur).

`pr_pair_le`: for two configurations with `|S ∩ S'| = i`,
`P(D_σ ∧ D_σ') ≤ 2^{-(2k²-i²)} 2^{-(4k - 2i[r = r'])} 2^{-(2 - [x₀ = x₀', r = r'])} g^{n - 2k - 4}`,
`g = min(β, 1 - 2^{-k} + 2^{-(2k - i + c)})`, `c = 1` if `x₀ = x₀'`, `c = 2` otherwise (the book's
`γ_i`, both cases).
-/

namespace Modal.S212

open Finset Modal.Random Real

variable {n : ℕ}

local notation "β" => Modal.S207.beta

/-- `Q`. -/
def Qs (n q : ℕ) : Finset (Fin n) := univ.filter fun v => v.val < q

/-- `P`. -/
def Ps (n q : ℕ) : Finset (Fin n) := univ.filter fun v => q ≤ v.val

lemma not_mem_P_of_Q {q : ℕ} {v : Fin n} (h : v ∈ Qs n q) : v ∉ Ps n q := by
  simp only [Qs, Ps, mem_filter, mem_univ, true_and] at h ⊢; omega

/-- The bound `g`. -/
noncomputable def gpair (k i : ℕ) (e0 : Bool) : ℝ :=
  min (β k) (1 - (1 / 2) ^ k + (1 / 2) ^ (2 * k - i + if e0 then 1 else 2))

/-- The pair bound. -/
noncomputable def Bpair (n k i : ℕ) (e0 e1 : Bool) : ℝ :=
  (1 / 2) ^ (2 * k ^ 2 - i ^ 2) * (1 / 2) ^ (4 * k - 2 * i * (if e1 then 1 else 0)) *
    (1 / 2) ^ (2 - (if e0 && e1 then 1 else 0)) * gpair k i e0 ^ (n - (2 * k + 4))

section pair

variable {q : ℕ} {S S' : Finset (Fin n)} {x0 r x0' r' : Fin n}

/-- The arrows forced false. -/
def FA (S S' : Finset (Fin n)) (r r' : Fin n) : Finset (Fin n × Fin n) :=
  (S ×ˢ S ∪ S' ×ˢ S') ∪ (({r} ×ˢ S ∪ S ×ˢ {r}) ∪ ({r'} ×ˢ S' ∪ S' ×ˢ {r'}))

/-- The two conditions at `v`. -/
def K2p (S S' : Finset (Fin n)) (x0 x0' v : Fin n) : Finset (Fin n × Fin n) :=
  {(x0, v), (x0', v)} ∪ {v} ×ˢ (S ∪ S')

/-- The points of the two configurations. -/
def Wp (S S' : Finset (Fin n)) (x0 r x0' r' : Fin n) : Finset (Fin n) :=
  S ∪ S' ∪ {x0, r, x0', r'}

variable (hS : S ⊆ Ps n q) (hS' : S' ⊆ Ps n q) (hx0 : x0 ∈ Qs n q) (hr : r ∈ Qs n q)
  (hx0' : x0' ∈ Qs n q) (hr' : r' ∈ Qs n q) (hxr : x0 ≠ r) (hxr' : x0' ≠ r')

include hS hS' hr hr' in
lemma card_FA_ge (hk : S'.card = S.card) :
    2 * S.card ^ 2 - (S ∩ S').card ^ 2 +
        (4 * S.card - 2 * (S ∩ S').card * (if r = r' then 1 else 0))
      ≤ (FA S S' r r').card := by
  classical
  have hrS : r ∉ S := fun h => not_mem_P_of_Q hr (hS h)
  have hr'S' : r' ∉ S' := fun h => not_mem_P_of_Q hr' (hS' h)
  have hrS' : r ∉ S' := fun h => not_mem_P_of_Q hr (hS' h)
  have hr'S : r' ∉ S := fun h => not_mem_P_of_Q hr' (hS h)
  have hsq := s055_card_union_sq S S'
  rw [hk] at hsq
  have hA : ({r} ×ˢ S ∪ S ×ˢ {r}).card = 2 * S.card := by
    rw [card_union_of_disjoint (by
      rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
      simp only [mem_product, mem_singleton] at h1 h2; exact hrS (h1.1 ▸ h2.1))]
    simp; ring
  have hB : ({r'} ×ˢ S' ∪ S' ×ˢ {r'}).card = 2 * S.card := by
    rw [card_union_of_disjoint (by
      rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
      simp only [mem_product, mem_singleton] at h1 h2; exact hr'S' (h1.1 ▸ h2.1))]
    simp [hk]; ring
  have hAB : (({r} ×ˢ S ∪ S ×ˢ {r}) ∩ ({r'} ×ˢ S' ∪ S' ×ˢ {r'})).card ≤
      2 * (S ∩ S').card * (if r = r' then 1 else 0) := by
    split_ifs with hrr
    · subst hrr
      refine (card_le_card (t := {r} ×ˢ (S ∩ S') ∪ (S ∩ S') ×ˢ {r}) ?_).trans ?_
      · rintro ⟨a, b⟩ h
        simp only [mem_inter, mem_union, mem_product, mem_singleton] at h ⊢
        grind
      · refine (card_union_le _ _).trans (le_of_eq ?_)
        simp; ring
    · rw [Finset.card_eq_zero.2, mul_zero]
      rw [← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [mem_union, mem_product, mem_singleton] at h1 h2
      grind
  have hRR := card_union_add_card_inter ({r} ×ˢ S ∪ S ×ˢ {r}) ({r'} ×ˢ S' ∪ S' ×ˢ {r'})
  have hdisj : Disjoint (S ×ˢ S ∪ S' ×ˢ S')
      (({r} ×ˢ S ∪ S ×ˢ {r}) ∪ ({r'} ×ˢ S' ∪ S' ×ˢ {r'})) := by
    rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
    simp only [mem_union, mem_product, mem_singleton] at h1 h2
    grind
  unfold FA
  rw [card_union_of_disjoint hdisj]
  have hi : (S ∩ S').card ≤ S.card := card_le_card inter_subset_left
  have hi2 : (S ∩ S').card ^ 2 ≤ S.card ^ 2 := Nat.pow_le_pow_left hi 2
  generalize S.card ^ 2 = A2 at hsq hi2 ⊢
  generalize (S ∩ S').card ^ 2 = I2 at hsq hi2 ⊢
  by_cases hrr : r = r'
  · subst hrr
    simp only [if_true, mul_one] at hAB ⊢
    omega
  · simp only [hrr, if_false, mul_zero] at hAB ⊢
    omega

include hS hS' hx0 hr hx0' hr' hxr hxr' in
/-- One point outside: `P(cond ∧ cond') ≤ g`. -/
lemma pr_cond2_le (hk : S'.card = S.card) {v : Fin n} (hv : v ∉ Wp S S' x0 r x0' r') :
    pr (1 / 2) (fun x => cond S x0 v x ∧ cond S' x0' v x) ≤
      gpair S.card (S ∩ S').card (decide (x0 = x0')) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hvS : v ∉ S := fun h => hv (by simp [Wp, h])
  have hvS' : v ∉ S' := fun h => hv (by simp [Wp, h])
  have hv0 : v ≠ x0 := fun h => hv (by simp [Wp, h])
  have hv0' : v ≠ x0' := fun h => hv (by simp [Wp, h])
  refine le_min ((pr_mono hp hp1 fun x h => h.1).trans (le_of_eq (pr_cond hvS))) ?_
  set f := fun x : St n => x (x0, v) = true ∧ ∀ s ∈ S, x (v, s) = false
  set f' := fun x : St n => x (x0', v) = true ∧ ∀ s ∈ S', x (v, s) = false
  have hf : pr (1 / 2) f = (1 / 2) ^ (S.card + 1) := by
    have h1 := pr_add_not (p := (1 / 2 : ℝ)) f
    have h2 := pr_cond (x0 := x0) hvS
    unfold cond at h2
    rw [h2, Modal.S207.beta] at h1; linarith
  have hf' : pr (1 / 2) f' = (1 / 2) ^ (S.card + 1) := by
    have h1 := pr_add_not (p := (1 / 2 : ℝ)) f'
    have h2 := pr_cond (x0 := x0') hvS'
    unfold cond at h2
    rw [h2, Modal.S207.beta, hk] at h1; linarith
  have hand := pr_and_add_or (p := (1 / 2 : ℝ)) f f'
  have hnot := pr_add_not (p := (1 / 2 : ℝ)) (fun x => f x ∨ f' x)
  have hcu : (S ∪ S').card = 2 * S.card - (S ∩ S').card := by
    have := card_union_add_card_inter S S'; rw [hk] at this; omega
  have hboth : pr (1 / 2) (fun x => f x ∧ f' x) ≤
      (1 / 2) ^ (2 * S.card - (S ∩ S').card + if decide (x0 = x0') then 1 else 2) := by
    by_cases he : x0 = x0'
    · subst he
      refine (pr_mono hp hp1 (B := fun x : St n => ∀ i ∈ {(x0, v)} ∪ {v} ×ˢ (S ∪ S'),
        x i = decide (i = (x0, v))) fun x hx => ?_).trans (le_of_eq ?_)
      · intro i hi
        simp only [mem_union, mem_singleton, mem_product] at hi
        rcases hi with rfl | ⟨h1, h2 | h2⟩
        · simp [hx.1.1]
        · have : i = (v, i.2) := Prod.ext h1 rfl
          rw [this]; simp [hx.1.2 _ h2, hv0]
        · have : i = (v, i.2) := Prod.ext h1 rfl
          rw [this]; simp [hx.2.2 _ h2, hv0]
      · rw [pr_presc, card_union_of_disjoint (by
          rw [Finset.disjoint_singleton_left]; simp only [mem_product, mem_singleton, not_and]
          exact fun h => absurd h.symm hv0), card_singleton, card_product, card_singleton,
          one_mul, hcu]
        simp; ring_nf
    · have hne : (x0, v) ≠ (x0', v) := by simp [he]
      refine (pr_mono hp hp1 (B := fun x : St n => ∀ i ∈ {(x0, v), (x0', v)} ∪ {v} ×ˢ (S ∪ S'),
        x i = decide (i = (x0, v) ∨ i = (x0', v))) fun x hx => ?_).trans (le_of_eq ?_)
      · intro i hi
        simp only [mem_union, mem_insert, mem_singleton, mem_product] at hi
        rcases hi with (rfl | rfl) | ⟨h1, h2 | h2⟩
        · simp [hx.1.1]
        · simp [hx.2.1]
        · have : i = (v, i.2) := Prod.ext h1 rfl
          rw [this]; simp [hx.1.2 _ h2, hv0, hv0']
        · have : i = (v, i.2) := Prod.ext h1 rfl
          rw [this]; simp [hx.2.2 _ h2, hv0, hv0']
      · rw [pr_presc, card_union_of_disjoint (by
          rw [Finset.disjoint_left]; intro i h1 h2
          simp only [mem_insert, mem_singleton, mem_product] at h1 h2
          rcases h1 with rfl | rfl
          · exact hv0 h2.1.symm
          · exact hv0' h2.1.symm),
          card_insert_of_notMem (by simp [hne]), card_singleton, card_product, card_singleton,
          one_mul, hcu]
        simp [he]; ring_nf
  have hcong : pr (1 / 2) (fun x => cond S x0 v x ∧ cond S' x0' v x) =
      pr (1 / 2) (fun x => ¬ (f x ∨ f' x)) := pr_congr fun x => by
    simp only [cond, f, f', not_or]
  rw [hcong]
  have e : (1 / 2 : ℝ) ^ (S.card + 1) = (1 / 2) ^ S.card / 2 := by rw [pow_succ]; ring
  rw [e] at hf hf'
  linarith

lemma gpair_nonneg (k i : ℕ) (e0 : Bool) : 0 ≤ gpair k i e0 := by
  unfold gpair
  refine le_min (beta_pos' k).le ?_
  have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have : (0 : ℝ) ≤ (1 / 2) ^ (2 * k - i + if e0 then 1 else 2) := by positivity
  linarith

lemma gpair_le_one (k i : ℕ) (e0 : Bool) : gpair k i e0 ≤ 1 :=
  (min_le_left _ _).trans (beta_le_one' k)

include hS hS' hx0 hr hx0' hr' hxr hxr' in
/-- **The pair bound.** -/
theorem pr_pair_le (hk : S'.card = S.card) :
    pr (1 / 2) (fun x => Dev S x0 r x ∧ Dev S' x0' r' x) ≤
      Bpair n S.card (S ∩ S').card (decide (x0 = x0')) (decide (r = r')) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set W := Wp S S' x0 r x0' r'
  set XA : Finset (Fin n × Fin n) := {(x0, r), (x0', r')}
  have hPQ : ∀ {v}, v ∈ Qs n q → v ∉ S ∧ v ∉ S' := fun hv =>
    ⟨fun h => not_mem_P_of_Q hv (hS h), fun h => not_mem_P_of_Q hv (hS' h)⟩
  -- the implication
  have himp : ∀ x, Dev S x0 r x ∧ Dev S' x0' r' x →
      ((∀ i ∈ FA S S' r r', x i = false) ∧ (∀ i ∈ XA, x i = true)) ∧
        ∀ v ∈ Wᶜ, cond S x0 v x ∧ cond S' x0' v x := by
    rintro x ⟨⟨hA, hR, hX, hB⟩, ⟨hA', hR', hX', hB'⟩⟩
    refine ⟨⟨fun i hi => ?_, fun i hi => ?_⟩, fun v hv => ?_⟩
    · simp only [FA, mem_union, mem_product, mem_singleton] at hi
      obtain ⟨a, b⟩ := i
      rcases hi with (⟨ha, hb⟩ | ⟨ha, hb⟩) | ((⟨ha, hb⟩ | ⟨ha, hb⟩) | (⟨ha, hb⟩ | ⟨ha, hb⟩))
      · exact hA a ha b hb
      · exact hA' a ha b hb
      · simp only at ha; subst ha; exact (hR b hb).1
      · simp only at hb; subst hb; exact (hR a ha).2
      · simp only at ha; subst ha; exact (hR' b hb).1
      · simp only at hb; subst hb; exact (hR' a ha).2
    · simp only [XA, mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact hX
      · exact hX'
    · have hv' : v ∉ W := mem_compl.1 hv
      have h1 : v ∉ S := fun h => hv' (by simp [W, Wp, h])
      have h2 : v ∉ S' := fun h => hv' (by simp [W, Wp, h])
      have h3 : v ≠ r := fun h => hv' (by simp [W, Wp, h])
      have h4 : v ≠ r' := fun h => hv' (by simp [W, Wp, h])
      exact ⟨fun ⟨c1, c2⟩ => by
          obtain ⟨s, hs, hvs⟩ := hB v h1 h3 c1; simp [c2 s hs] at hvs,
        fun ⟨c1, c2⟩ => by
          obtain ⟨s, hs, hvs⟩ := hB' v h2 h4 c1; simp [c2 s hs] at hvs⟩
  -- independence
  have dF : Random.DependsOn (fun x : St n => ∀ i ∈ FA S S' r r', x i = false)
      ↑(FA S S' r r') := dep_presc _ _
  have dX : Random.DependsOn (fun x : St n => ∀ i ∈ XA, x i = true) ↑XA := dep_presc _ _
  have dC : ∀ v ∈ Wᶜ, Random.DependsOn (fun x => cond S x0 v x ∧ cond S' x0' v x)
      ↑(K2p S S' x0 x0' v) := by
    intro v _ x y h
    have e1 : x (x0, v) = y (x0, v) := h _ (by simp [K2p])
    have e2 : x (x0', v) = y (x0', v) := h _ (by simp [K2p])
    have e3 : ∀ s ∈ S ∪ S', x (v, s) = y (v, s) := fun s hs => h _ (by
      simp only [K2p, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_product,
        Finset.mem_singleton]
      exact Or.inr ⟨trivial, hs⟩)
    dsimp only
    unfold cond
    rw [e1, e2]
    exact and_congr (not_congr (and_congr_right fun _ => forall₂_congr fun s hs => by
      rw [e3 s (mem_union_left _ hs)])) (not_congr (and_congr_right fun _ =>
        forall₂_congr fun s hs => by rw [e3 s (mem_union_right _ hs)]))
  have hWW : ∀ {a b : Fin n}, (a, b) ∈ FA S S' r r' ∪ XA → a ∈ W ∧ b ∈ W := by
    intro a b h
    simp only [FA, XA, mem_union, mem_product, mem_singleton, mem_insert, Prod.mk.injEq] at h
    simp only [W, Wp, mem_union, mem_insert, mem_singleton]
    grind
  have dFX : Disjoint (↑(FA S S' r r') : Set (Fin n × Fin n)) ↑XA := by
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    have hx0P := hPQ hx0
    have hx0P' := hPQ hx0'
    have hrP := hPQ hr
    have hrP' := hPQ hr'
    simp only [FA, mem_union, mem_product, mem_singleton] at h1
    simp only [XA, mem_insert, mem_singleton, Prod.mk.injEq] at h2
    grind
  have dK : Disjoint (↑(FA S S' r r') ∪ ↑XA : Set (Fin n × Fin n))
      (⋃ v ∈ Wᶜ, (↑(K2p S S' x0 x0' v) : Set (Fin n × Fin n))) := by
    refine Set.disjoint_iUnion₂_right.2 fun v hv => ?_
    rw [← Finset.coe_union, Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    have hW := hWW h1
    have hv' : v ∉ W := mem_compl.1 hv
    simp only [K2p, mem_union, mem_insert, mem_singleton, mem_product, Prod.mk.injEq] at h2
    rcases h2 with (⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨rfl, -⟩
    · exact hv' hW.2
    · exact hv' hW.2
    · exact hv' hW.1
  have dKK : ∀ v ∈ Wᶜ, ∀ v' ∈ Wᶜ, v ≠ v' →
      Disjoint (↑(K2p S S' x0 x0' v) : Set (Fin n × Fin n)) ↑(K2p S S' x0 x0' v') := by
    intro v hv v' hv' hne
    have h1 : v ∉ W := mem_compl.1 hv
    have h2 : v' ∉ W := mem_compl.1 hv'
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a, b⟩ ha hb
    simp only [K2p, mem_union, mem_insert, mem_singleton, mem_product, Prod.mk.injEq] at ha hb
    have hx : x0 ∈ W := by simp [W, Wp]
    have hx' : x0' ∈ W := by simp [W, Wp]
    have hSW : ∀ s ∈ S ∪ S', s ∈ W := fun s hs => by
      simp only [W, Wp, mem_union] at hs ⊢; tauto
    rcases ha with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, hb1⟩ <;>
      rcases hb with (⟨h3, h4⟩ | ⟨h3, h4⟩) | ⟨h3, h4⟩
    all_goals first
      | exact hne h4 | exact hne h3 | exact h1 (h3 ▸ hx) | exact h1 (h3 ▸ hx')
      | exact h2 (h3 ▸ hx) | exact h2 (h3 ▸ hx') | exact h1 (h4 ▸ hSW _ hb1)
      | exact h2 (h4 ▸ hSW _ h4) | skip
  have dC' := Random.DependsOn.forall_finset Wᶜ (fun v x => cond S x0 v x ∧ cond S' x0' v x)
    (fun v => ↑(K2p S S' x0 x0' v)) dC
  have hk2 := card_FA_ge hS hS' hr hr' hk
  have hW : W.card ≤ 2 * S.card + 4 := by
    refine (card_union_le _ _).trans ?_
    have h1 := (card_union_le S S').trans (le_of_eq (by rw [hk]))
    have h2 : ({x0, r, x0', r'} : Finset (Fin n)).card ≤ 4 := by
      refine (card_insert_le _ _).trans ?_
      refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
      exact Nat.succ_le_succ ((card_insert_le _ _).trans (by simp))
    omega
  have hWc : n - (2 * S.card + 4) ≤ Wᶜ.card := by
    rw [card_compl, Fintype.card_fin]; omega
  have hXA : 2 - (if decide (x0 = x0') && decide (r = r') then 1 else 0) ≤ XA.card := by
    by_cases h : x0 = x0' ∧ r = r'
    · obtain ⟨rfl, rfl⟩ := h; simp [XA]
    · have hne : (x0, r) ≠ (x0', r') := fun e => h (by simpa using e)
      rw [card_insert_of_notMem (by simp [hne]), card_singleton]; omega
  have hg0 := gpair_nonneg S.card (S ∩ S').card (decide (x0 = x0'))
  have hg1 := gpair_le_one S.card (S ∩ S').card (decide (x0 = x0'))
  calc pr (1 / 2) (fun x => Dev S x0 r x ∧ Dev S' x0' r' x)
      ≤ pr (1 / 2) (fun x => ((∀ i ∈ FA S S' r r', x i = false) ∧ (∀ i ∈ XA, x i = true)) ∧
          ∀ v ∈ Wᶜ, cond S x0 v x ∧ cond S' x0' v x) := pr_mono hp hp1 himp
    _ = (1 / 2) ^ (FA S S' r r').card * (1 / 2) ^ XA.card *
          ∏ v ∈ Wᶜ, pr (1 / 2) (fun x => cond S x0 v x ∧ cond S' x0' v x) := by
        rw [pr_and (dF.and dX) dC' dK, pr_and dF dX dFX, pr_forall_finset _ _ _ dC dKK,
          pr_allFalse, pr_allTrue]
        norm_num
    _ ≤ (1 / 2) ^ (2 * S.card ^ 2 - (S ∩ S').card ^ 2 +
          (4 * S.card - 2 * (S ∩ S').card * (if r = r' then 1 else 0))) *
          (1 / 2) ^ (2 - (if decide (x0 = x0') && decide (r = r') then 1 else 0)) *
          gpair S.card (S ∩ S').card (decide (x0 = x0')) ^ (n - (2 * S.card + 4)) := by
        refine mul_le_mul (mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk2)
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hXA) (by positivity) (by positivity))
          ?_ (Finset.prod_nonneg fun v _ => pr_nonneg hp hp1 _) (by positivity)
        · calc ∏ v ∈ Wᶜ, pr (1 / 2) (fun x => cond S x0 v x ∧ cond S' x0' v x)
              ≤ ∏ _v ∈ Wᶜ, gpair S.card (S ∩ S').card (decide (x0 = x0')) :=
                Finset.prod_le_prod₀ (fun v _ => pr_nonneg hp hp1 _) fun v hv =>
                  pr_cond2_le hS hS' hx0 hr hx0' hr' hxr hxr' hk (mem_compl.1 hv)
            _ = _ := Finset.prod_const _
            _ ≤ _ := pow_le_pow_of_le_one hg0 hg1 hWc
    _ = Bpair n S.card (S ∩ S').card (decide (x0 = x0')) (decide (r = r')) := by
        unfold Bpair
        rw [pow_add]
        congr 3
        simp

end pair

end Modal.S212
