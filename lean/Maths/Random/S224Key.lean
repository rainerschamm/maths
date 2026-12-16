import Maths.Random.S224Size

/-!
# S224: bounds given the key (the book's "condition on the sets `S_I` and `N_π`")

`Cnd y x`: `D_Z ∧ key x = y`. Given the key:

* `pr_cnd_miss`: arrows outside the patterns and outside `S × P₀` are fair coins:
  `P(Cnd ∧ all arrows of K absent) = P(Cnd) 2^{-|K|}`;
* `pr_cnd_noQ`: no point of `U` (bulk for the key) has a property `Q` of its pattern and its
  extra coordinates: `≤ P(Cnd) (1 - c)^{|U|}` if `P(Q v) ≥ c` on `U`;
* `pr_cnd_Q`: a given outside point has a bulk property `Q`: `≤ P(Cnd) 2 P(Q v)`;
* `pr_hit_miss_ge`: the probability that each of some disjoint non-empty sets of coordinates
  contains a present arrow and another set none is at least `2^{-|T|} 2^{-|Z|}`.
-/

set_option linter.unusedSectionVars false

namespace Modal.S224

open Modal.S223 Modal.Random Modal.S236 Finset
open Modal.S207 (Rx)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : Dat ι} {n : ℕ}
variable {S : Finset (Fin n)} {ρ : ι → Fin n} {k : ℕ}

/-- The keys. -/
abbrev KeyT (ι : Type*) (n : ℕ) := (Fin n → Option (ι → Bool)) × (Fin n → ι → Bool)

variable (d S ρ) in
/-- The conditioned event. -/
def Cnd (y : KeyT ι n) (x : St n) : Prop := D d S ρ x ∧ key d S ρ x = y

variable (d S ρ) in
/-- The factor of a point in the conditioned product. -/
def Gk (y : KeyT ι n) (v : Fin n) (x : St n) : Prop := ok d S ρ v x ∧ cls S ρ v x = y.1 v

lemma dep_Gk (y : KeyT ι n) (v : Fin n) :
    Modal.Random.DependsOn (Gk d S ρ y v) ↑(Kp S ρ v) :=
  ((dep_ok v).and (dep_cls v (y.1 v))).mono (by simp)

lemma dep_Gk' (y : KeyT ι n) (v : Fin n) (K : Finset (Fin n × Fin n)) :
    Modal.Random.DependsOn (Gk d S ρ y v) ↑(Kp S ρ v ∪ K) :=
  (dep_Gk y v).mono (by simp only [coe_union]; exact Set.subset_union_left)

lemma Gk_none {y : KeyT ι n} {v : Fin n} (h : y.1 v = none) {x : St n} :
    Gk d S ρ y v x ↔ bulk S v x := by
  unfold Gk; rw [h, cls_eq_none]
  exact ⟨fun h => h.2, fun h => ⟨Or.inl h, h⟩⟩

lemma Gk_some {y : KeyT ι n} {v : Fin n} (h : y.1 v ≠ none) {x : St n} (hG : Gk d S ρ y v x) :
    ¬ bulk S v x := fun hb => h (hG.2 ▸ cls_eq_none.2 hb)

lemma cnd_iff {y : KeyT ι n} {x₀ : St n} (hy : key d S ρ x₀ = y) (x : St n) :
    Cnd d S ρ y x ↔ (Pre d S ρ x ∧ SpEq d S ρ y.2 x) ∧ ∀ v ∈ (Zs S ρ)ᶜ, Gk d S ρ y v x := by
  unfold Cnd Gk; rw [cond_iff hy]; tauto

lemma half_sub_pow (m : ℕ) : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

/-- **Fair coins given the key.** -/
lemma pr_cnd_miss {y : KeyT ι n} {x₀ : St n} (hy : key d S ρ x₀ = y)
    (K : Finset (Fin n × Fin n))
    (hK : ∀ a ∈ K, a ∉ SPset d S ρ ∪ PreSet d S ρ ∧ ∀ v ∉ Zs S ρ, a ∉ Kp S ρ v) :
    pr (1 / 2) (fun x => Cnd d S ρ y x ∧ ∀ c ∈ K, x c = false) =
      pr (1 / 2) (Cnd d S ρ y) * (1 / 2) ^ K.card := by
  have h := pr_indepC (d := d) y.2 (Gk d S ρ y) (fun v _ => dep_Gk y v)
    (fun x => ∀ c ∈ K, x c = false) K (fun x z h => forall₂_congr fun c hc => by
      rw [h c (mem_coe.2 hc)]) hK
  rw [pr_allFalse] at h
  rw [pr_congr (fun x => by rw [cnd_iff hy]), pr_congr (B := fun x => _) (fun x => cnd_iff hy x),
    h]
  norm_num

lemma Cnd_empty {y : KeyT ι n} (h : ¬ ∃ x₁, Cnd d S ρ y x₁) (A : St n → Prop) :
    pr (1 / 2) (fun x => Cnd d S ρ y x ∧ A x) = 0 := by
  rw [pr_congr (B := fun _ => False) (fun x => ⟨fun h' => h ⟨x, h'.1⟩, False.elim⟩)]
  unfold pr; simp

/-- The conditioned product with a modified factor at the points. -/
lemma pr_cnd_prod_le {y : KeyT ι n} {x₀ : St n} (hy : key d S ρ x₀ = y)
    (F : Fin n → St n → Prop) (Kx : Fin n → Finset (Fin n × Fin n)) (hK : KxOK S ρ Kx)
    (hF : ∀ v ∉ Zs S ρ, Modal.Random.DependsOn (F v) ↑(Kp S ρ v ∪ Kx v))
    (c : Fin n → ℝ) (hc : ∀ v ∉ Zs S ρ, pr (1 / 2) (F v) ≤ c v * pr (1 / 2) (Gk d S ρ y v)) :
    pr (1 / 2) (fun x => (Pre d S ρ x ∧ SpEq d S ρ y.2 x) ∧ ∀ v ∈ (Zs S ρ)ᶜ, F v x) ≤
      pr (1 / 2) (Cnd d S ρ y) * ∏ v ∈ (Zs S ρ)ᶜ, c v := by
  have h := pr_prodC_le (d := d) y.2 F (Gk d S ρ y) Kx (fun _ => ∅) hK
    ⟨fun _ _ a ha => absurd ha (notMem_empty a), fun _ _ _ _ _ => disjoint_empty_left _⟩ hF
    (fun v _ => dep_Gk' y v ∅) c hc
  rwa [← pr_congr (cnd_iff hy)] at h

/-- **No point of `U` has `Q`.** -/
lemma pr_cnd_noQ {y : KeyT ι n} {x₀ : St n} (hy : key d S ρ x₀ = y)
    (Q : Fin n → St n → Prop) (Kx : Fin n → Finset (Fin n × Fin n)) (hK : KxOK S ρ Kx)
    (hQ : ∀ v ∉ Zs S ρ, Modal.Random.DependsOn (Q v) ↑(Kp S ρ v ∪ Kx v))
    (hQb : ∀ v x, Q v x → bulk S v x) (U : Finset (Fin n)) (hU : U ⊆ (Zs S ρ)ᶜ)
    (hUn : ∀ v ∈ U, y.1 v = none) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ v ∈ U, c ≤ pr (1 / 2) (Q v)) :
    pr (1 / 2) (fun x => Cnd d S ρ y x ∧ ¬ ∃ v ∉ Zs S ρ, Q v x) ≤
      pr (1 / 2) (Cnd d S ρ y) * (1 - c) ^ U.card := by
  classical
  have hsub := pr_mono (p := (1 / 2 : ℝ)) half_pos' half_le_one'
    (A := fun x => Cnd d S ρ y x ∧ ¬ ∃ v ∉ Zs S ρ, Q v x)
    (B := fun x => (Pre d S ρ x ∧ SpEq d S ρ y.2 x) ∧ ∀ v ∈ (Zs S ρ)ᶜ,
      Gk d S ρ y v x ∧ ¬ Q v x) (fun x h => by
        rw [cnd_iff hy] at h
        exact ⟨h.1.1, fun v hv' => ⟨h.1.2 v hv', fun hq => h.2 ⟨v, mem_compl.1 hv', hq⟩⟩⟩)
  refine hsub.trans ?_
  have h := pr_cnd_prod_le hy (fun v x => Gk d S ρ y v x ∧ ¬ Q v x) Kx hK
    (fun v hvZ => ((dep_Gk' y v (Kx v)).and (hQ v hvZ).not).mono (by simp))
    (fun v => if v ∈ U then 1 - c else 1) (fun v hvZ => by
      split_ifs with hvU
      · have hn := hUn v hvU
        rw [pr_congr (B := fun x => bulk S v x ∧ ¬ Q v x) (fun x => by rw [Gk_none hn]),
          pr_congr (A := Gk d S ρ y v) (B := bulk S v) (fun x => Gk_none hn)]
        have hs := pr_split (Q v) (bulk S v)
        rw [pr_congr (A := fun x => Q v x ∧ bulk S v x) (B := Q v)
          (fun x => ⟨fun h => h.1, fun h => ⟨h, hQb v x h⟩⟩)] at hs
        have h1 := hc v hvU
        have h2 := pr_le_one' (bulk S v)
        have h3 := pr_nonneg' (bulk S v)
        rw [pr_congr (A := fun x => bulk S v x ∧ ¬ Q v x)
          (B := fun x => ¬ Q v x ∧ bulk S v x) (fun x => and_comm)]
        nlinarith
      · rw [one_mul]; exact pr_mono half_pos' half_le_one' fun x h => h.1)
  refine h.trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) (pr_nonneg' _))
  rw [Finset.prod_ite, prod_const, prod_const_one, mul_one, Finset.filter_mem_eq_inter,
    inter_eq_right.2 hU]

/-- **A given point has the bulk property `Q`.** -/
lemma pr_cnd_Q (hv : Valid S ρ k) (hk : 1 ≤ k) {y : KeyT ι n} {x₀ : St n}
    (hy : key d S ρ x₀ = y) {v : Fin n} (hvZ : v ∉ Zs S ρ) (Q : St n → Prop)
    (Kv : Finset (Fin n × Fin n)) (hKv : ∀ a ∈ Kv, a.1 = v ∧ a.2 ∉ Zs S ρ)
    (hQ : Modal.Random.DependsOn Q ↑(Kp S ρ v ∪ Kv)) (hQb : ∀ x, Q x → bulk S v x) :
    pr (1 / 2) (fun x => Cnd d S ρ y x ∧ Q x) ≤ pr (1 / 2) (Cnd d S ρ y) * (2 * pr (1 / 2) Q) := by
  classical
  by_cases hn : y.1 v = none
  · have hsub := pr_mono (p := (1 / 2 : ℝ)) half_pos' half_le_one'
      (A := fun x => Cnd d S ρ y x ∧ Q x)
      (B := fun x => (Pre d S ρ x ∧ SpEq d S ρ y.2 x) ∧ ∀ u ∈ (Zs S ρ)ᶜ,
        Gk d S ρ y u x ∧ (u = v → Q x)) (fun x h => by
          rw [cnd_iff hy] at h
          exact ⟨h.1.1, fun u hu => ⟨h.1.2 u hu, fun _ => h.2⟩⟩)
    refine hsub.trans ?_
    have hK : KxOK S ρ (fun u => if u = v then Kv else ∅) := by
      refine ⟨fun u _ a ha => ?_, fun u _ u' _ huu => ?_⟩
      · simp only at ha
        split_ifs at ha with h
        · subst h; exact Or.inr (hKv a ha)
        · exact absurd ha (notMem_empty a)
      · simp only
        by_cases h1 : u = v
        · subst h1; rw [if_neg (Ne.symm huu)]; exact disjoint_empty_right _
        · rw [if_neg h1]; exact disjoint_empty_left _
    have h := pr_cnd_prod_le hy (fun u x => Gk d S ρ y u x ∧ (u = v → Q x)) _ hK
      (fun u huZ => by
        have h2 : Modal.Random.DependsOn (fun x => u = v → Q x)
            ↑(Kp S ρ u ∪ if u = v then Kv else ∅) := by
          by_cases h1 : u = v
          · subst h1; simp only [if_true]
            intro x z hxz
            simp only [true_implies]
            exact hQ x z hxz
          · intro x z _; simp [h1]
        exact ((dep_Gk' y u (if u = v then Kv else ∅)).and h2).mono (by simp))
      (fun u => if u = v then 2 * pr (1 / 2) Q else 1) (fun u huZ => by
        split_ifs with h1
        · subst h1
          rw [pr_congr (A := fun x => Gk d S ρ y u x ∧ (u = u → Q x)) (B := Q)
            (fun x => ⟨fun h => h.2 rfl, fun h => ⟨(Gk_none hn).2 (hQb x h), fun _ => h⟩⟩),
            pr_congr (A := Gk d S ρ y u) (B := bulk S u) (fun x => Gk_none hn), pr_bulk hv huZ]
          have h2 : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num)
            (by omega)
          have h3 := pr_nonneg' Q
          nlinarith
        · rw [one_mul]; exact pr_mono half_pos' half_le_one' fun x h => h.1)
    refine h.trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) (pr_nonneg' _))
    rw [Finset.prod_ite_eq' _ v, if_pos (mem_compl.2 hvZ)]
  · have h0 : pr (1 / 2) (fun x => Cnd d S ρ y x ∧ Q x) = 0 := by
      rw [pr_congr (B := fun _ => False) (fun x => ⟨fun h => by
        have h1 := (cnd_iff hy x).1 h.1
        exact Gk_some hn (h1.2 v (mem_compl.2 hvZ)) (hQb x h.2), False.elim⟩)]
      unfold pr; simp
    rw [h0]
    exact mul_nonneg (pr_nonneg' _) (by have := pr_nonneg' Q; linarith)

/-! ## Hitting and missing sets of coordinates -/

/-- **Hit every set `C t`, miss `Z`.** -/
lemma pr_hit_miss_ge {κ : Type*} (T : Finset κ) (C : κ → Finset (Fin n × Fin n))
    (Z : Finset (Fin n × Fin n)) (hC : ∀ t ∈ T, (C t).Nonempty)
    (hCC : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → Disjoint (C t) (C t'))
    (hCZ : ∀ t ∈ T, Disjoint (C t) Z) :
    (1 / 2 : ℝ) ^ T.card * (1 / 2) ^ Z.card ≤
      pr (1 / 2) (fun x : St n => (∀ t ∈ T, ∃ c ∈ C t, x c = true) ∧ ∀ c ∈ Z, x c = false) := by
  have hdepC : ∀ t ∈ T, Modal.Random.DependsOn (fun x : St n => ∃ c ∈ C t, x c = true)
      ↑(C t) := fun t _ x z h => exists_congr fun c => and_congr_right fun hc => by
        rw [h c (mem_coe.2 hc)]
  rw [pr_and (Modal.Random.DependsOn.forall_finset T _ _ hdepC)
    (K' := ↑Z) (fun x z h => forall₂_congr fun c hc => by rw [h c (mem_coe.2 hc)])
    (Set.disjoint_iUnion₂_left.2 fun t ht => by rw [Finset.disjoint_coe]; exact hCZ t ht),
    pr_forall_finset T _ _ hdepC (fun t ht t' ht' h => by
      rw [Finset.disjoint_coe]; exact hCC t ht t' ht' h), pr_allFalse]
  have : (1 / 2 : ℝ) ^ T.card ≤ ∏ t ∈ T, pr (1 / 2) (fun x : St n => ∃ c ∈ C t, x c = true) := by
    rw [← prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun t ht => ?_
    rw [pr_someTrue]
    have h1 : 1 ≤ (C t).card := Finset.card_pos.2 (hC t ht)
    have : (1 - 1 / 2 : ℝ) ^ (C t).card ≤ 1 / 2 := by
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
      exact pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  have h2 : (1 - 1 / 2 : ℝ) ^ Z.card = (1 / 2) ^ Z.card := by norm_num
  rw [h2]
  exact mul_le_mul_of_nonneg_right this (by positivity)

end Modal.S224
