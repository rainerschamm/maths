import Maths.Random.S227CFrame

/-!
# S227C: conditioning on the parts, the classes `N_π` and the classes `W_o`

The key of Theorem 224 (`Modal.S224.key`: the part of every point of `S`, and for every outside
point whether it has an arrow into `S` and otherwise its profile) is extended by the class `W_o`
of every outside point (`wk`). Given `D_Z` and `keyC x = Y`:

* the event is a product (`cndC_iff`) of per-point events `GkC Y v` on the pattern of `v` and the
  arrows from `S` to `v`;
* `pr_cndC_prod_le`: comparison of products; `pr_cndC_indep`, `pr_cndC_miss`: the other arrows
  are fair coins;
* `pr_cndC_noQ`: no point of a set `U` has a property `Q`; `pr_cndC_pt`: a given point has a
  property `Q`;
* `pr_free_ge`, `pr_W_miss`: the probabilities of the per-point events that are used.
-/

set_option linter.unusedSectionVars false

namespace Modal.S227C

open Modal.S223 Modal.S224 Modal.S227 Modal.Random Modal.S236 Finset
open Modal.S207 (Rx)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : Dat7 ι} {n : ℕ}
variable {S : Finset (Fin n)} {ρ : ι → Fin n} {k : ℕ}

/-- The keys: Theorem 224's key and the class `W_o` of every point. -/
abbrev KeyC (ι : Type*) (n : ℕ) := KeyT ι n × (Fin n → Option (ι → Bool))

variable (e S ρ) in
/-- The class `W_o` of an outside point (`none` if it is not in `W`). -/
noncomputable def wc (v : Fin n) (x : St n) : Option (ι → Bool) := by
  classical exact if bulk S v x ∧ inW e S ρ v x then some (ob ρ v x) else none

variable (e S ρ) in
/-- The classes `W_o` of all points. -/
noncomputable def wk (x : St n) : Fin n → Option (ι → Bool) := by
  classical exact fun v => if v ∈ Zs S ρ then none else wc e S ρ v x

variable (e S ρ) in
/-- The key. -/
noncomputable def keyC (x : St n) : KeyC ι n := (key e.d S ρ x, wk e S ρ x)

variable (e S ρ) in
/-- The conditioned event. -/
def CndC (Y : KeyC ι n) (x : St n) : Prop := D e.d S ρ x ∧ keyC e S ρ x = Y

variable (e S ρ) in
/-- The factor of a point in the conditioned product. -/
def GkC (Y : KeyC ι n) (v : Fin n) (x : St n) : Prop :=
  Gk e.d S ρ Y.1 v x ∧ wc e S ρ v x = Y.2 v

/-- The arrows from `S` to `v`. -/
abbrev KS (S : Finset (Fin n)) (v : Fin n) : Finset (Fin n × Fin n) := S ×ˢ {v}

/-- Extra coordinates together with the arrows from `S`. -/
def kxU (S : Finset (Fin n)) (Kx : Fin n → Finset (Fin n × Fin n)) (v : Fin n) :
    Finset (Fin n × Fin n) := KS S v ∪ Kx v

lemma wc_eq_some {v : Fin n} {x : St n} {o : ι → Bool} :
    wc e S ρ v x = some o ↔ bulk S v x ∧ inW e S ρ v x ∧ ob ρ v x = o := by
  classical
  unfold wc
  split_ifs with h
  · rw [Option.some.injEq]; exact ⟨fun h' => ⟨h.1, h.2, h'⟩, fun h' => h'.2.2⟩
  · exact ⟨fun h' => absurd h' (by simp), fun h' => absurd ⟨h'.1, h'.2.1⟩ h⟩

lemma wc_eq_none {v : Fin n} {x : St n} :
    wc e S ρ v x = none ↔ ¬ (bulk S v x ∧ inW e S ρ v x) := by
  classical
  unfold wc
  split_ifs with h <;> simp [h]

lemma dep_wc (v : Fin n) (c : Option (ι → Bool)) :
    Modal.Random.DependsOn (fun x : St n => wc e S ρ v x = c) ↑(Kp S ρ v ∪ KS S v) := by
  classical
  intro x y h
  have h1 : ∀ a ∈ (↑(Kp S ρ v) : Set _), x a = y a := fun a ha =>
    h a (by simp only [coe_union]; exact Or.inl ha)
  have hb := dep_bulk (S := S) (ρ := ρ) v x y h1
  have hw := dep_inW (e := e) (S := S) (ρ := ρ) v x y h
  have ho : ob ρ v x = ob ρ v y := ob_eq h1
  by_cases hx : bulk S v x ∧ inW e S ρ v x
  · have hy : bulk S v y ∧ inW e S ρ v y := ⟨hb.1 hx.1, hw.1 hx.2⟩
    simp only [wc, if_pos hx, if_pos hy, ho]
  · have hy : ¬ (bulk S v y ∧ inW e S ρ v y) := fun hy => hx ⟨hb.2 hy.1, hw.2 hy.2⟩
    simp only [wc, if_neg hx, if_neg hy]

lemma dep_GkC (Y : KeyC ι n) (v : Fin n) :
    Modal.Random.DependsOn (GkC e S ρ Y v) ↑(Kp S ρ v ∪ KS S v) :=
  ((dep_Gk Y.1 v).and (dep_wc v (Y.2 v))).mono (by
    intro a; simp only [coe_union, Set.mem_union]; tauto)

lemma kx_col (hv : Valid S ρ k) : KxOK S ρ (KS S) :=
  ⟨fun v _ a ha => Or.inl ⟨mem_singleton.1 (mem_product.1 ha).2,
      S_notRole hv (mem_product.1 ha).1⟩,
    fun v _ v' _ h => disjoint_left.2 fun a h1 h2 =>
      h ((mem_singleton.1 (mem_product.1 h1).2).symm.trans
        (mem_singleton.1 (mem_product.1 h2).2))⟩

lemma kxU_ok (hv : Valid S ρ k) {Kx : Fin n → Finset (Fin n × Fin n)} (hK : KxOK S ρ Kx) :
    KxOK S ρ (kxU S Kx) := by
  have key : ∀ v ∉ Zs S ρ, ∀ v' ∉ Zs S ρ, v ≠ v' → ∀ a, a ∈ KS S v → a ∈ Kx v' → False := by
    intro v _ v' hvZ' h a h1 h2
    obtain ⟨s1, s2⟩ := mem_product.1 h1
    rw [mem_singleton] at s2
    rcases hK.1 v' hvZ' a h2 with ⟨e1, -⟩ | ⟨e1, -⟩
    · exact h (s2.symm.trans e1)
    · exact hvZ' (S_sub_Zs (e1 ▸ s1))
  refine ⟨fun v hvZ a ha => ?_, fun v hvZ v' hvZ' h => ?_⟩
  · rcases mem_union.1 ha with ha | ha
    · exact (kx_col hv).1 v hvZ a ha
    · exact hK.1 v hvZ a ha
  · rw [disjoint_left]
    intro a h1 h2
    rcases mem_union.1 h1 with h1 | h1 <;> rcases mem_union.1 h2 with h2 | h2
    · exact disjoint_left.1 ((kx_col hv).2 v hvZ v' hvZ' h) h1 h2
    · exact key v hvZ v' hvZ' h a h1 h2
    · exact key v' hvZ' v hvZ (Ne.symm h) a h2 h1
    · exact disjoint_left.1 (hK.2 v hvZ v' hvZ' h) h1 h2

lemma wk_eq_iff {Y2 : Fin n → Option (ι → Bool)} {x₀ : St n} (hy : wk e S ρ x₀ = Y2)
    (x : St n) : wk e S ρ x = Y2 ↔ ∀ v ∈ (Zs S ρ)ᶜ, wc e S ρ v x = Y2 v := by
  classical
  subst hy
  constructor
  · intro h v hv
    have := congrFun h v
    simpa [wk, mem_compl.1 hv] using this
  · intro h
    funext v
    by_cases hv : v ∈ Zs S ρ
    · simp [wk, hv]
    · have := h v (mem_compl.2 hv)
      simpa [wk, hv] using this

/-- **The conditioned event as a product.** -/
lemma cndC_iff {Y : KeyC ι n} {x₀ : St n} (hy : keyC e S ρ x₀ = Y) (x : St n) :
    CndC e S ρ Y x ↔ (Pre e.d S ρ x ∧ SpEq e.d S ρ Y.1.2 x) ∧
      ∀ v ∈ (Zs S ρ)ᶜ, GkC e S ρ Y v x := by
  have h1 : key e.d S ρ x₀ = Y.1 := congrArg Prod.fst hy
  have h2 : wk e S ρ x₀ = Y.2 := congrArg Prod.snd hy
  have hc := cnd_iff (d := e.d) h1 x
  unfold Cnd at hc
  have hk : keyC e S ρ x = Y ↔ key e.d S ρ x = Y.1 ∧ wk e S ρ x = Y.2 := by
    unfold keyC; exact Prod.ext_iff
  unfold CndC GkC
  rw [hk, wk_eq_iff h2]
  constructor
  · rintro ⟨hD, hk', hw⟩
    obtain ⟨hP, hG⟩ := hc.1 ⟨hD, hk'⟩
    exact ⟨hP, fun v hv => ⟨hG v hv, hw v hv⟩⟩
  · rintro ⟨hP, hG⟩
    obtain ⟨hD, hk'⟩ := hc.2 ⟨hP, fun v hv => (hG v hv).1⟩
    exact ⟨hD, hk', fun v hv => (hG v hv).2⟩

lemma CndC_empty {Y : KeyC ι n} (h : ¬ ∃ x₁, CndC e S ρ Y x₁) (A : St n → Prop) :
    pr (1 / 2) (fun x => CndC e S ρ Y x ∧ A x) = 0 := by
  rw [pr_congr (B := fun _ => False) (fun x => ⟨fun h' => h ⟨x, h'.1⟩, False.elim⟩)]
  unfold pr; simp

/-- **Comparison with the conditioned product.** -/
lemma pr_cndC_prod_le (hv : Valid S ρ k) {Y : KeyC ι n} {x₀ : St n}
    (hy : keyC e S ρ x₀ = Y) (F : Fin n → St n → Prop)
    (Kx : Fin n → Finset (Fin n × Fin n)) (hK : KxOK S ρ Kx)
    (hF : ∀ v ∉ Zs S ρ, Modal.Random.DependsOn (F v) ↑(Kp S ρ v ∪ Kx v))
    (c : Fin n → ℝ) (hc : ∀ v ∉ Zs S ρ, pr (1 / 2) (F v) ≤ c v * pr (1 / 2) (GkC e S ρ Y v)) :
    pr (1 / 2) (fun x => (Pre e.d S ρ x ∧ SpEq e.d S ρ Y.1.2 x) ∧ ∀ v ∈ (Zs S ρ)ᶜ, F v x) ≤
      pr (1 / 2) (CndC e S ρ Y) * ∏ v ∈ (Zs S ρ)ᶜ, c v := by
  have h := pr_prodC_le (d := e.d) Y.1.2 F (GkC e S ρ Y) Kx (KS S) hK (kx_col hv) hF
    (fun v _ => dep_GkC Y v) c hc
  rwa [← pr_congr (cndC_iff hy)] at h

/-- **An event on the other coordinates is independent of the conditioned event.** -/
lemma pr_cndC_indep {Y : KeyC ι n} {x₀ : St n} (hy : keyC e S ρ x₀ = Y) (X : St n → Prop)
    (K : Finset (Fin n × Fin n)) (hX : Modal.Random.DependsOn X ↑K)
    (hK : ∀ a ∈ K, a ∉ SPset e.d S ρ ∪ PreSet e.d S ρ ∧
      ∀ v ∉ Zs S ρ, a ∉ Kp S ρ v ∪ KS S v) :
    pr (1 / 2) (fun x => CndC e S ρ Y x ∧ X x) =
      pr (1 / 2) (CndC e S ρ Y) * pr (1 / 2) X := by
  rw [pr_congr (B := fun x => ((Pre e.d S ρ x ∧ SpEq e.d S ρ Y.1.2 x) ∧
      ∀ v ∈ (Zs S ρ)ᶜ, GkC e S ρ Y v x) ∧ X x) (fun x => by rw [cndC_iff hy]),
    pr_congr (cndC_iff hy)]
  refine pr_and ((dep_PreSp (d := e.d) (S := S) (ρ := ρ) Y.1.2).and
    (Modal.Random.DependsOn.forall_finset _ (GkC e S ρ Y) (fun v => ↑(Kp S ρ v ∪ KS S v))
      fun v _ => dep_GkC Y v)) hX ?_
  rw [Set.disjoint_union_left]
  refine ⟨?_, Set.disjoint_iUnion₂_left.2 fun v hv' => ?_⟩
  · rw [Finset.disjoint_coe, disjoint_left]; exact fun a h1 h2 => (hK a h2).1 h1
  · rw [Finset.disjoint_coe, disjoint_left]
    exact fun a h1 h2 => (hK a h2).2 v (mem_compl.1 hv') h1

/-- **Fair coins given the key.** -/
lemma pr_cndC_miss {Y : KeyC ι n} {x₀ : St n} (hy : keyC e S ρ x₀ = Y)
    (K : Finset (Fin n × Fin n))
    (hK : ∀ a ∈ K, a ∉ SPset e.d S ρ ∪ PreSet e.d S ρ ∧
      ∀ v ∉ Zs S ρ, a ∉ Kp S ρ v ∪ KS S v) :
    pr (1 / 2) (fun x => CndC e S ρ Y x ∧ ∀ c ∈ K, x c = false) =
      pr (1 / 2) (CndC e S ρ Y) * (1 / 2) ^ K.card := by
  rw [pr_cndC_indep hy _ K (fun x z h => forall₂_congr fun c hc => by
    rw [h c (mem_coe.2 hc)]) hK, pr_allFalse]
  norm_num

/-- An arrow between two outside points is free. -/
lemma free_OO {u c : Fin n} (hu : u ∉ Zs S ρ) (hc : c ∉ Zs S ρ) :
    (u, c) ∉ SPset e.d S ρ ∪ PreSet e.d S ρ ∧ ∀ v ∉ Zs S ρ, (u, c) ∉ Kp S ρ v ∪ KS S v := by
  refine ⟨notMem_SP_of_O (Or.inr hc), fun v _ h => ?_⟩
  rcases mem_union.1 h with h | h
  · rcases Kp_cases h with ⟨-, e2⟩ | ⟨-, e2⟩
    · exact hc e2
    · exact hu (image_sub_Zs e2)
  · exact hu (S_sub_Zs (mem_product.1 h).1)

/-- A union bound inside the conditioned event. -/
lemma pr_cndC_exists_le {Y : KeyC ι n} {κ : Type*} (s : Finset κ) (A : κ → St n → Prop)
    (b : κ → ℝ) (h : ∀ i ∈ s, pr (1 / 2) (fun x => CndC e S ρ Y x ∧ A i x) ≤
      pr (1 / 2) (CndC e S ρ Y) * b i) :
    pr (1 / 2) (fun x => CndC e S ρ Y x ∧ ∃ i ∈ s, A i x) ≤
      pr (1 / 2) (CndC e S ρ Y) * ∑ i ∈ s, b i := by
  rw [pr_congr (B := fun x => ∃ i ∈ s, CndC e S ρ Y x ∧ A i x) (fun x => by
    constructor
    · rintro ⟨h1, i, hi, h2⟩; exact ⟨i, hi, h1, h2⟩
    · rintro ⟨i, hi, h1, h2⟩; exact ⟨h1, i, hi, h2⟩), Finset.mul_sum]
  exact (pr_exists_le half_pos' half_le_one' _ _).trans (Finset.sum_le_sum h)

/-- **No point of `U` has `Q`.** -/
lemma pr_cndC_noQ (hv : Valid S ρ k) {Y : KeyC ι n} {x₀ : St n} (hy : keyC e S ρ x₀ = Y)
    (Q : Fin n → St n → Prop) (Kx : Fin n → Finset (Fin n × Fin n)) (hK : KxOK S ρ Kx)
    (hQ : ∀ v ∉ Zs S ρ, Modal.Random.DependsOn (Q v) ↑(Kp S ρ v ∪ kxU S Kx v))
    (U : Finset (Fin n)) (hU : U ⊆ (Zs S ρ)ᶜ)
    (hQb : ∀ v ∈ U, ∀ x, Q v x → GkC e S ρ Y v x) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ v ∈ U, c ≤ pr (1 / 2) (Q v)) :
    pr (1 / 2) (fun x => CndC e S ρ Y x ∧ ¬ ∃ v ∉ Zs S ρ, Q v x) ≤
      pr (1 / 2) (CndC e S ρ Y) * (1 - c) ^ U.card := by
  classical
  have hsub := pr_mono (p := (1 / 2 : ℝ)) half_pos' half_le_one'
    (A := fun x => CndC e S ρ Y x ∧ ¬ ∃ v ∉ Zs S ρ, Q v x)
    (B := fun x => (Pre e.d S ρ x ∧ SpEq e.d S ρ Y.1.2 x) ∧ ∀ v ∈ (Zs S ρ)ᶜ,
      GkC e S ρ Y v x ∧ ¬ Q v x) (fun x h => by
        rw [cndC_iff hy] at h
        exact ⟨h.1.1, fun v hv' => ⟨h.1.2 v hv', fun hq => h.2 ⟨v, mem_compl.1 hv', hq⟩⟩⟩)
  refine hsub.trans ?_
  have h := pr_cndC_prod_le hv hy (fun v x => GkC e S ρ Y v x ∧ ¬ Q v x) (kxU S Kx)
    (kxU_ok hv hK)
    (fun v hvZ => ((dep_GkC Y v).and (hQ v hvZ).not).mono (by
      intro a; simp only [kxU, coe_union, Set.mem_union]; tauto))
    (fun v => if v ∈ U then 1 - c else 1) (fun v hvZ => by
      split_ifs with hvU
      · have hs := pr_split (Q v) (GkC e S ρ Y v)
        rw [pr_congr (A := fun x => Q v x ∧ GkC e S ρ Y v x) (B := Q v)
          (fun x => ⟨fun h => h.1, fun h => ⟨h, hQb v hvU x h⟩⟩)] at hs
        have h1 := hc v hvU
        have h2 := pr_le_one' (GkC e S ρ Y v)
        rw [pr_congr (A := fun x => GkC e S ρ Y v x ∧ ¬ Q v x)
          (B := fun x => ¬ Q v x ∧ GkC e S ρ Y v x) (fun x => and_comm)]
        nlinarith
      · rw [one_mul]; exact pr_mono half_pos' half_le_one' fun x h => h.1)
  refine h.trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) (pr_nonneg' _))
  rw [Finset.prod_ite, prod_const, prod_const_one, mul_one, Finset.filter_mem_eq_inter,
    inter_eq_right.2 hU]

/-- **A given outside point has the property `Q`.** -/
lemma pr_cndC_pt (hv : Valid S ρ k) {Y : KeyC ι n} {x₀ : St n} (hy : keyC e S ρ x₀ = Y)
    {v : Fin n} (hvZ : v ∉ Zs S ρ) (Q : St n → Prop) (Kv : Finset (Fin n × Fin n))
    (hKv : ∀ a ∈ Kv, (a.2 = v ∧ a.1 ∉ univ.image ρ) ∨ (a.1 = v ∧ a.2 ∉ Zs S ρ))
    (hQ : Modal.Random.DependsOn Q ↑(Kp S ρ v ∪ (KS S v ∪ Kv))) {c : ℝ}
    (hc : pr (1 / 2) (fun x => GkC e S ρ Y v x ∧ Q x) ≤ c * pr (1 / 2) (GkC e S ρ Y v)) :
    pr (1 / 2) (fun x => CndC e S ρ Y x ∧ Q x) ≤ pr (1 / 2) (CndC e S ρ Y) * c := by
  classical
  have hsub := pr_mono (p := (1 / 2 : ℝ)) half_pos' half_le_one'
    (A := fun x => CndC e S ρ Y x ∧ Q x)
    (B := fun x => (Pre e.d S ρ x ∧ SpEq e.d S ρ Y.1.2 x) ∧ ∀ u ∈ (Zs S ρ)ᶜ,
      GkC e S ρ Y u x ∧ (u = v → Q x)) (fun x h => by
        rw [cndC_iff hy] at h
        exact ⟨h.1.1, fun u hu => ⟨h.1.2 u hu, fun _ => h.2⟩⟩)
  refine hsub.trans ?_
  have hK : KxOK S ρ (fun u => if u = v then Kv else ∅) := by
    refine ⟨fun u _ a ha => ?_, fun u _ u' _ huu => ?_⟩
    · simp only at ha
      split_ifs at ha with h
      · subst h; exact hKv a ha
      · exact absurd ha (notMem_empty a)
    · simp only
      by_cases h1 : u = v
      · subst h1; rw [if_neg (Ne.symm huu)]; exact disjoint_empty_right _
      · rw [if_neg h1]; exact disjoint_empty_left _
  have h := pr_cndC_prod_le hv hy (fun u x => GkC e S ρ Y u x ∧ (u = v → Q x)) _
    (kxU_ok hv hK)
    (fun u huZ => by
      have h2 : Modal.Random.DependsOn (fun x => u = v → Q x)
          ↑(Kp S ρ u ∪ kxU S (fun u => if u = v then Kv else ∅) u) := by
        by_cases h1 : u = v
        · subst h1
          intro x z hxz
          simp only [true_implies]
          exact hQ x z (fun a ha => hxz a (by
            simp only [kxU, if_true, coe_union, Set.mem_union] at ha ⊢; exact ha))
        · intro x z _; simp [h1]
      exact ((dep_GkC Y u).and h2).mono (by
        intro a; simp only [kxU, coe_union, Set.mem_union]; tauto))
    (fun u => if u = v then c else 1) (fun u huZ => by
      split_ifs with h1
      · subst h1
        rw [pr_congr (A := fun x => GkC e S ρ Y u x ∧ (u = u → Q x))
          (B := fun x => GkC e S ρ Y u x ∧ Q x) (fun x => by simp)]
        exact hc
      · rw [one_mul]; exact pr_mono half_pos' half_le_one' fun x h => h.1)
  refine h.trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) (pr_nonneg' _))
  rw [Finset.prod_ite_eq' _ v, if_pos (mem_compl.2 hvZ)]

/-! ## The factors -/

lemma GkC_free_iff {Y : KeyC ι n} {v : Fin n} (h1 : Y.1.1 v = none) (h2 : Y.2 v = none)
    {x : St n} : GkC e S ρ Y v x ↔ bulk S v x ∧ ¬ inW e S ρ v x := by
  unfold GkC; rw [Gk_none h1, h2, wc_eq_none]; tauto

lemma GkC_W_iff {Y : KeyC ι n} {v : Fin n} {o : ι → Bool} (h1 : Y.1.1 v = none)
    (h2 : Y.2 v = some o) {x : St n} :
    GkC e S ρ Y v x ↔ bulk S v x ∧ inW e S ρ v x ∧ ob ρ v x = o := by
  unfold GkC; rw [Gk_none h1, h2, wc_eq_some]; tauto

lemma GkC_nb {Y : KeyC ι n} {v : Fin n} (h1 : Y.1.1 v ≠ none) {x : St n}
    (h : GkC e S ρ Y v x) : ¬ bulk S v x := Gk_some h1 h.1

lemma dep_bulk_row (v : Fin n) :
    Modal.Random.DependsOn (bulk S v) (↑({v} ×ˢ S) : Set (Fin n × Fin n)) := fun x y h =>
  exists_congr fun a => and_congr_right fun ha => by
    rw [h (v, a) (mem_coe.2 (mem_product.2 ⟨mem_singleton_self v, ha⟩))]

lemma disj_row_KS (hv : Valid S ρ k) {v : Fin n} (hvZ : v ∉ Zs S ρ) :
    Disjoint (↑({v} ×ˢ S) : Set (Fin n × Fin n)) ↑(KS S v) := by
  rw [Finset.disjoint_coe, disjoint_left]
  intro a h1 h2
  have e1 := mem_singleton.1 (mem_product.1 h1).1
  exact hvZ (S_sub_Zs (e1 ▸ (mem_product.1 h2).1))

/-- A point with an arrow into `S` is outside `W` with probability at least `1/4`. -/
lemma pr_free_ge (hv : Valid S ρ k) (hk : 1 ≤ k) {v : Fin n} (hvZ : v ∉ Zs S ρ) :
    1 / 4 ≤ pr (1 / 2) (fun x => bulk S v x ∧ ¬ inW e S ρ v x) := by
  have h := pr_and (p := (1 / 2 : ℝ)) (dep_bulk_row (S := S) v) (K' := ↑(KS S v))
    (B := fun x : St n => ∃ c ∈ KS S v, x c = true)
    (fun x z h => exists_congr fun c => and_congr_right fun hc => by rw [h c (mem_coe.2 hc)])
    (disj_row_KS hv hvZ)
  rw [pr_bulk hv hvZ, pr_someTrue, card_product, card_singleton, mul_one, hv.1] at h
  have ht : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  have ht0 : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
  have hm := pr_mono (p := (1 / 2 : ℝ)) half_pos' half_le_one'
    (A := fun x => bulk S v x ∧ ∃ c ∈ KS S v, x c = true)
    (B := fun x => bulk S v x ∧ ¬ inW e S ρ v x) (fun x hx => ⟨hx.1, notW_of (by
      obtain ⟨⟨a, b⟩, hc, hx'⟩ := hx.2
      obtain ⟨ha, hb⟩ := mem_product.1 hc
      rw [mem_singleton] at hb
      simp only at hb
      exact ⟨a, ha, hb ▸ hx'⟩)⟩)
  rw [h] at hm
  norm_num at hm
  nlinarith

/-- The event "`v ∈ W` with the profile `o`" without the arrow into `S`. -/
lemma dep_Wo (v : Fin n) (o : ι → Bool) :
    Modal.Random.DependsOn (fun x : St n => inW e S ρ v x ∧ ob ρ v x = o)
      (↑(KS S v) ∪ Set.range (roleArr ρ v)) := by
  intro x y h
  have h1 : ∀ a ∈ S, x (a, v) = y (a, v) := fun a ha => h _ (Or.inl (by simp [ha]))
  have h2 : ∀ j, x (ρ j, v) = y (ρ j, v) := fun j => h _ (Or.inr ⟨Sum.inr j, rfl⟩)
  have h3 : ob ρ v x = ob ρ v y := funext fun j => h _ (Or.inr ⟨Sum.inl j, rfl⟩)
  show (inW e S ρ v x ∧ ob ρ v x = o) ↔ (inW e S ρ v y ∧ ob ρ v y = o)
  rw [h3]
  unfold inW
  refine and_congr (and_congr (forall₂_congr fun a ha => by rw [h1 a ha])
    (forall_congr' fun j => imp_congr_right fun _ => by rw [h2 j])) Iff.rfl

lemma disj_row_Wo (hv : Valid S ρ k) {v : Fin n} (hvZ : v ∉ Zs S ρ) :
    Disjoint (↑({v} ×ˢ S) : Set (Fin n × Fin n)) (↑(KS S v) ∪ Set.range (roleArr ρ v)) :=
  Set.disjoint_union_right.2 ⟨disj_row_KS hv hvZ, disj_noS_roles hv hvZ⟩

/-- **A point of the class `W_o` misses a set `A ⊆ S`.** -/
lemma pr_W_miss (hv : Valid S ρ k) (hk : 1 ≤ k) {v : Fin n} (hvZ : v ∉ Zs S ρ) (o : ι → Bool)
    {A : Finset (Fin n)} (hA : A ⊆ S) :
    pr (1 / 2) (fun x => (bulk S v x ∧ inW e S ρ v x ∧ ob ρ v x = o) ∧
      ∀ a ∈ A, x (v, a) = false) ≤
      2 * (1 / 2) ^ A.card *
        pr (1 / 2) (fun x => bulk S v x ∧ inW e S ρ v x ∧ ob ρ v x = o) := by
  set W : St n → Prop := fun x => inW e S ρ v x ∧ ob ρ v x = o
  have hsub : (↑({v} ×ˢ A) : Set (Fin n × Fin n)) ⊆ ↑({v} ×ˢ S) := by
    intro a ha
    rw [mem_coe, mem_product] at ha ⊢
    exact ⟨ha.1, hA ha.2⟩
  have h1 := pr_and (p := (1 / 2 : ℝ)) (K := ↑({v} ×ˢ A))
    (A := fun x : St n => ∀ c ∈ {v} ×ˢ A, x c = false)
    (fun x z h => forall₂_congr fun c hc => by rw [h c (mem_coe.2 hc)])
    (dep_Wo (e := e) (S := S) v o) ((disj_row_Wo hv hvZ).mono_left hsub)
  rw [pr_allFalse, card_product, card_singleton, one_mul] at h1
  have h2 := pr_and (p := (1 / 2 : ℝ)) (dep_bulk_row (S := S) v) (dep_Wo (e := e) (S := S) v o)
    (disj_row_Wo hv hvZ)
  rw [pr_bulk hv hvZ] at h2
  have hm := pr_mono (p := (1 / 2 : ℝ)) half_pos' half_le_one'
    (A := fun x => (bulk S v x ∧ inW e S ρ v x ∧ ob ρ v x = o) ∧ ∀ a ∈ A, x (v, a) = false)
    (B := fun x => (∀ c ∈ {v} ×ˢ A, x c = false) ∧ W x) (fun x hx => ⟨fun c hc => by
      obtain ⟨c1, c2⟩ := c
      obtain ⟨hc1, hc2⟩ := mem_product.1 hc
      rw [mem_singleton] at hc1
      simp only at hc1 hc2
      rw [hc1]; exact hx.2 c2 hc2, hx.1.2⟩)
  have ht : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  have hW := pr_nonneg' W
  have hA0 : (0 : ℝ) ≤ (1 / 2) ^ A.card := by positivity
  have e2 : pr (1 / 2) (fun x => bulk S v x ∧ inW e S ρ v x ∧ ob ρ v x = o) =
      (1 - (1 / 2) ^ k) * pr (1 / 2) W := h2
  rw [e2]
  rw [h1] at hm
  norm_num at hm ⊢
  have : (1 / 2 : ℝ) ^ A.card * pr (1 / 2) W ≤
      2 * (1 / 2) ^ A.card * ((1 - (1 / 2) ^ k) * pr (1 / 2) W) := by
    have : (0 : ℝ) ≤ (1 / 2) ^ A.card * pr (1 / 2) W := mul_nonneg hA0 hW
    nlinarith
  norm_num at this
  linarith

end Modal.S227C
