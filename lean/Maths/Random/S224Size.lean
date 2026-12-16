import Maths.Random.S224Cond

/-!
# S224: the sizes of the parts and of the classes (the book's (P1), (P2))

Chebyshev given `D_Z` (`Modal.S207.s207_cheb`), with the exact first and second factorial moments:

* `cheb_S`: `|S_I| = #{a ∈ S : Spart a = I}` has mean `k 2^{-|P₀|}`: the arrows from `S` to `P₀`
  are fair coins, independent of `D_Z`;
* `cheb_N`: `|N_π|` has mean `|O| 2^{-k} ω'(π)/pok` (as `pr_D_inE` of Theorem 223 for `E`).
-/

set_option linter.unusedSectionVars false

namespace Modal.S224

open Modal.S223 Modal.Random Modal.S236 Finset
open Modal.S207 (Rx)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : Dat ι} {n : ℕ}
variable {S : Finset (Fin n)} {ρ : ι → Fin n} {k : ℕ}

/-! ## The parts -/

lemma dep_Spart (a : Fin n) (I : ι → Bool) :
    Modal.Random.DependsOn (fun x : St n => Spart d ρ x a = I) ↑({a} ×ˢ (P0 d).image ρ) := by
  intro x y h
  have e : Spart d ρ x a = Spart d ρ y a := by
    funext j
    simp only [Spart]
    split_ifs with hj
    · rfl
    · exact h (a, ρ j) (mem_coe.2 (mem_product.2 ⟨mem_singleton_self a,
        mem_image.2 ⟨j, by simp [P0, hj], rfl⟩⟩))
  simp only [e]

lemma pr_Spart (hv : Valid S ρ k) (a : Fin n) {I : ι → Bool} (hI : vPart d I) :
    pr (1 / 2) (fun x : St n => Spart d ρ x a = I) = (1 / 2) ^ (P0 d).card := by
  classical
  have h := pr_coords (n := n) (κ := {j // d.cin j = false}) (fun c => (a, ρ c.1))
    (fun c c' h => Subtype.ext (hv.2.1 (Prod.mk.inj h).2)) (fun c => I c.1)
  have hc : Fintype.card {j // d.cin j = false} = (P0 d).card := by
    rw [Fintype.card_subtype]; rfl
  rw [hc] at h
  rw [← h]
  refine pr_congr fun x => ⟨fun e c => ?_, fun e => funext fun j => ?_⟩
  · rw [← e]; simp [Spart, c.2]
  · simp only [Spart]
    split_ifs with hj
    · by_contra hne
      exact absurd (hI j (by cases h' : I j <;> simp_all)) (by simp [hj])
    · exact e ⟨j, by simpa using hj⟩

lemma SP_disj_Pre (hv : Valid S ρ k) {a : Fin n × Fin n} (h1 : a ∈ SPset d S ρ) :
    a ∉ PreSet d S ρ := by
  obtain ⟨ha, hb⟩ := mem_product.1 h1
  obtain ⟨j, hj, hjb⟩ := mem_image.1 hb
  have hj' : d.cin j = false := by simpa [P0] using hj
  intro h
  rcases a with ⟨a, b⟩
  simp only at ha hjb
  subst hjb
  unfold PreSet at h
  simp only [mem_union, mem_product, mem_biUnion, mem_filter, mem_univ, true_and,
    mem_singleton, mem_image] at h
  rcases h with ((⟨-, h⟩ | ⟨j', hj'', -, h⟩) | ⟨j', -, h, -⟩) | ⟨⟨j1, j2⟩, h⟩
  · exact hv.2.2 j h
  · rw [hv.2.1 h] at hj'; simp [hj'] at hj''
  · exact hv.2.2 j' (h ▸ ha)
  · simp only [Prod.mk.injEq] at h; exact hv.2.2 j1 (h.1 ▸ ha)

/-- An event on the arrows from `S` to `P₀` is independent of `D_Z`. -/
lemma pr_D_SP (hv : Valid S ρ k) (X : St n → Prop) (K : Finset (Fin n × Fin n))
    (hK : K ⊆ SPset d S ρ) (hX : Modal.Random.DependsOn X ↑K) :
    pr (1 / 2) (fun x => D d S ρ x ∧ X x) = PD d n k * pr (1 / 2) X := by
  rw [pr_and dep_D hX, pr_D hv]
  rw [Set.disjoint_union_left]
  refine ⟨?_, Set.disjoint_iUnion₂_left.2 fun v hv' => ?_⟩
  · rw [Finset.disjoint_coe, disjoint_left]
    exact fun a h1 h2 => SP_disj_Pre hv (hK h2) h1
  · rw [Finset.disjoint_coe, disjoint_left]
    exact fun a h1 h2 => Kp_notMem_SP (d := d) (mem_compl.1 hv') h1
      (mem_union_left _ (hK h2))

lemma single_SP {a : Fin n} (ha : a ∈ S) : {a} ×ˢ (P0 d).image ρ ⊆ SPset d S ρ := by
  intro b hb
  obtain ⟨h1, h2⟩ := mem_product.1 hb
  exact mem_product.2 ⟨(mem_singleton.1 h1) ▸ ha, h2⟩

/-- **Chebyshev for `|S_I|`.** -/
theorem cheb_S (hv : Valid S ρ k) {I : ι → Bool} (hI : vPart d I) {s : ℝ} (hs : 0 < s) :
    pr (1 / 2) (fun x => D d S ρ x ∧
      s ≤ |((S.filter fun a => Spart d ρ x a = I).card : ℝ) - k * (1 / 2) ^ (P0 d).card|) ≤
      PD d n k * (k * (1 / 2) ^ (P0 d).card / s ^ 2) := by
  classical
  have h := Modal.S207.s207_cheb S (D d S ρ) (fun a x => Spart d ρ x a = I)
    (t := (1 / 2) ^ (P0 d).card) (by positivity)
    (fun a ha => by
      rw [pr_D_SP hv _ _ (single_SP ha) (dep_Spart a I), pr_Spart hv a hI, pr_D hv]; ring)
    (fun a ha b hb hab => by
      have hsub : {a} ×ˢ (P0 d).image ρ ∪ {b} ×ˢ (P0 d).image ρ ⊆ SPset d S ρ :=
        union_subset (single_SP ha) (single_SP hb)
      have hdep : Modal.Random.DependsOn (fun x => Spart d ρ x a = I ∧ Spart d ρ x b = I)
          ↑({a} ×ˢ (P0 d).image ρ ∪ {b} ×ˢ (P0 d).image ρ) :=
        ((dep_Spart a I).and (dep_Spart b I)).mono (by simp)
      rw [pr_D_SP hv _ _ hsub hdep, pr_and (dep_Spart a I) (dep_Spart b I), pr_Spart hv a hI,
        pr_Spart hv b hI, pr_D hv]
      · ring
      · rw [Finset.disjoint_coe, disjoint_left]
        intro c h1 h2
        exact hab ((mem_singleton.1 (mem_product.1 h1).1).symm.trans
          (mem_singleton.1 (mem_product.1 h2).1)))
    hs
  rw [pr_D hv, hv.1] at h
  refine le_trans (le_of_eq (pr_congr fun x => ?_)) h
  exact Iff.of_eq (by congr!)

/-! ## The classes -/

/-- In the class `N_π`. -/
def inN (π : ι → Bool) (u : Fin n) (x : St n) : Prop := ¬ bulk S u x ∧ ob ρ u x = π

lemma ok_inN_iff {π : ι → Bool} {v : Fin n} {x : St n} :
    ok d S ρ v x ∧ inN (S := S) (ρ := ρ) π v x ↔
      ¬ bulk S v x ∧ (ob ρ v x = π ∧ d.forb (ob ρ v x) (ib ρ v x) = false) := by
  unfold ok inN
  constructor
  · rintro ⟨h1 | h1, h2, h3⟩
    · exact absurd h1 h2
    · exact ⟨h2, h3, h1⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨Or.inr h3, h1, h2⟩

lemma dep_inN (π : ι → Bool) (v : Fin n) :
    Modal.Random.DependsOn (inN (S := S) (ρ := ρ) π v) ↑(Kp S ρ v) := by
  intro x y h
  unfold inN
  rw [dep_bulk v x y h, ob_eq h]

lemma pr_ok_inN (hv : Valid S ρ k) {v : Fin n} (hvZ : v ∉ Zs S ρ) (π : ι → Bool) :
    pr (1 / 2) (fun x => ok d S ρ v x ∧ inN (S := S) (ρ := ρ) π v x) =
      (1 / 2) ^ k * w d π := by
  classical
  rw [pr_congr (fun x => ok_inN_iff)]
  exact pr_pat_nb hv hvZ (fun o i => o = π ∧ d.forb o i = false)

lemma pr_D_inN (hv : Valid S ρ k) (hk : 1 ≤ k) (π : ι → Bool) (X : Finset (Fin n))
    (hX : X ⊆ (Zs S ρ)ᶜ) :
    pr (1 / 2) (fun x => D d S ρ x ∧ ∀ u ∈ X, inN (S := S) (ρ := ρ) π u x) =
      PD d n k * ((1 / 2) ^ k * w d π / pok d k) ^ X.card := by
  have h := pr_prod_ratio (d := d) hv hk
    (fun v x => ok d S ρ v x ∧ (v ∈ X → inN (S := S) (ρ := ρ) π v x))
    (fun _ => ∅) regOK_empty (fun v _ => by
      intro x y h
      have h1 : ∀ a ∈ (↑(Kp S ρ v) : Set _), x a = y a := fun a ha =>
        h a (by simp only [coe_union]; exact Or.inl ha)
      simp only
      rw [dep_ok v x y h1, dep_inN π v x y h1])
  have e : ∀ v ∈ (Zs S ρ)ᶜ, pr (1 / 2) (fun x => ok d S ρ v x ∧
      (v ∈ X → inN (S := S) (ρ := ρ) π v x)) / pok d k =
      if v ∈ X then (1 / 2) ^ k * w d π / pok d k else 1 := by
    intro v hv'
    have hpos := pok_pos (d := d) hk
    by_cases hvX : v ∈ X
    · rw [if_pos hvX, pr_congr (B := fun x => ok d S ρ v x ∧ inN (S := S) (ρ := ρ) π v x)
        (fun x => by simp [hvX]), pr_ok_inN hv (mem_compl.1 hv')]
    · rw [if_neg hvX, pr_congr (B := ok d S ρ v) (fun x => by simp [hvX]),
        pr_ok hv (mem_compl.1 hv'), div_self hpos.ne']
  rw [Finset.prod_congr rfl e, Finset.prod_ite, prod_const, prod_const_one, mul_one,
    Finset.filter_mem_eq_inter, inter_eq_right.2 hX] at h
  rw [← h]
  refine pr_congr fun x => ⟨fun h => ⟨h.1.1, fun v hv' => ⟨h.1.2 v hv', fun hvX => h.2 v hvX⟩⟩,
    fun h => ⟨⟨h.1, fun v hv' => (h.2 v hv').1⟩, fun u hu => (h.2 u (hX hu)).2 hu⟩⟩

lemma w_nonneg (π : ι → Bool) : 0 ≤ w d π := shareP_nonneg _

/-- The mean of `|N_π|`. -/
noncomputable def muN (d : Dat ι) (n k : ℕ) (π : ι → Bool) : ℝ :=
  ((n - (k + Fintype.card ι) : ℕ) : ℝ) * ((1 / 2) ^ k * w d π / pok d k)

/-- **Chebyshev for `|N_π|`.** -/
theorem cheb_N (hv : Valid S ρ k) (hk : 1 ≤ k) (π : ι → Bool) {s : ℝ} (hs : 0 < s) :
    pr (1 / 2) (fun x => D d S ρ x ∧ s ≤ |((Nset S ρ π x).card : ℝ) - muN d n k π|) ≤
      PD d n k * (muN d n k π / s ^ 2) := by
  classical
  have ht0 : 0 ≤ (1 / 2 : ℝ) ^ k * w d π / pok d k := by
    have := w_nonneg (d := d) π; have := pok_pos (d := d) hk; positivity
  have h := Modal.S207.s207_cheb ((Zs S ρ)ᶜ) (D d S ρ) (fun u x => inN (S := S) (ρ := ρ) π u x) ht0
    (fun u hu => by
      have := pr_D_inN (d := d) hv hk π {u} (by simpa using hu)
      rw [pr_congr (B := fun x => D d S ρ x ∧ ∀ v ∈ ({u} : Finset _),
        inN (S := S) (ρ := ρ) π v x) (fun x => by simp), this, pr_D hv, card_singleton,
        pow_one]; ring)
    (fun u hu w hw huw => by
      have := pr_D_inN (d := d) hv hk π {u, w} (by
        intro v hv'; simp only [mem_insert, mem_singleton] at hv'
        rcases hv' with rfl | rfl <;> assumption)
      rw [pr_congr (B := fun x => D d S ρ x ∧ ∀ v ∈ ({u, w} : Finset _),
        inN (S := S) (ρ := ρ) π v x) (fun x => by simp), this, pr_D hv, card_pair huw]; ring)
    hs
  rw [card_O hv, pr_D hv] at h
  have e : ∀ x, (Nset S ρ π x).card = ((Zs S ρ)ᶜ.filter fun u => inN (S := S) (ρ := ρ) π u
      x).card := by
    intro x; unfold Nset inN; congr 1; ext; simp
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · refine pr_congr fun x => ?_
    rw [e x]; unfold muN; rfl
  · unfold muN; ring

end Modal.S224
