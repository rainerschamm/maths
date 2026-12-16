import Maths.Random.S227Type

/-!
# S227: failure bounds for the good events that do not need `W` as a set

All bounds are of the form `P(D_Z ∧ failure) ≤ P(D_Z) · ε`, uniform in the configuration, from
Theorem 223's product formula (`pr_prod_le`, `pr_prod_ratio`), now also with the *column* arrows
`S → v` and `w → v` (`w` not a role), which are fair coins given `D_Z`:

* `pr_no_exists_col`: no outside point has a property `Q` of its pattern and of some column
  arrows: `≤ (1 - q)^N`;
* `pr_pat_coins`: `P(bulk ∧ F(ob, ib) ∧ prescribed column arrows) = (1 - 2^{-k}) #F/4^s 2^{-|C|}`;
* `pr_w0`: some point of `W` is small (`≤ N · 2 · 4^{-k}`);
* `pr_h6S`: for a set `B` of roles, no point of `S` that receives an arrow from `r` has arrows to
  exactly the roles in `B` (among those without a prescribed block): `≤ (1 - 2^{-1-s})^k`.
-/

set_option linter.unusedSectionVars false

namespace Modal.S227

open Modal.Random Modal.S236 Modal.S209 Modal.S223 Finset
open Modal.S207 hiding St

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : Dat7 ι} {n : ℕ}
variable {S : Finset (Fin n)} {ρ : ι → Fin n} {k : ℕ}

lemma S_notRole (hv : Valid S ρ k) {a : Fin n} (ha : a ∈ S) : a ∉ univ.image ρ := by
  intro h; obtain ⟨j, -, rfl⟩ := mem_image.1 h; exact hv.2.2 j ha

/-- **No outside point has the property `Q`** (with column arrows). -/
lemma pr_no_exists_col (hv : Valid S ρ k) (Q : Fin n → St n → Prop)
    (K : Fin n → Finset (Fin n × Fin n)) (hK : RegOK S ρ K)
    (hQ : ∀ v ∉ Zs S ρ, ∀ x, Q v x → ok e.d S ρ v x)
    (hdep : ∀ v ∉ Zs S ρ, Modal.Random.DependsOn (Q v) ↑(Kp S ρ v ∪ K v)) {q : ℝ}
    (hq : ∀ v ∉ Zs S ρ, q ≤ pr (1 / 2) (Q v)) :
    pr (1 / 2) (fun x => D e.d S ρ x ∧ ¬ ∃ v ∉ Zs S ρ, Q v x) ≤
      PD e.d n k * (1 - q) ^ (n - (k + Fintype.card ι)) := by
  have hsub := pr_mono (p := (1 / 2 : ℝ)) half_pos' half_le_one'
    (A := fun x => D e.d S ρ x ∧ ¬ ∃ v ∉ Zs S ρ, Q v x)
    (B := fun x => Pre e.d S ρ x ∧ ∀ v ∈ (Zs S ρ)ᶜ, ok e.d S ρ v x ∧ ¬ Q v x) (fun x h =>
      ⟨h.1.1, fun v hv => ⟨h.1.2 v hv, fun hQ' => h.2 ⟨v, mem_compl.1 hv, hQ'⟩⟩⟩)
  refine hsub.trans ?_
  have h := pr_prod_le (d := e.d) (fun v x => ok e.d S ρ v x ∧ ¬ Q v x) (fun v => ok e.d S ρ v)
    K (fun _ => (∅ : Finset (Fin n × Fin n))) hK regOK_empty
    (fun v hvZ => ((dep_ok' (d := e.d) (S := S) (ρ := ρ) v (K v)).and
      (hdep v hvZ).not).mono (by simp))
    (fun v _ => dep_ok' (d := e.d) v _) (fun _ => 1 - q) (fun v hvZ => by
      rw [pr_ok_and hv hvZ (Q v) (hQ v hvZ), pr_ok hv hvZ]
      have := le_mul_pok (d := e.d) (k := k) (pr_nonneg' (Q v)) (hq v hvZ)
      linarith)
  rwa [PD_eq hv, prod_const_O hv] at h

/-- **A pattern and prescribed arrows outside the pattern.** -/
lemma pr_pat_coins (hv : Valid S ρ k) {v : Fin n} (hvZ : v ∉ Zs S ρ)
    (F : (ι → Bool) → (ι → Bool) → Prop) [∀ a b, Decidable (F a b)]
    (C : Finset (Fin n × Fin n)) (hC : ∀ c ∈ C, c ∉ Kp S ρ v) (y : Fin n × Fin n → Bool) :
    pr (1 / 2) (fun x => (bulk S v x ∧ F (ob ρ v x) (ib ρ v x)) ∧ ∀ c ∈ C, x c = y c) =
      (1 - (1 / 2) ^ k) * shareP F * (1 / 2) ^ C.card := by
  rw [pr_and (dep_pat v (fun b o i => b ∧ F o i)) (K' := ↑C)
    (fun x z h => forall₂_congr fun c hc => by rw [h c (mem_coe.2 hc)])
    (by rw [Finset.disjoint_coe, disjoint_right]; exact hC),
    pr_pat_b hv hvZ, pr_allEq, Finset.prod_congr rfl fun c _ => af_half _, prod_const]

lemma notMem_Kp_col' {w v : Fin n} (hw : w ∉ univ.image ρ) (hvZ : v ∉ Zs S ρ) :
    (w, v) ∉ Kp S ρ v := fun h => notMem_Kp_col hw hvZ (mem_coe.2 h)

/-! ## Some point of `W` is small -/

lemma regOK_KS (hv : Valid S ρ k) : RegOK S ρ (fun v => S ×ˢ {v}) :=
  Or.inl fun v _ a ha => by
    obtain ⟨h1, h2⟩ := mem_product.1 ha
    exact ⟨mem_singleton.1 h2, S_notRole hv h1⟩

lemma dep_inW (v : Fin n) : Modal.Random.DependsOn (inW e S ρ v) ↑(Kp S ρ v ∪ S ×ˢ {v}) := by
  intro x y h
  unfold inW
  refine and_congr (forall₂_congr fun a ha => ?_) (forall_congr' fun j => imp_congr_right
    fun _ => ?_)
  · rw [h (a, v) (by simp [ha])]
  · rw [h (ρ j, v) (by simp only [coe_union, Set.mem_union, mem_coe]
                       exact Or.inl (mem_Kp.2 (Or.inr (Or.inr ⟨j, rfl⟩))))]

lemma disj_Kp_KS {v : Fin n} (hvZ : v ∉ Zs S ρ) (hv : Valid S ρ k) :
    Disjoint (↑(Kp S ρ v) : Set (Fin n × Fin n)) ↑(S ×ˢ {v}) := by
  rw [Finset.disjoint_coe, disjoint_right]
  intro a ha h
  obtain ⟨h1, h2⟩ := mem_product.1 ha
  rw [mem_singleton] at h2
  rcases Kp_cases h with ⟨e1, -⟩ | ⟨-, e2⟩
  · exact hvZ (e1 ▸ S_sub_Zs h1)
  · exact S_notRole hv h1 e2

lemma pr_nbulk_noS (hv : Valid S ρ k) {v : Fin n} (hvZ : v ∉ Zs S ρ) :
    pr (1 / 2) (fun x => ¬ bulk S v x ∧ ∀ a ∈ S, x (a, v) = false) = (1 / 2) ^ k * (1 / 2) ^ k := by
  rw [pr_and ((dep_bulk v).not) (K' := ↑(S ×ˢ {v})) (fun x z h => forall₂_congr fun a ha => by
    rw [h (a, v) (by simp [ha])]) (disj_Kp_KS hvZ hv), pr_nbulk hv hvZ]
  congr 1
  rw [pr_congr (B := fun x : St n => ∀ c ∈ S ×ˢ {v}, x c = false) (fun x => by simp),
    pr_allFalse, card_product, card_singleton, mul_one, hv.1]
  norm_num

/-- **Some point of `W` is small**: `≤ N · 2 · 4^{-k}`. -/
lemma pr_w0 (hv : Valid S ρ k) (hk : 1 ≤ k) :
    pr (1 / 2) (fun x => D e.d S ρ x ∧ ∃ v ∉ Zs S ρ, inW e S ρ v x ∧ ¬ bulk S v x) ≤
      PD e.d n k * (((n - (k + Fintype.card ι) : ℕ) : ℝ) * (2 * ((1 / 2) ^ k * (1 / 2) ^ k))) := by
  have hsub := pr_mono (p := (1 / 2 : ℝ)) half_pos' half_le_one'
    (A := fun x => D e.d S ρ x ∧ ∃ v ∉ Zs S ρ, inW e S ρ v x ∧ ¬ bulk S v x)
    (B := fun x => ∃ v ∈ (Zs S ρ)ᶜ, D e.d S ρ x ∧ inW e S ρ v x ∧ ¬ bulk S v x)
    (fun x ⟨hD, v, hv', h⟩ => ⟨v, mem_compl.2 hv', hD, h⟩)
  refine hsub.trans ((pr_exists_le half_pos' half_le_one' _ _).trans ?_)
  refine (sum_le_card _ _ (PD e.d n k * (2 * ((1 / 2) ^ k * (1 / 2) ^ k))) fun v hv' => ?_).trans
    (le_of_eq (by rw [card_O hv]; ring))
  have hvZ := mem_compl.1 hv'
  have hpok := pok_pos (d := e.d) hk
  have h := pr_prod_ratio (d := e.d) hv hk
    (fun u x => ok e.d S ρ u x ∧ (u = v → inW e S ρ u x ∧ ¬ bulk S u x))
    (fun u => S ×ˢ {u}) (regOK_KS hv) (fun u huZ => by
      intro x y h
      have h1 : ∀ a ∈ (↑(Kp S ρ u) : Set _), x a = y a := fun a ha =>
        h a (by simp only [coe_union]; exact Or.inl ha)
      simp only
      rw [dep_ok u x y h1, dep_inW u x y h, dep_bulk u x y h1])
  have e1 : ∀ u ∈ (Zs S ρ)ᶜ, pr (1 / 2) (fun x => ok e.d S ρ u x ∧
      (u = v → inW e S ρ u x ∧ ¬ bulk S u x)) / pok e.d k ≤ if u = v then
        2 * ((1 / 2) ^ k * (1 / 2) ^ k) else 1 := by
    intro u hu
    by_cases huv : u = v
    · subst huv
      rw [if_pos rfl, div_le_iff₀ hpok]
      have h1 := pr_mono (p := (1 / 2 : ℝ)) half_pos' half_le_one'
        (A := fun x => ok e.d S ρ u x ∧ (u = u → inW e S ρ u x ∧ ¬ bulk S u x))
        (B := fun x => ¬ bulk S u x ∧ ∀ a ∈ S, x (a, u) = false)
        (fun x h => ⟨(h.2 rfl).2, (h.2 rfl).1.1⟩)
      rw [pr_nbulk_noS hv hvZ] at h1
      have h2 := pok_ge (d := e.d) hk
      have : (0 : ℝ) ≤ (1 / 2) ^ k * (1 / 2) ^ k := by positivity
      nlinarith
    · rw [if_neg huv, div_le_one hpok,
        pr_congr (B := ok e.d S ρ u) (fun x => by simp [huv]), pr_ok hv (mem_compl.1 hu)]
  have hprod : ∏ u ∈ (Zs S ρ)ᶜ, pr (1 / 2) (fun x => ok e.d S ρ u x ∧
      (u = v → inW e S ρ u x ∧ ¬ bulk S u x)) / pok e.d k ≤
      ∏ u ∈ (Zs S ρ)ᶜ, (if u = v then 2 * ((1 / 2 : ℝ) ^ k * (1 / 2) ^ k) else 1) :=
    Finset.prod_le_prod₀ (fun u _ => div_nonneg (pr_nonneg' _) hpok.le) e1
  rw [Finset.prod_ite_eq' (Zs S ρ)ᶜ v, if_pos hv'] at hprod
  have eq : pr (1 / 2) (fun x => D e.d S ρ x ∧ inW e S ρ v x ∧ ¬ bulk S v x) =
      pr (1 / 2) (fun x => Pre e.d S ρ x ∧ ∀ u ∈ (Zs S ρ)ᶜ,
        ok e.d S ρ u x ∧ (u = v → inW e S ρ u x ∧ ¬ bulk S u x)) :=
    pr_congr fun x => ⟨fun h => ⟨h.1.1, fun u hu => ⟨h.1.2 u hu, fun e' => e' ▸ h.2⟩⟩,
      fun h => ⟨⟨h.1, fun u hu => (h.2 u hu).1⟩, (h.2 v hv').2 rfl⟩⟩
  rw [eq, h, mul_comm _ (2 * _)]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hprod (PD_nonneg (d := e.d) (n := n) (k := k))

/-! ## The points of `S` seen by `r` -/

/-- The roles without a prescribed block `S → j`. -/
abbrev Free (e : Dat7 ι) := {j : ι // e.d.cin j = false}

/-- The arrows `r → a` and `a → j` (`j` free) for a point `a` of `S`. -/
def arrS (e : Dat7 ι) (ρ : ι → Fin n) (a : Fin n) : Option (Free e) → Fin n × Fin n
  | none => (ρ e.d.r, a)
  | some j => (a, ρ j.1)

lemma arrS_inj (hv : Valid S ρ k) {a : Fin n} (ha : a ∈ S) :
    Function.Injective (arrS e ρ a) := by
  rintro (_ | ⟨j, hj⟩) (_ | ⟨j', hj'⟩) h <;> simp only [arrS, Prod.mk.injEq] at h
  · rfl
  · exact absurd (h.1 ▸ ha) (hv.2.2 _)
  · exact absurd (h.1 ▸ ha) (hv.2.2 _)
  · have := hv.2.1 h.2; subst this; rfl

lemma arrS_notMem (hv : Valid S ρ k) (hc : e.d.cout e.d.r = false) {a : Fin n} (ha : a ∈ S)
    (c : Option (Free e)) :
    arrS e ρ a c ∉ (↑(PreSet e.d S ρ) ∪ ⋃ v ∈ (Zs S ρ)ᶜ, (↑(Kp S ρ v) : Set _)) := by
  simp only [Set.mem_union, mem_coe, Set.mem_iUnion, not_or, not_exists]
  have hZ : a ∈ Zs S ρ := S_sub_Zs ha
  rcases c with _ | ⟨j, hj⟩
  · refine ⟨notMem_PreSet_noS hv hc ha, fun v hv' h => ?_⟩
    rcases Kp_cases h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact (mem_compl.1 hv') (h1 ▸ rho_mem_Zs _)
    · exact (mem_compl.1 hv') (h1 ▸ hZ)
  · refine ⟨fun h => ?_, fun v hv' h => ?_⟩
    · unfold PreSet at h
      simp only [arrS, mem_union, mem_product, mem_biUnion, mem_filter, mem_univ, true_and,
        mem_singleton, mem_image, Prod.mk.injEq] at h
      rcases h with ((⟨-, h⟩ | ⟨j', hj', -, h⟩) | ⟨j', -, h, -⟩) | ⟨p, h, -⟩
      · exact hv.2.2 j h
      · rw [← hv.2.1 h, hj] at hj'; exact Bool.false_ne_true hj'
      · exact hv.2.2 j' (h ▸ ha)
      · exact hv.2.2 p.1 (h ▸ ha)
    · rcases Kp_cases h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact (mem_compl.1 hv') (h1 ▸ hZ)
      · exact (mem_compl.1 hv') (h1 ▸ rho_mem_Zs _)

/-- The pattern of `a ∈ S` matches `B`: an arrow from `r`, and arrows to exactly the free roles
in `B`. -/
def matchS (e : Dat7 ι) (ρ : ι → Fin n) (B : ι → Bool) (a : Fin n) (x : St n) : Prop :=
  ∀ c : Option (Free e), x (arrS e ρ a c) = (match c with | none => true | some j => B j.1)

lemma dep_matchS (B : ι → Bool) (a : Fin n) :
    Modal.Random.DependsOn (fun x => ¬ matchS e ρ B a x) (Set.range (arrS e ρ a)) :=
  fun x y h => not_congr (forall_congr' fun c => by rw [h _ ⟨c, rfl⟩])

lemma pr_matchS (hv : Valid S ρ k) {a : Fin n} (ha : a ∈ S) (B : ι → Bool) :
    pr (1 / 2) (fun x => ¬ matchS e ρ B a x) ≤ 1 - (1 / 2) ^ (1 + Fintype.card ι) := by
  have h := pr_coords (arrS e ρ a) (arrS_inj hv ha)
    (fun c => match c with | none => true | some j => B j.1)
  have h2 := pr_add_not (p := (1 / 2 : ℝ)) (matchS e ρ B a)
  have hc : Fintype.card (Option (Free e)) ≤ 1 + Fintype.card ι := by
    have : Fintype.card (Free e) ≤ Fintype.card ι :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    rw [Fintype.card_option]; omega
  have h3 : (1 / 2 : ℝ) ^ (1 + Fintype.card ι) ≤ (1 / 2) ^ Fintype.card (Option (Free e)) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hc
  unfold matchS at h2 ⊢
  rw [h] at h2
  linarith

lemma arrS_ne (hv : Valid S ρ k) {a a' : Fin n} (ha : a ∈ S) (ha' : a' ∈ S) (haa : a ≠ a')
    (c1 c2 : Option (Free e)) : arrS e ρ a c1 ≠ arrS e ρ a' c2 := by
  rcases c1 with _ | ⟨j, -⟩ <;> rcases c2 with _ | ⟨j', -⟩ <;> intro h <;>
    simp only [arrS, Prod.mk.injEq] at h
  · exact haa h.2
  · exact hv.2.2 _ (h.1.symm ▸ ha')
  · exact hv.2.2 _ (h.1 ▸ ha)
  · exact haa h.1

/-- **No point of `S` seen by `r` matches `B`**: `≤ (1 - 2^{-1-s})^k`. -/
lemma pr_h6S (hv : Valid S ρ k) (hc : e.d.cout e.d.r = false) (B : ι → Bool) :
    pr (1 / 2) (fun x => D e.d S ρ x ∧ ∀ a ∈ S, ¬ matchS e ρ B a x) ≤
      PD e.d n k * (1 - (1 / 2) ^ (1 + Fintype.card ι)) ^ k := by
  have hdisj : Disjoint (↑(PreSet e.d S ρ) ∪ ⋃ v ∈ (Zs S ρ)ᶜ, (↑(Kp S ρ v) : Set _))
      (⋃ a ∈ S, Set.range (arrS e ρ a)) := by
    rw [Set.disjoint_right]
    intro c hc'
    simp only [Set.mem_iUnion, Set.mem_range] at hc'
    obtain ⟨a, ha, c', rfl⟩ := hc'
    exact arrS_notMem hv hc ha c'
  rw [pr_and dep_D (Modal.Random.DependsOn.forall_finset S _ _ fun a _ => dep_matchS B a) hdisj,
    pr_D hv, pr_forall_finset S _ _ (fun a _ => dep_matchS B a) (fun a ha a' ha' haa => by
      rw [Set.disjoint_left]
      rintro c ⟨c1, rfl⟩ ⟨c2, hc2⟩
      exact arrS_ne hv ha ha' haa c1 c2 hc2.symm)]
  refine mul_le_mul_of_nonneg_left ?_ PD_nonneg
  rw [← hv.1, ← prod_const]
  exact Finset.prod_le_prod₀ (fun a _ => pr_nonneg' _) fun a ha => pr_matchS hv ha B

end Modal.S227
