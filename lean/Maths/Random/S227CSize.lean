import Maths.Random.S227CFail2

/-!
# S227C: the sizes of the classes `W_o`, and the bound at one size

* `pr_D_inWo`, `cheb_Wo`: given `D_Z` the outside points are in `W_o` independently with the
  same probability `qWo/pok`, `qWo = (1 - 2^{-k}) ω_W(o) 2^{-k}`, so `|W_o|` is concentrated
  around `μ = N qWo/pok ≈ θ ω_W(o) k`;
* `ParC`: the constants (`η` the genericity margin of `δ(K, M, N)`);
* `lemmaBC`: `P(D_Z ∧ ¬ HevC) ≤ P(D_Z) · BoundBC`.
-/

set_option linter.unusedSectionVars false

namespace Modal.S227C

open Modal.S223 Modal.S224 Modal.S227 Modal.Random Modal.S236 Finset
open Modal.S207 (Rx)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : Dat7 ι} {n : ℕ}
variable {S : Finset (Fin n)} {ρ : ι → Fin n} {k : ℕ}

/-! ## The probability of a class `W_o` -/

/-- In the class `W_o`. -/
def inWo (e : Dat7 ι) (S : Finset (Fin n)) (ρ : ι → Fin n) (o : ι → Bool) (v : Fin n)
    (x : St n) : Prop := bulk S v x ∧ inW e S ρ v x ∧ ob ρ v x = o

/-- `P(v ∈ W_o)`. -/
noncomputable def qWo (e : Dat7 ι) (k : ℕ) (o : ι → Bool) : ℝ :=
  (1 - (1 / 2) ^ k) * ww e o * (1 / 2) ^ k

lemma ww_nonneg (o : ι → Bool) : 0 ≤ ww e o := shareP_nonneg _

lemma ww_le (o : ι → Bool) : ww e o ≤ 1 := shareP_le_one _

lemma ww_ge (o : ι → Bool) : (1 / 4 : ℝ) ^ Fintype.card ι ≤ ww e o :=
  shareP_ge _ ⟨o, fun _ => false, rfl, fun _ _ => rfl⟩

lemma qWo_nonneg (o : ι → Bool) : 0 ≤ qWo e k o := by
  unfold qWo
  have := ww_nonneg (e := e) o
  have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
  have : 0 ≤ 1 - (1 / 2 : ℝ) ^ k := by linarith
  positivity

lemma pr_inWo (hv : Valid S ρ k) {v : Fin n} (hvZ : v ∉ Zs S ρ) (o : ι → Bool) :
    pr (1 / 2) (inWo e S ρ o v) = qWo e k o := by
  classical
  have hiff : ∀ x, inWo e S ρ o v x ↔
      (bulk S v x ∧ (ob ρ v x = o ∧ ∀ j, e.exc j = true → ib ρ v x j = false)) ∧
        ∀ c ∈ S ×ˢ ({v} : Finset (Fin n)), x c = false := by
    intro x
    unfold inWo inW
    constructor
    · rintro ⟨hb, ⟨h1, h2⟩, ho⟩
      refine ⟨⟨hb, ho, fun j hj => h2 j hj⟩, fun c hc => ?_⟩
      obtain ⟨c1, c2⟩ := c
      obtain ⟨ha, hb'⟩ := mem_product.1 hc
      rw [mem_singleton] at hb'
      simp only at hb' ha
      subst hb'
      exact h1 c1 ha
    · rintro ⟨⟨hb, ho, h2⟩, h3⟩
      exact ⟨hb, ⟨fun a ha => h3 (a, v) (mem_product.2 ⟨ha, mem_singleton_self v⟩),
        fun j hj => h2 j hj⟩, ho⟩
  have h2 := pr_pat_coins hv hvZ
    (fun o' i => o' = o ∧ ∀ j, e.exc j = true → i j = false) (S ×ˢ {v})
    (fun c hc h => Set.disjoint_left.1 (disj_Kp_KS hvZ hv) (mem_coe.2 h) (mem_coe.2 hc))
    (fun _ => false)
  rw [card_product, card_singleton, mul_one, hv.1] at h2
  rw [pr_congr hiff]
  unfold qWo ww
  exact h2

lemma pr_ok_inWo (hv : Valid S ρ k) {v : Fin n} (hvZ : v ∉ Zs S ρ) (o : ι → Bool) :
    pr (1 / 2) (fun x => ok e.d S ρ v x ∧ inWo e S ρ o v x) = qWo e k o := by
  rw [← pr_inWo hv hvZ o]
  exact pr_congr fun x => ⟨fun h => h.2, fun h => ⟨Or.inl h.1, h⟩⟩

lemma dep_inWo (o : ι → Bool) (v : Fin n) :
    Modal.Random.DependsOn (inWo e S ρ o v) ↑(Kp S ρ v ∪ S ×ˢ {v}) := by
  intro x y h
  have h1 : ∀ a ∈ (↑(Kp S ρ v) : Set _), x a = y a := fun a ha =>
    h a (by simp only [coe_union]; exact Or.inl ha)
  unfold inWo
  rw [dep_bulk v x y h1, dep_inW v x y h, ob_eq h1]

/-- **The factorial moments of `|W_o|`.** -/
lemma pr_D_inWo (hv : Valid S ρ k) (hk : 1 ≤ k) (o : ι → Bool) (X : Finset (Fin n))
    (hX : X ⊆ (Zs S ρ)ᶜ) :
    pr (1 / 2) (fun x => D e.d S ρ x ∧ ∀ u ∈ X, inWo e S ρ o u x) =
      PD e.d n k * (qWo e k o / pok e.d k) ^ X.card := by
  have h := pr_prod_ratio (d := e.d) hv hk
    (fun v x => ok e.d S ρ v x ∧ (v ∈ X → inWo e S ρ o v x))
    (fun v => S ×ˢ {v}) (regOK_KS hv) (fun v _ => by
      intro x y h
      have h1 : ∀ a ∈ (↑(Kp S ρ v) : Set _), x a = y a := fun a ha =>
        h a (by simp only [coe_union]; exact Or.inl ha)
      simp only
      rw [dep_ok v x y h1, dep_inWo o v x y h])
  have e' : ∀ v ∈ (Zs S ρ)ᶜ, pr (1 / 2) (fun x => ok e.d S ρ v x ∧
      (v ∈ X → inWo e S ρ o v x)) / pok e.d k =
      if v ∈ X then qWo e k o / pok e.d k else 1 := by
    intro v hv'
    have hpos := pok_pos (d := e.d) hk
    by_cases hvX : v ∈ X
    · rw [if_pos hvX, pr_congr (B := fun x => ok e.d S ρ v x ∧ inWo e S ρ o v x)
        (fun x => by simp [hvX]), pr_ok_inWo hv (mem_compl.1 hv')]
    · rw [if_neg hvX, pr_congr (B := ok e.d S ρ v) (fun x => by simp [hvX]),
        pr_ok hv (mem_compl.1 hv'), div_self hpos.ne']
  rw [Finset.prod_congr rfl e', Finset.prod_ite, prod_const, prod_const_one, mul_one,
    Finset.filter_mem_eq_inter, inter_eq_right.2 hX] at h
  rw [← h]
  refine pr_congr fun x => ⟨fun h => ⟨h.1.1, fun v hv' => ⟨h.1.2 v hv', fun hvX => h.2 v hvX⟩⟩,
    fun h => ⟨⟨h.1, fun v hv' => (h.2 v hv').1⟩, fun u hu => (h.2 u (hX hu)).2 hu⟩⟩

/-- The mean of `|W_o|`. -/
noncomputable def muWo (e : Dat7 ι) (n k : ℕ) (o : ι → Bool) : ℝ :=
  ((n - (k + Fintype.card ι) : ℕ) : ℝ) * (qWo e k o / pok e.d k)

/-- **Chebyshev for `|W_o|`.** -/
theorem cheb_Wo (hv : Valid S ρ k) (hk : 1 ≤ k) (o : ι → Bool) {s : ℝ} (hs : 0 < s) :
    pr (1 / 2) (fun x => D e.d S ρ x ∧ s ≤ |((Wcl e S ρ o x).card : ℝ) - muWo e n k o|) ≤
      PD e.d n k * (muWo e n k o / s ^ 2) := by
  classical
  have ht0 : 0 ≤ qWo e k o / pok e.d k := div_nonneg (qWo_nonneg o) (pok_pos hk).le
  have h := Modal.S207.s207_cheb ((Zs S ρ)ᶜ) (D e.d S ρ) (fun u x => inWo e S ρ o u x) ht0
    (fun u hu => by
      have := pr_D_inWo (e := e) hv hk o {u} (by simpa using hu)
      rw [pr_congr (B := fun x => D e.d S ρ x ∧ ∀ v ∈ ({u} : Finset _), inWo e S ρ o v x)
        (fun x => by simp), this, pr_D hv, card_singleton, pow_one]; ring)
    (fun u hu w hw huw => by
      have := pr_D_inWo (e := e) hv hk o {u, w} (by
        intro v hv'; simp only [mem_insert, mem_singleton] at hv'
        rcases hv' with rfl | rfl <;> assumption)
      rw [pr_congr (B := fun x => D e.d S ρ x ∧ ∀ v ∈ ({u, w} : Finset _), inWo e S ρ o v x)
        (fun x => by simp), this, pr_D hv, card_pair huw]; ring)
    hs
  rw [card_O hv, pr_D hv] at h
  have e' : ∀ x, (Wcl e S ρ o x).card =
      ((Zs S ρ)ᶜ.filter fun u => inWo e S ρ o u x).card := by
    intro x; congr 1; ext v; rw [mem_Wcl, mem_filter, mem_compl]; rfl
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · refine pr_congr fun x => ?_
    rw [e' x]; unfold muWo; rfl
  · unfold muWo; ring

/-! ## The constants and the sizes -/

/-- The constants. -/
structure ParC (e : Dat7 ι) (θ ε η : ℝ) : Prop where
  θpos : 0 < θ
  εpos : 0 < ε
  ε1 : ε ≤ 1
  εq : ε ≤ 1 / (2 * (parts e.d).card)
  εN : ε ≤ θ / (2 * 4 ^ Fintype.card ι)
  εη : ((parts e.d).card + (Pi e.d).card + (2 : ℝ) ^ Fintype.card ι) * ε ≤ η / 2
  gen : ∀ K M N, K.Nonempty → K ⊆ parts e.d → M ⊆ Pi e.d → η ≤ |delC e θ K M N - 1|

lemma ParC.par {θ ε η : ℝ} (hp : ParC e θ ε η) : Par e.d θ ε η := by
  refine ⟨hp.θpos, hp.εpos, hp.ε1, hp.εq, hp.εN, ?_, fun K M hK hKp hM => ?_⟩
  · have := hp.εη
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ Fintype.card ι * ε := by have := hp.εpos; positivity
    linarith
  · have := hp.gen K M ∅ hK hKp hM
    unfold delC at this
    rwa [wW_empty, mul_zero, add_zero] at this

variable (e S ρ) in
/-- The sizes of the parts and of the classes of a key are close to their means. -/
def SZC (θ ε : ℝ) (k : ℕ) (Y : KeyC ι n) : Prop :=
  SZ e.d S ρ θ ε k Y.1 ∧ ∀ o, |((Wc0 S ρ Y o).card : ℝ) - θ * ww e o * k| ≤ ε * k

lemma card_WB {Y : KeyC ι n} (N : Finset (ι → Bool)) :
    (WB S ρ Y N).card = ∑ o ∈ N, (Wc0 S ρ Y o).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun c => (Y.2 c).getD (fun _ => false)) (t := N)
    (fun c hc => by
      obtain ⟨-, o, ho, e'⟩ := mem_WB.1 hc; simp [e', ho])]
  refine Finset.sum_congr rfl fun o ho => congrArg card ?_
  ext c
  simp only [mem_filter, mem_WB, mem_Wc0]
  constructor
  · rintro ⟨⟨h1, o', -, h2⟩, h3⟩; rw [h2] at h3 ⊢; simp only [Option.getD_some] at h3
    exact ⟨h1, by rw [h3]⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, o, ho, h2⟩, by simp [h2]⟩

lemma card_ZZ {Y : KeyC ι n} (hc : ConsK S ρ Y) (K M N : Finset (ι → Bool)) :
    (ZZ S ρ Y K M N).card = (SA S Y.1 K).card + (NB S ρ Y.1 M).card + (WB S ρ Y N).card := by
  unfold ZZ
  have h1 : Disjoint (SA S Y.1 K) (NB S ρ Y.1 M) := by
    rw [disjoint_left]; intro a h1 h2
    exact (mem_NB.1 h2).1 (S_sub_Zs (mem_SA.1 h1).1)
  have h2 : Disjoint (SA S Y.1 K ∪ NB S ρ Y.1 M) (WB S ρ Y N) := by
    rw [disjoint_left]; intro a h1 h2
    obtain ⟨haZ, o, -, ho⟩ := mem_WB.1 h2
    rcases mem_union.1 h1 with h1 | h1
    · exact haZ (S_sub_Zs (mem_SA.1 h1).1)
    · obtain ⟨-, π, -, hπ⟩ := mem_NB.1 h1
      have := hc a haZ (by rw [hπ]; simp)
      rw [this] at ho; exact absurd ho (by simp)
  rw [card_union_of_disjoint h2, card_union_of_disjoint h1]

section sizes

variable {θ ε η : ℝ} (hp : ParC e θ ε η) {Y : KeyC ι n} (hsz : SZC e S ρ θ ε k Y)
include hp hsz

lemma sz_W (o : ι → Bool) : c1 e.d θ * k ≤ (Wc0 S ρ Y o).card := by
  have h := hsz.2 o
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hw := ww_ge (e := e) o
  have h1 : c1 e.d θ ≤ θ / (2 * 4 ^ Fintype.card ι) := min_le_right _ _
  have h2 : θ * ww e o * k - ε * k ≤ (Wc0 S ρ Y o).card := by
    have := neg_abs_le (((Wc0 S ρ Y o).card : ℝ) - θ * ww e o * k); linarith
  have h3 : ε * k ≤ θ / (2 * 4 ^ Fintype.card ι) * k := mul_le_mul_of_nonneg_right hp.εN hk
  have h4 : c1 e.d θ * k ≤ θ / (2 * 4 ^ Fintype.card ι) * k :=
    mul_le_mul_of_nonneg_right h1 hk
  have h5 : θ * (1 / 4) ^ Fintype.card ι * k ≤ θ * ww e o * k := by
    have := hp.θpos; gcongr
  have e' : θ * (1 / 4 : ℝ) ^ Fintype.card ι * k = 2 * (θ / (2 * 4 ^ Fintype.card ι) * k) := by
    rw [one_div_pow]; field_simp
  linarith

lemma sz_W_le (o : ι → Bool) : ((Wc0 S ρ Y o).card : ℝ) ≤ (θ + 1) * k := by
  have h := hsz.2 o
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have := le_abs_self (((Wc0 S ρ Y o).card : ℝ) - θ * ww e o * k)
  have h1 : θ * ww e o * k ≤ θ * k := by
    have := ww_le (e := e) o; have := hp.θpos
    calc θ * ww e o * k ≤ θ * 1 * k := by gcongr
      _ = θ * k := by ring
  have h2 : ε * k ≤ k := by have := hp.ε1; nlinarith
  linarith

lemma sum_W_bounds (N : Finset (ι → Bool)) :
    |(∑ o ∈ N, ((Wc0 S ρ Y o).card : ℝ)) - θ * wW e N * k| ≤
      (2 : ℝ) ^ Fintype.card ι * ε * k := by
  have e' : θ * wW e N * k = ∑ o ∈ N, θ * ww e o * k := by
    unfold wW; rw [Finset.mul_sum, Finset.sum_mul]
  rw [e', ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ o ∈ N, |((Wc0 S ρ Y o).card : ℝ) - θ * ww e o * k|
      ≤ ∑ _o ∈ N, ε * k := sum_le_sum fun o _ => hsz.2 o
    _ = N.card * (ε * k) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ Fintype.card ι * (ε * k) := by
        have : (0 : ℝ) ≤ ε * k := by have := hp.εpos; positivity
        have h5 : (N.card : ℝ) ≤ (2 : ℝ) ^ Fintype.card ι := by exact_mod_cast card_fs_le N
        gcongr
    _ = _ := by ring

lemma sum_ZZ_bounds (hc : ConsK S ρ Y) (hall : ∀ a ∈ S, Y.1.2 a ∈ parts e.d)
    {K M : Finset (ι → Bool)} (N : Finset (ι → Bool)) (hK : K ⊆ parts e.d) (hM : M ⊆ Pi e.d) :
    |((ZZ S ρ Y K M N).card : ℝ) - delC e θ K M N * k| ≤ η / 2 * k := by
  have h1 := sum_S_bounds hp.par hsz.1 hK
  have h2 := sum_N_bounds hp.par hsz.1 hM
  have h3 := sum_W_bounds hp hsz N
  have e' : ((ZZ S ρ Y K M N).card : ℝ) - delC e θ K M N * k =
      ((∑ I ∈ parts e.d \ K, ((S0 S Y.1 I).card : ℝ)) - (1 - K.card / (parts e.d).card) * k) +
      ((∑ π ∈ M, ((N0 S ρ Y.1 π).card : ℝ)) - θ * wM e.d M * k) +
      ((∑ o ∈ N, ((Wc0 S ρ Y o).card : ℝ)) - θ * wW e N * k) := by
    rw [card_ZZ hc, card_SA hall, card_NB, card_WB]; push_cast; unfold delC del; ring
  rw [e']
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h4 : ((parts e.d).card + (Pi e.d).card + (2 : ℝ) ^ Fintype.card ι) * ε * k ≤
      η / 2 * k := mul_le_mul_of_nonneg_right hp.εη hk
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  linarith

end sizes

/-! ## The bound at one size -/

variable (e) in
/-- The Chebyshev bound for the sizes. -/
noncomputable def ChebC (θ ε : ℝ) (k : ℕ) : ℝ :=
  ChebB e.d θ ε k + (2 : ℝ) ^ Fintype.card ι * ((θ + 1) * k / (ε * k / 2) ^ 2)

variable (e) in
/-- The number of points of the classes. -/
noncomputable def BC (θ : ℝ) (k : ℕ) : ℝ :=
  ((Pi e.d).card + (2 : ℝ) ^ Fintype.card ι) * ((θ + 1) * k)

variable (e) in
/-- The bound. -/
noncomputable def BoundBC (θ ε η : ℝ) (n k : ℕ) : ℝ :=
  ChebC e θ ε k + BexprC e θ n k (c1 e.d θ) (BC e θ k) ((1 - η / 2) * k) ((1 + η / 2) * k)

lemma BexprC_nonneg {θ c₁ B L₁ L₂ : ℝ} (hB : 0 ≤ B) : 0 ≤ BexprC e θ n k c₁ B L₁ L₂ := by
  unfold BexprC
  have := E2_pos (c₁ * k); have := E2_pos L₂
  have := Real.exp_pos (-(c0C ι * E2 L₁ / 2 * ((n - (k + Fintype.card ι) : ℕ) - B)))
  have := Real.exp_pos (-(c0C ι * E2 L₁ / 4 * ((n - (k + Fintype.card ι) : ℕ) - B - 1)))
  positivity

/-- The sizes fail. -/
lemma pr_not_SZC (hv : Valid S ρ k) (hk : 1 ≤ k) {θ ε η : ℝ} (hp : ParC e θ ε η)
    (hmu : ∀ π ∈ Pi e.d, |muN e.d n k π - θ * w e.d π * k| ≤ ε * k / 2)
    (hmu2 : ∀ π ∈ Pi e.d, muN e.d n k π ≤ (θ + 1) * k)
    (hmuW : ∀ o, |muWo e n k o - θ * ww e o * k| ≤ ε * k / 2)
    (hmuW2 : ∀ o, muWo e n k o ≤ (θ + 1) * k) :
    pr (1 / 2) (fun x => D e.d S ρ x ∧ ¬ SZC e S ρ θ ε k (keyC e S ρ x)) ≤
      PD e.d n k * ChebC e θ ε k := by
  classical
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hεk : 0 < ε * k := mul_pos hp.εpos hk0
  have hsub := pr_mono (p := (1 / 2 : ℝ)) half_pos' half_le_one'
    (A := fun x => D e.d S ρ x ∧ ¬ SZC e S ρ θ ε k (keyC e S ρ x))
    (B := fun x => (D e.d S ρ x ∧ ¬ SZ e.d S ρ θ ε k (key e.d S ρ x)) ∨
      (∃ o ∈ (univ : Finset (ι → Bool)), D e.d S ρ x ∧
        ε * k / 2 ≤ |((Wcl e S ρ o x).card : ℝ) - muWo e n k o|))
    (fun x ⟨hD, hn⟩ => by
      unfold SZC at hn
      rw [not_and_or] at hn
      rcases hn with hn | hn
      · exact Or.inl ⟨hD, hn⟩
      · push Not at hn
        obtain ⟨o, h⟩ := hn
        refine Or.inr ⟨o, mem_univ o, hD, ?_⟩
        rw [Wcl_eq (Y := keyC e S ρ x) rfl o]
        have h1 := hmuW o
        have h2 := abs_sub_abs_le_abs_sub
          (((Wc0 S ρ (keyC e S ρ x) o).card : ℝ) - θ * ww e o * k)
          (muWo e n k o - θ * ww e o * k)
        have e' : ((Wc0 S ρ (keyC e S ρ x) o).card : ℝ) - θ * ww e o * k -
            (muWo e n k o - θ * ww e o * k) =
            (Wc0 S ρ (keyC e S ρ x) o).card - muWo e n k o := by ring
        rw [e'] at h2
        linarith)
  refine hsub.trans ((pr_or_le half_pos' half_le_one' _ _).trans ?_)
  unfold ChebC
  rw [mul_add]
  refine add_le_add (pr_not_SZ hv hk hp.par hmu hmu2)
    ((pr_exists_le half_pos' half_le_one' _ _).trans ?_)
  calc _ ≤ ∑ _o ∈ (univ : Finset (ι → Bool)), PD e.d n k * ((θ + 1) * k / (ε * k / 2) ^ 2) :=
        sum_le_sum fun o _ => (cheb_Wo hv hk o (by positivity)).trans (by
          have := PD_nonneg (d := e.d) (n := n) (k := k)
          gcongr; exact hmuW2 o)
    _ = _ := by
        rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_bool]
        push_cast; ring

/-- **Summing over the keys.** -/
lemma pr_sum_keyC (hv : Valid S ρ k) (P : KeyC ι n → Prop) (Bad : KeyC ι n → St n → Prop)
    {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ x₀ : St n, P (keyC e S ρ x₀) →
      pr (1 / 2) (fun x => (D e.d S ρ x ∧ keyC e S ρ x = keyC e S ρ x₀) ∧
        Bad (keyC e S ρ x₀) x) ≤
        β * pr (1 / 2) (fun x => D e.d S ρ x ∧ keyC e S ρ x = keyC e S ρ x₀)) :
    pr (1 / 2) (fun x => D e.d S ρ x ∧ P (keyC e S ρ x) ∧ Bad (keyC e S ρ x) x) ≤
      β * PD e.d n k := by
  classical
  rw [← pr_D hv]
  rw [pr_eq_sum_value (keyC e S ρ) (fun y x => D e.d S ρ x ∧ P y ∧ Bad y x),
    pr_eq_sum_value (keyC e S ρ) (fun _ x => D e.d S ρ x), Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  obtain ⟨x₀, -, rfl⟩ := mem_image.1 hy
  by_cases hP : P (keyC e S ρ x₀)
  · have := h x₀ hP
    calc pr (1 / 2) (fun x => keyC e S ρ x = keyC e S ρ x₀ ∧ D e.d S ρ x ∧
          P (keyC e S ρ x₀) ∧ Bad (keyC e S ρ x₀) x)
        = pr (1 / 2) (fun x => (D e.d S ρ x ∧ keyC e S ρ x = keyC e S ρ x₀) ∧
          Bad (keyC e S ρ x₀) x) := pr_congr fun x => by tauto
      _ ≤ _ := this
      _ = _ := by congr 1; exact pr_congr fun x => by tauto
  · have h0 : pr (1 / 2) (fun x => keyC e S ρ x = keyC e S ρ x₀ ∧ D e.d S ρ x ∧
        P (keyC e S ρ x₀) ∧ Bad (keyC e S ρ x₀) x) = 0 := by
      rw [pr_congr (B := fun _ => False) (fun x => by tauto)]
      unfold pr; simp
    rw [h0]
    exact mul_nonneg hβ (pr_nonneg' _)

lemma BC_nonneg {θ : ℝ} (hθ : 0 < θ) : 0 ≤ BC e θ k := by unfold BC; positivity

/-- **The bound at one size.** -/
theorem lemmaBC (hv : Valid S ρ k) (hk : 1 ≤ k) {θ ε η : ℝ} (hp : ParC e θ ε η)
    (hmu : ∀ π ∈ Pi e.d, |muN e.d n k π - θ * w e.d π * k| ≤ ε * k / 2)
    (hmu2 : ∀ π ∈ Pi e.d, muN e.d n k π ≤ (θ + 1) * k)
    (hmuW : ∀ o, |muWo e n k o - θ * ww e o * k| ≤ ε * k / 2)
    (hmuW2 : ∀ o, muWo e n k o ≤ (θ + 1) * k) :
    pr (1 / 2) (fun x => D e.d S ρ x ∧ ¬ HevC e S ρ θ x) ≤
      PD e.d n k * BoundBC e θ ε η n k := by
  classical
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hB0 : (0 : ℝ) ≤ BC e θ k := BC_nonneg hp.θpos
  have hsplit := pr_mono (p := (1 / 2 : ℝ)) half_pos' half_le_one'
    (A := fun x => D e.d S ρ x ∧ ¬ HevC e S ρ θ x)
    (B := fun x => (D e.d S ρ x ∧ ¬ SZC e S ρ θ ε k (keyC e S ρ x)) ∨
      (D e.d S ρ x ∧ SZC e S ρ θ ε k (keyC e S ρ x) ∧ ¬ HevC e S ρ θ x))
    (fun x ⟨hD, hH⟩ => by
      by_cases h : SZC e S ρ θ ε k (keyC e S ρ x)
      · exact Or.inr ⟨hD, h, hH⟩
      · exact Or.inl ⟨hD, h⟩)
  refine hsplit.trans ((pr_or_le half_pos' half_le_one' _ _).trans ?_)
  unfold BoundBC
  rw [mul_add]
  refine add_le_add (pr_not_SZC hv hk hp hmu hmu2 hmuW hmuW2) ?_
  rw [mul_comm]
  refine pr_sum_keyC hv (SZC e S ρ θ ε k) (fun _ x => ¬ HevC e S ρ θ x) (BexprC_nonneg hB0)
    fun x₀ hsz => ?_
  set Y := keyC e S ρ x₀ with hy
  have hp' := hp.par
  by_cases hne : ∃ x₁, CndC e S ρ Y x₁
  · obtain ⟨x₁, hD₁, hk₁⟩ := hne
    have hk1' := key1 hk₁
    have hc1 := c1_pos (d := e.d) hp.θpos
    have hS0 : ∀ I ∈ parts e.d, (S0 S Y.1 I).Nonempty := fun I hI => by
      have := sz_S hp' hsz.1 hI
      have : (0 : ℝ) < (S0 S Y.1 I).card := lt_of_lt_of_le (mul_pos hc1 hk0) this
      exact Finset.card_pos.1 (by exact_mod_cast this)
    have hN0 : ∀ π ∈ Pi e.d, (N0 S ρ Y.1 π).Nonempty := fun π hπ => by
      have := sz_N hp' hsz.1 hπ
      have : (0 : ℝ) < (N0 S ρ Y.1 π).card := lt_of_lt_of_le (mul_pos hc1 hk0) this
      exact Finset.card_pos.1 (by exact_mod_cast this)
    have hW0 : ∀ o, (Wc0 S ρ Y o).Nonempty := fun o => by
      have := sz_W hp hsz o
      have : (0 : ℝ) < (Wc0 S ρ Y o).card := lt_of_lt_of_le (mul_pos hc1 hk0) this
      exact Finset.card_pos.1 (by exact_mod_cast this)
    have hall : ∀ a ∈ S, Y.1.2 a ∈ parts e.d := fun a ha => by
      rw [← Spart_eq hk1' ha]; exact mem_parts.2 (vPart_Spart a)
    have hc : ConsK S ρ Y := fun v hvZ h => key_cons hk₁ hvZ h
    have hNb : Nb S ρ Y.1 ⊆ (Pi e.d).biUnion (N0 S ρ Y.1) := by
      intro v hv'
      obtain ⟨hvZ, hn⟩ := mem_Nb.1 hv'
      have hcl : Y.1.1 v = cls S ρ v x₁ := Y1_eq hk₁ hvZ
      have hb : ¬ bulk S v x₁ := fun hb => hn (by rw [hcl]; exact cls_eq_none.2 hb)
      refine mem_biUnion.2 ⟨ob ρ v x₁, mem_Pi.2 ⟨_, forb_of_ok hD₁ hvZ hb⟩, mem_N0.2 ⟨hvZ, ?_⟩⟩
      rw [hcl]; exact cls_eq_some.2 ⟨hb, rfl⟩
    have hWb : Wb S ρ Y ⊆ (univ : Finset (ι → Bool)).biUnion (Wc0 S ρ Y) := by
      intro v hv'
      obtain ⟨hvZ, hn⟩ := mem_Wb.1 hv'
      obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 hn
      exact mem_biUnion.2 ⟨o, mem_univ o, mem_Wc0.2 ⟨hvZ, ho⟩⟩
    have h3 : ((Nb S ρ Y.1 ∪ Wb S ρ Y).card : ℝ) ≤ BC e θ k := by
      have h1 : (Nb S ρ Y.1).card ≤ ∑ π ∈ Pi e.d, (N0 S ρ Y.1 π).card :=
        (card_le_card hNb).trans card_biUnion_le
      have h2 : (Wb S ρ Y).card ≤ ∑ o ∈ (univ : Finset (ι → Bool)), (Wc0 S ρ Y o).card :=
        (card_le_card hWb).trans card_biUnion_le
      have h1' : ((Nb S ρ Y.1).card : ℝ) ≤ (Pi e.d).card * ((θ + 1) * k) := by
        calc ((Nb S ρ Y.1).card : ℝ) ≤ ∑ π ∈ Pi e.d, ((N0 S ρ Y.1 π).card : ℝ) := by
              exact_mod_cast h1
          _ ≤ ∑ _π ∈ Pi e.d, (θ + 1) * k := sum_le_sum fun π hπ => sz_N_le hp' hsz.1 hπ
          _ = _ := by rw [sum_const, nsmul_eq_mul]
      have h2' : ((Wb S ρ Y).card : ℝ) ≤ (2 : ℝ) ^ Fintype.card ι * ((θ + 1) * k) := by
        calc ((Wb S ρ Y).card : ℝ)
            ≤ ∑ o ∈ (univ : Finset (ι → Bool)), ((Wc0 S ρ Y o).card : ℝ) := by
              exact_mod_cast h2
          _ ≤ ∑ _o ∈ (univ : Finset (ι → Bool)), (θ + 1) * k :=
              sum_le_sum fun o _ => sz_W_le hp hsz o
          _ = _ := by
              rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_bool]
              push_cast; ring
      have h0 : ((Nb S ρ Y.1 ∪ Wb S ρ Y).card : ℝ) ≤
          (Nb S ρ Y.1).card + (Wb S ρ Y).card := by exact_mod_cast card_union_le _ _
      unfold BC
      linarith
    have h4 : ∀ t ∈ TriC e θ, ((ZZ S ρ Y t.1 t.2.2.1 t.2.2.2).card : ℝ) ≤
        (1 - η / 2) * k := fun t ht => by
      obtain ⟨hKne, hK, hM, hlt⟩ := mem_TriC.1 ht
      have h1 := sum_ZZ_bounds hp hsz hc hall t.2.2.2 hK hM
      have h2 := hp.gen t.1 t.2.2.1 t.2.2.2 hKne hK hM
      rw [abs_of_neg (by linarith)] at h2
      have h5 := le_abs_self (((ZZ S ρ Y t.1 t.2.2.1 t.2.2.2).card : ℝ) -
        delC e θ t.1 t.2.2.1 t.2.2.2 * k)
      have h6 : delC e θ t.1 t.2.2.1 t.2.2.2 * k ≤ (1 - η) * k :=
        mul_le_mul_of_nonneg_right (by linarith) hk0.le
      nlinarith
    have h5 : ∀ t ∈ BadC e θ, (1 + η / 2) * k ≤
        ((ZZ S ρ Y t.1 t.2.1 t.2.2).card : ℝ) := fun t ht => by
      obtain ⟨hKne, hK, hM, hge⟩ := mem_BadC.1 ht
      have h1 := sum_ZZ_bounds hp hsz hc hall t.2.2 hK hM
      have h2 := hp.gen t.1 t.2.1 t.2.2 hKne hK hM
      rw [abs_of_nonneg (by linarith)] at h2
      have h5 := neg_abs_le (((ZZ S ρ Y t.1 t.2.1 t.2.2).card : ℝ) -
        delC e θ t.1 t.2.1 t.2.2 * k)
      have h6 : (1 + η) * k ≤ delC e θ t.1 t.2.1 t.2.2 * k :=
        mul_le_mul_of_nonneg_right (by linarith) hk0.le
      nlinarith
    have hb := bnd_keyC hv hk hk₁ hS0 hN0 hW0 θ
    have hbe := betaC_le hv (fun I hI => sz_S hp' hsz.1 hI) (fun π hπ => sz_N hp' hsz.1 hπ)
      (fun o => sz_W hp hsz o) h3 h4 h5
    calc pr (1 / 2) (fun x => (D e.d S ρ x ∧ keyC e S ρ x = Y) ∧ ¬ HevC e S ρ θ x)
        = pr (1 / 2) (fun x => CndC e S ρ Y x ∧ ¬ HevC e S ρ θ x) := rfl
      _ ≤ pr (1 / 2) (CndC e S ρ Y) * betaC e S ρ θ Y := hb
      _ ≤ pr (1 / 2) (CndC e S ρ Y) * BexprC e θ n k (c1 e.d θ) (BC e θ k)
          ((1 - η / 2) * k) ((1 + η / 2) * k) :=
          mul_le_mul_of_nonneg_left hbe (pr_nonneg' _)
      _ = _ := by rw [mul_comm]; rfl
  · have h0 := CndC_empty (e := e) (S := S) (ρ := ρ) hne (fun x => ¬ HevC e S ρ θ x)
    calc pr (1 / 2) (fun x => (D e.d S ρ x ∧ keyC e S ρ x = Y) ∧ ¬ HevC e S ρ θ x) = 0 := h0
      _ ≤ _ := mul_nonneg (BexprC_nonneg hB0) (pr_nonneg' _)

end Modal.S227C
