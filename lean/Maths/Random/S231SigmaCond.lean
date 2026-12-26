import Maths.Random.S231SigmaGen
import Maths.Random.S238Cond

/-!
# S231σ, part 4: the core, the number of `K`-points, and the classes of the book's frames

Source: the monograph, chapter 14, proof of Theorem 14.40(b) (`\stno{231}`), conditions (S3),
(S4), (S5). The analogue of the first half of `Maths/Random/S238Cond.lean` and of
`Maths/Random/S238Key.lean` for the book's frames `𝓗^τ_σ`.

For a configuration with `Q = {o, d} ∪ D0 ∪ E0` (`s231sg_Q`; `o = o*`, `d = d*`, `D0 = D \ {d*}`,
`E0 = E⁻`), `T = V \ Q` (`s231sg_T`) and an event `A` on arrows inside `Q` (`s231sg_AOk`):

* `s231sg_Core A`: `A`, and every point of `T` is a `K`-point (`s238_Kp`: `v → d`, no arrow into
  `D0`) or has an arrow into `D0` and one into `E0` (`s238_Gb`); this is the book's "every point
  has an arrow into `D`" and (S3) for the bulk;
* `s231sg_pr_Core`: `P(Core) = P(A) ρ^{|T|}`; `s231sg_pr_notK`: Chebyshev for the number of
  `K`-points (`s231sg_KS`) given `Core`;
* the classes: `D0`, `E0` split by the arrow to `o` (`s231sg_cnt`), the `K`-points by
  `([rr → w], [w → o])` (`s231sg_cntK`); `s231sg_Bal`: every class within `t_b` of half
  (`D`, `E`), resp. a quarter (`K`) of its set; `s231sg_Gap`: no bulk triple has
  `s₀ < s(t) < s₁`; `s231sg_ConcF`: both, and `h₀ ≤ |K| ≤ h₁`;
* `s231sg_pr_notConcF`: for a fixed set of `K`-points, `P(¬ ConcF) ≤ (|D0| + |E0| + h₁)/t_b² +
  256 (s₁ - s₀) · 2/w` (Chebyshev, and anticoncentration: `s230_pr_cnt`, `s230_point`,
  `s230_ac`);
* `s231sg_pr_key`: the same given `Core` and the set `K`, by conditioning on all coins but the
  patterns (`cond_restrict`).
-/

namespace Modal.S231

open Finset Modal.Random Modal.S045 Modal.S230 Modal.S234 Modal.S238

local notation "Dep" => Modal.Random.DependsOn

variable {n : ℕ} (D0 E0 : Finset (Fin n)) (o d rr : Fin n)

/-- `T`: the points outside `Q`. -/
def s231sg_T : Finset (Fin n) := (s231sg_Q D0 E0 o d)ᶜ

/-- `A` and the rows of the points of `T`. -/
def s231sg_Core (A : s234_St n → Prop) (x : s234_St n) : Prop :=
  A x ∧ ∀ v ∈ s231sg_T D0 E0 o d, s238_RowOK D0 E0 d v x

/-- The set `K` of the `K`-points of `T`. -/
def s231sg_KS (x : s234_St n) : Finset (Fin n) :=
  (s231sg_T D0 E0 o d).filter fun v => s238_Kp D0 d v x

/-- The bulk for a set `Ks` of `K`-points. -/
def s231sg_Bk (Ks : Finset (Fin n)) : Finset (Fin n) := s231sg_T D0 E0 o d \ Ks

/-- The classes of the frame `x` for the set `Ks`. -/
def s231sg_Fxx (Ks : Finset (Fin n)) (x : s234_St n) : s231sg_Fx n :=
  ⟨D0, E0, Ks, o, d, rr, fun u => x (u, o), fun w => (x (rr, w), x (w, o))⟩

/-- The pattern coins: the arrows to `o` from `D0 ∪ E0 ∪ T`, and from `rr` into `T`. -/
def s231sg_Coins : Set (Fin n × Fin n) :=
  {c | (c.1 ∈ D0 ∪ E0 ∪ s231sg_T D0 E0 o d ∧ c.2 = o) ∨
    (c.1 = rr ∧ c.2 ∈ s231sg_T D0 E0 o d)}

/-- The size of the class `i` of `P` (the arrow to `o`). -/
def s231sg_cnt (P : Finset (Fin n)) (x : s234_St n) (i : Bool) : ℕ :=
  (P.filter fun u => x (u, o) = i).card

/-- The size of the `K`-class `p`. -/
def s231sg_cntK (Ks : Finset (Fin n)) (x : s234_St n) (p : Bool × Bool) : ℕ :=
  (Ks.filter fun w => (x (rr, w), x (w, o)) = p).card

/-- (Bal): every class within `t_b` of half (`D`, `E`) or a quarter (`K`) of its set. -/
def s231sg_Bal (tb : ℝ) (Ks : Finset (Fin n)) (x : s234_St n) : Prop :=
  (∀ i, |(s231sg_cnt o D0 x i : ℝ) - D0.card / 2| < tb) ∧
  (∀ i, |(s231sg_cnt o E0 x i : ℝ) - E0.card / 2| < tb) ∧
  ∀ p, |(s231sg_cntK o rr Ks x p : ℝ) - Ks.card / 4| < tb

/-- The gap: no bulk triple has `s₀ < s(t) < s₁`. -/
def s231sg_Gap (s0 s1 : ℕ) (Ks : Finset (Fin n)) (x : s234_St n) : Prop :=
  ∀ t, s231sg_admB t → s231sg_sF (s231sg_Fxx D0 E0 o d rr Ks x) t ≤ s0 ∨
    s1 ≤ s231sg_sF (s231sg_Fxx D0 E0 o d rr Ks x) t

/-- The sizes of the classes are good. -/
def s231sg_ConcF (tb : ℝ) (h0 h1 s0 s1 : ℕ) (Ks : Finset (Fin n)) (x : s234_St n) : Prop :=
  s231sg_Bal D0 E0 o rr tb Ks x ∧ s231sg_Gap D0 E0 o d rr s0 s1 Ks x ∧ h0 ≤ Ks.card ∧
    Ks.card ≤ h1

/-- The coordinates of `A` are inside `Q` and are not used elsewhere. -/
structure s231sg_AOk (SA : Set (Fin n × Fin n)) : Prop where
  sub : SA ⊆ ↑(s231sg_Q D0 E0 o d ×ˢ s231sg_Q D0 E0 o d)
  coin : ∀ c ∈ SA, ¬ (c.1 ∈ D0 ∪ E0 ∧ c.2 = o)
  xe : ∀ c ∈ SA, ¬ (c.1 ∈ D0 ∪ E0 ∧ c.2 ∈ E0)

variable {D0 E0 o d rr}

lemma s231sg_mem_T {u : Fin n} : u ∈ s231sg_T D0 E0 o d ↔ u ∉ s231sg_Q D0 E0 o d := by
  simp [s231sg_T]

lemma s231sg_mem_T' {u : Fin n} :
    u ∈ s231sg_T D0 E0 o d ↔ u ≠ o ∧ u ≠ d ∧ u ∉ D0 ∧ u ∉ E0 := by
  rw [s231sg_mem_T, s231sg_mem_Q]; tauto

lemma s231sg_KS_sub {x : s234_St n} : s231sg_KS D0 E0 o d x ⊆ s231sg_T D0 E0 o d :=
  filter_subset _ _

lemma s231sg_mem_KS {u : Fin n} {x : s234_St n} : u ∈ s231sg_KS D0 E0 o d x ↔
    u ∈ s231sg_T D0 E0 o d ∧ s238_Kp D0 d u x := by
  simp [s231sg_KS]

lemma s231sg_mem_Bk {u : Fin n} {Ks : Finset (Fin n)} : u ∈ s231sg_Bk D0 E0 o d Ks ↔
    u ∈ s231sg_T D0 E0 o d ∧ u ∉ Ks := by
  simp [s231sg_Bk]

lemma s231sg_rr_notT (hrr : rr = o ∨ rr = d) : rr ∉ s231sg_T D0 E0 o d := by
  rw [s231sg_mem_T, not_not, s231sg_mem_Q]
  rcases hrr with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

lemma s231sg_RowBlk_notCoin (hc : s231sg_Cf D0 E0 o d) (hrr : rr = o ∨ rr = d) {v : Fin n}
    (hv : v ∈ s231sg_T D0 E0 o d) :
    s238_RowBlk D0 E0 d v ⊆ (s231sg_Coins D0 E0 o d rr)ᶜ := by
  rintro c ⟨h1, h2⟩ (⟨-, h3⟩ | ⟨h3, -⟩)
  · rw [h3] at h2
    rcases mem_insert.1 h2 with h | h
    · exact hc.hod h
    · rcases mem_union.1 h with h | h
      · exact hc.hoD h
      · exact hc.hoE h
  · exact s231sg_rr_notT hrr (h3 ▸ h1 ▸ hv)

lemma s231sg_SA_notCoin {SA : Set (Fin n × Fin n)} (hok : s231sg_AOk D0 E0 o d SA) :
    SA ⊆ (s231sg_Coins D0 E0 o d rr)ᶜ := by
  rintro c hc (⟨h1, h2⟩ | ⟨-, h2⟩)
  · have hQ := (mem_product.1 (mem_coe.1 (hok.sub hc))).1
    rcases mem_union.1 h1 with h | h
    · exact hok.coin c hc ⟨h, h2⟩
    · exact s231sg_mem_T.1 h hQ
  · exact s231sg_mem_T.1 h2 (mem_product.1 (mem_coe.1 (hok.sub hc))).2

lemma s231sg_KS_congr (hc : s231sg_Cf D0 E0 o d) (hrr : rr = o ∨ rr = d) {x x' : s234_St n}
    (h : ∀ c ∈ (s231sg_Coins D0 E0 o d rr)ᶜ, x c = x' c) :
    s231sg_KS D0 E0 o d x = s231sg_KS D0 E0 o d x' := by
  unfold s231sg_KS
  refine filter_congr fun v hv => ?_
  exact s238_dep_Kp v x x' fun c hc' =>
    h c (s231sg_RowBlk_notCoin hc hrr hv (s238_KpBlk_sub v hc'))

/-! ## The core -/

lemma s231sg_pr_RowOK (hc : s231sg_Cf D0 E0 o d) (v : Fin n) :
    pr (1 / 2) (s238_RowOK D0 E0 d v) = s238_rho D0 E0 := by
  unfold s238_RowOK s238_rho
  rw [s230_pr_or_disj, s238_pr_Kp hc.hdD, s238_pr_Gb hc.hDE]
  rintro x ⟨⟨-, h1⟩, ⟨d', hd, h2⟩, -⟩
  rw [h1 d' hd] at h2
  exact Bool.false_ne_true h2

/-- **The product**: `P(A ∧ (∀ w ∈ S, RowOK w) ∧ C) = P(A) ρ^{|S|} P(C)`. -/
theorem s231sg_pr_prod (hc : s231sg_Cf D0 E0 o d) (A C : s234_St n → Prop)
    {SA : Set (Fin n × Fin n)} (hA : Dep A SA)
    (hSA : SA ⊆ ↑(s231sg_Q D0 E0 o d ×ˢ s231sg_Q D0 E0 o d)) (S : Finset (Fin n))
    (hS : S ⊆ s231sg_T D0 E0 o d) (KC : Set (Fin n × Fin n)) (hC : Dep C KC)
    (h1 : ∀ c' ∈ KC, c' ∉ SA)
    (h2 : ∀ c' ∈ KC, c'.1 ∉ S ∨ c'.2 ∉ insert d (D0 ∪ E0)) :
    pr (1 / 2) (fun x => A x ∧ (∀ w ∈ S, s238_RowOK D0 E0 d w x) ∧ C x) =
      pr (1 / 2) A * s238_rho D0 E0 ^ S.card * pr (1 / 2) C := by
  have hdep : ∀ w ∈ S, Dep (s238_RowOK D0 E0 d w) (s238_RowBlk D0 E0 d w) :=
    fun w _ => s238_dep_RowOK w
  have hall := DependsOn.forall_finset S _ (fun w => s238_RowBlk D0 E0 d w) hdep
  rw [pr_and hA (hall.and hC), pr_and hall hC,
    pr_forall_finset _ _ (fun w => s238_RowBlk D0 E0 d w) hdep,
    Finset.prod_congr rfl fun w _ => s231sg_pr_RowOK hc w, Finset.prod_const, mul_assoc]
  · intro w _ w' _ hww'
    rw [Set.disjoint_left]
    rintro c' ⟨h, -⟩ ⟨h', -⟩
    exact hww' (h.symm.trans h')
  · rw [Set.disjoint_left]
    intro c' hc1 hc2
    simp only [Set.mem_iUnion] at hc1
    obtain ⟨w, hw, hcw, hcD⟩ := hc1
    rcases h2 c' hc2 with h | h
    · exact h (hcw ▸ hw)
    · exact h hcD
  · rw [Set.disjoint_left]
    rintro c' hcU (hc1 | hc2)
    · simp only [Set.mem_iUnion] at hc1
      obtain ⟨w, hw, hcw, -⟩ := hc1
      exact s231sg_mem_T.1 (hS hw) (hcw ▸ (mem_product.1 (mem_coe.1 (hSA hcU))).1)
    · exact h1 c' hc2 hcU

/-- `P(Core) = P(A) ρ^{|T|}`. -/
lemma s231sg_pr_Core (hc : s231sg_Cf D0 E0 o d) (A : s234_St n → Prop)
    {SA : Set (Fin n × Fin n)} (hA : Dep A SA)
    (hSA : SA ⊆ ↑(s231sg_Q D0 E0 o d ×ˢ s231sg_Q D0 E0 o d)) :
    pr (1 / 2) (s231sg_Core D0 E0 o d A) =
      pr (1 / 2) A * s238_rho D0 E0 ^ (s231sg_T D0 E0 o d).card := by
  have := s231sg_pr_prod hc A (fun _ => True) hA hSA (s231sg_T D0 E0 o d) subset_rfl ∅
    (fun _ _ _ => Iff.rfl) (fun c' hc' => absurd hc' (Set.notMem_empty c'))
    (fun c' hc' => absurd hc' (Set.notMem_empty c'))
  rw [pr_true, mul_one] at this
  rw [← this]
  exact pr_congr fun x => by simp [s231sg_Core]

lemma s231sg_KpBlk_off {v : Fin n} (hv : v ∈ s231sg_T D0 E0 o d) {SA : Set (Fin n × Fin n)}
    (hSA : SA ⊆ ↑(s231sg_Q D0 E0 o d ×ˢ s231sg_Q D0 E0 o d)) :
    ∀ c' ∈ s238_KpBlk D0 d v, c' ∉ SA := by
  rintro c' ⟨h, -⟩ hcU
  exact s231sg_mem_T.1 hv (h ▸ (mem_product.1 (mem_coe.1 (hSA hcU))).1)

/-- **The number of `K`-points**: Chebyshev on the event `Core`. -/
theorem s231sg_pr_notK (hc : s231sg_Cf D0 E0 o d) (A : s234_St n → Prop)
    {SA : Set (Fin n × Fin n)} (hA : Dep A SA)
    (hSA : SA ⊆ ↑(s231sg_Q D0 E0 o d ×ˢ s231sg_Q D0 E0 o d)) {s : ℝ} (hs : 0 < s) :
    pr (1 / 2) (fun x => s231sg_Core D0 E0 o d A x ∧
      s ≤ |((s231sg_KS D0 E0 o d x).card : ℝ) -
        (s231sg_T D0 E0 o d).card * (s238_kap D0 / s238_rho D0 E0)|) ≤
      pr (1 / 2) (s231sg_Core D0 E0 o d A) *
        ((s231sg_T D0 E0 o d).card * (s238_kap D0 / s238_rho D0 E0) / s ^ 2) := by
  classical
  set R := s231sg_T D0 E0 o d with hR
  set ρ := s238_rho D0 E0 with hρ
  set κ := s238_kap D0 with hκ
  have hρ0 : 0 < ρ := s238_rho_pos
  have hκ0 : 0 < κ := s238_kap_pos
  have ht0 : 0 ≤ κ / ρ := by positivity
  set H := s231sg_Core D0 E0 o d A with hH
  have hPH : pr (1 / 2) H = pr (1 / 2) A * ρ ^ R.card := s231sg_pr_Core hc A hA hSA
  have hKR : ∀ v x, s238_Kp D0 d v x → s238_RowOK D0 E0 d v x := fun v x h => Or.inl h
  have h1 : ∀ v ∈ R, pr (1 / 2) (fun x => H x ∧ s238_Kp D0 d v x) =
      κ / ρ * pr (1 / 2) H := by
    intro v hv
    have e := s231sg_pr_prod hc A (s238_Kp D0 d v) hA hSA (R.erase v) (erase_subset _ _)
      (s238_KpBlk D0 d v) (s238_dep_Kp v) (s231sg_KpBlk_off hv hSA) (fun c' hc' =>
        Or.inl fun hm => (ne_of_mem_erase hm) hc'.1)
    rw [card_erase_of_mem hv, s238_pr_Kp hc.hdD, ← hρ, ← hκ] at e
    have e2 : pr (1 / 2) (fun x => H x ∧ s238_Kp D0 d v x) =
        pr (1 / 2) (fun x => A x ∧ (∀ w ∈ R.erase v, s238_RowOK D0 E0 d w x) ∧
          s238_Kp D0 d v x) := by
      refine pr_congr fun x => ⟨fun ⟨⟨a1, a2⟩, a3⟩ =>
        ⟨a1, fun w hw => a2 w (mem_of_mem_erase hw), a3⟩, fun ⟨a1, a2, a3⟩ =>
        ⟨⟨a1, fun w hw => ?_⟩, a3⟩⟩
      by_cases hwv : w = v
      · rw [hwv]; exact hKR v x a3
      · exact a2 w (mem_erase.2 ⟨hwv, hw⟩)
    rw [e2, e, hPH]
    have hc1 : R.card = (R.card - 1) + 1 := by
      have := card_pos.2 ⟨v, hv⟩; omega
    rw [hc1, pow_succ, Nat.add_sub_cancel]
    field_simp
  have h2 : ∀ v ∈ R, ∀ w ∈ R, v ≠ w →
      pr (1 / 2) (fun x => H x ∧ s238_Kp D0 d v x ∧ s238_Kp D0 d w x) =
      (κ / ρ) ^ 2 * pr (1 / 2) H := by
    intro v hv w hw hvw
    have hdisj : Disjoint (s238_KpBlk D0 d v) (s238_KpBlk D0 d w) := by
      rw [Set.disjoint_left]
      rintro c' ⟨h1, -⟩ ⟨h2, -⟩
      exact hvw (h1.symm.trans h2)
    have hCC : pr (1 / 2) (fun x => s238_Kp D0 d v x ∧ s238_Kp D0 d w x) = κ * κ := by
      rw [pr_and (s238_dep_Kp v) (s238_dep_Kp w) hdisj, s238_pr_Kp hc.hdD, s238_pr_Kp hc.hdD]
    have e := s231sg_pr_prod hc A (fun x => s238_Kp D0 d v x ∧ s238_Kp D0 d w x) hA hSA
      ((R.erase v).erase w) ((erase_subset _ _).trans (erase_subset _ _))
      (s238_KpBlk D0 d v ∪ s238_KpBlk D0 d w) ((s238_dep_Kp v).and (s238_dep_Kp w))
      (fun c' hc' => hc'.elim (s231sg_KpBlk_off hv hSA c') (s231sg_KpBlk_off hw hSA c'))
      (fun c' hc' => by
        rcases hc' with ⟨h, -⟩ | ⟨h, -⟩
        · exact Or.inl fun hm => (ne_of_mem_erase (mem_of_mem_erase hm)) h
        · exact Or.inl fun hm => (ne_of_mem_erase hm) h)
    have hw' : w ∈ R.erase v := mem_erase.2 ⟨hvw.symm, hw⟩
    rw [card_erase_of_mem hw', card_erase_of_mem hv, hCC, ← hρ] at e
    have e2 : pr (1 / 2) (fun x => H x ∧ s238_Kp D0 d v x ∧ s238_Kp D0 d w x) =
        pr (1 / 2) (fun x => A x ∧ (∀ u ∈ (R.erase v).erase w, s238_RowOK D0 E0 d u x) ∧
          s238_Kp D0 d v x ∧ s238_Kp D0 d w x) := by
      refine pr_congr fun x => ⟨fun ⟨⟨a1, a2⟩, a3⟩ =>
        ⟨a1, fun u hu => a2 u (mem_of_mem_erase (mem_of_mem_erase hu)), a3⟩,
        fun ⟨a1, a2, a3⟩ => ⟨⟨a1, fun u hu => ?_⟩, a3⟩⟩
      by_cases huv : u = v
      · rw [huv]; exact hKR v x a3.1
      · by_cases huw : u = w
        · rw [huw]; exact hKR w x a3.2
        · exact a2 u (mem_erase.2 ⟨huw, mem_erase.2 ⟨huv, hu⟩⟩)
    rw [e2, e, hPH]
    have hc2 : R.card = (R.card - 1 - 1) + 2 := by
      have : 1 < R.card := Finset.one_lt_card.2 ⟨v, hv, w, hw, hvw⟩
      omega
    have e3 : ρ ^ R.card = ρ ^ (R.card - 1 - 1) * ρ ^ 2 := by rw [← pow_add, ← hc2]
    rw [e3]
    field_simp
  have hch := Modal.S207.s207_cheb R H (fun v x => s238_Kp D0 d v x) ht0 h1 h2 hs
  refine le_trans (le_of_eq (pr_congr fun x => ?_)) hch
  unfold s231sg_KS
  exact Iff.of_eq (by congr!)

/-! ## The classes depend only on the patterns -/

variable (D0 E0 o rr) in
/-- The patterns of `x` and `x'` agree on `D0 ∪ E0 ∪ Ks`. -/
def s231sg_PatEq (Ks : Finset (Fin n)) (x x' : s234_St n) : Prop :=
  (∀ u ∈ D0 ∪ E0 ∪ Ks, x (u, o) = x' (u, o)) ∧ ∀ w ∈ Ks, x (rr, w) = x' (rr, w)

lemma s231sg_sF_congr {Ks : Finset (Fin n)} {x x' : s234_St n}
    (h : s231sg_PatEq D0 E0 o rr Ks x x') (t : s231sg_Tri) :
    s231sg_sF (s231sg_Fxx D0 E0 o d rr Ks x) t = s231sg_sF (s231sg_Fxx D0 E0 o d rr Ks x') t := by
  have eD : (D0.filter fun w => t.1 (x (w, o)) = true) =
      D0.filter fun w => t.1 (x' (w, o)) = true :=
    filter_congr fun w hw => by rw [h.1 w (by simp [hw])]
  have eE : (E0.filter fun w => t.2.1 (x (w, o)) = true) =
      E0.filter fun w => t.2.1 (x' (w, o)) = true :=
    filter_congr fun w hw => by rw [h.1 w (by simp [hw])]
  have eK : (Ks.filter fun w => t.2.2 (x (rr, w), x (w, o)) = true) =
      Ks.filter fun w => t.2.2 (x' (rr, w), x' (w, o)) = true :=
    filter_congr fun w hw => by rw [h.1 w (by simp [hw]), h.2 w hw]
  change (D0.filter fun w => t.1 (x (w, o)) = true).card +
    (E0.filter fun w => t.2.1 (x (w, o)) = true).card +
    (Ks.filter fun w => t.2.2 (x (rr, w), x (w, o)) = true).card = _
  rw [eD, eE, eK]
  rfl

lemma s231sg_labF_congrF {Ks : Finset (Fin n)} {x x' : s234_St n}
    (h : s231sg_PatEq D0 E0 o rr Ks x x') (y : s234_St n) (v : Fin n) :
    s231sg_labF (s231sg_Fxx D0 E0 o d rr Ks x) y v =
      s231sg_labF (s231sg_Fxx D0 E0 o d rr Ks x') y v := by
  unfold s231sg_labF s231sg_Fxx
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> funext i <;> dsimp only
  · exact decide_eq_decide.2 (forall₂_congr fun w hw => by rw [h.1 w (by simp [hw])])
  · exact decide_eq_decide.2 (forall₂_congr fun w hw => by rw [h.1 w (by simp [hw])])
  · exact decide_eq_decide.2 (forall₂_congr fun w hw => by
      rw [h.1 w (by simp [hw]), h.2 w hw])

lemma s231sg_ConcF_congr {Ks : Finset (Fin n)} {x x' : s234_St n}
    (h : s231sg_PatEq D0 E0 o rr Ks x x') (tb : ℝ) (h0 h1 s0 s1 : ℕ) :
    s231sg_ConcF D0 E0 o d rr tb h0 h1 s0 s1 Ks x ↔
      s231sg_ConcF D0 E0 o d rr tb h0 h1 s0 s1 Ks x' := by
  have e1 : ∀ i, s231sg_cnt o D0 x i = s231sg_cnt o D0 x' i := fun i => by
    unfold s231sg_cnt; congr 1
    exact filter_congr fun w hw => by rw [h.1 w (by simp [hw])]
  have e2 : ∀ i, s231sg_cnt o E0 x i = s231sg_cnt o E0 x' i := fun i => by
    unfold s231sg_cnt; congr 1
    exact filter_congr fun w hw => by rw [h.1 w (by simp [hw])]
  have e3 : ∀ p, s231sg_cntK o rr Ks x p = s231sg_cntK o rr Ks x' p := fun p => by
    unfold s231sg_cntK; congr 1
    exact filter_congr fun w hw => by rw [h.1 w (by simp [hw]), h.2 w hw]
  unfold s231sg_ConcF s231sg_Bal s231sg_Gap
  simp only [e1, e2, e3, s231sg_sF_congr (d := d) h]

/-! ## (Bal): Chebyshev -/

/-- One class of `D0` or `E0`. -/
lemma s231sg_pr_cnt_dev (P : Finset (Fin n)) (i : Bool) {tb : ℝ} (htb : 0 < tb) :
    pr (1 / 2) (fun x : s234_St n => ¬ |(s231sg_cnt o P x i : ℝ) - P.card / 2| < tb) ≤
      P.card / 2 / tb ^ 2 := by
  classical
  have h1 : ∀ u ∈ P, pr (1 / 2) (fun x : s234_St n => x (u, o) = i) = 1 / 2 :=
    fun u _ => s230_pr_eq _ _
  have h2 : ∀ u ∈ P, ∀ w ∈ P, u ≠ w → pr (1 / 2) (fun x : s234_St n =>
      x (u, o) = i ∧ x (w, o) = i) = (1 / 2) ^ 2 := by
    intro u _ w _ huw
    rw [pr_and (s230_dep_eq (u, o) i) (s230_dep_eq (w, o) i), s230_pr_eq, s230_pr_eq]
    · ring
    · rw [Set.disjoint_singleton]
      exact fun h => huw (Prod.mk.inj h).1
  have := s055_cheb (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) P
    (fun u (x : s234_St n) => x (u, o) = i) (by norm_num) h1 h2 htb
  refine le_trans (le_of_eq (pr_congr fun x => ?_)) (this.trans (le_of_eq (by ring)))
  unfold s231sg_cnt
  rw [not_lt, show (P.card : ℝ) / 2 = P.card * (1 / 2) by ring]

/-- One `K`-class. -/
lemma s231sg_pr_cntK_dev (Ks : Finset (Fin n)) (hrr : rr ∉ Ks) (p : Bool × Bool) {tb : ℝ}
    (htb : 0 < tb) :
    pr (1 / 2) (fun x : s234_St n => ¬ |(s231sg_cntK o rr Ks x p : ℝ) - Ks.card / 4| < tb) ≤
      Ks.card / 4 / tb ^ 2 := by
  classical
  have hne : ∀ u ∈ Ks, ((rr, u) : Fin n × Fin n) ≠ (u, o) := fun u hu h =>
    hrr ((Prod.mk.inj h).1 ▸ hu)
  have h1 : ∀ u ∈ Ks, pr (1 / 2) (fun x : s234_St n => x (rr, u) = p.1 ∧ x (u, o) = p.2) =
      1 / 4 := fun u hu => s230_pr_eq2 (hne u hu) _ _
  have h2 : ∀ u ∈ Ks, ∀ w ∈ Ks, u ≠ w → pr (1 / 2) (fun x : s234_St n =>
      (x (rr, u) = p.1 ∧ x (u, o) = p.2) ∧ (x (rr, w) = p.1 ∧ x (w, o) = p.2)) =
      (1 / 4) ^ 2 := by
    intro u hu w hw huw
    rw [pr_and (s230_dep_eq2 (rr, u) (u, o) p.1 p.2) (s230_dep_eq2 (rr, w) (w, o) p.1 p.2),
      h1 u hu, h1 w hw]
    · ring
    · rw [Set.disjoint_left]
      rintro c (rfl | rfl) (h | h)
      · exact huw (Prod.mk.inj h).2
      · exact hrr ((Prod.mk.inj h).1 ▸ hw)
      · exact hrr ((Prod.mk.inj h).1.symm ▸ hu)
      · exact huw (Prod.mk.inj h).1
  have := s055_cheb (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) Ks
    (fun u (x : s234_St n) => x (rr, u) = p.1 ∧ x (u, o) = p.2) (by norm_num) h1 h2 htb
  refine le_trans (le_of_eq (pr_congr fun x => ?_)) (this.trans (le_of_eq (by ring)))
  unfold s231sg_cntK
  rw [not_lt, show (Ks.card : ℝ) / 4 = Ks.card * (1 / 4) by ring]
  have : (Ks.filter fun w => (x (rr, w), x (w, o)) = p) =
      Ks.filter fun w => x (rr, w) = p.1 ∧ x (w, o) = p.2 :=
    filter_congr fun w _ => Prod.ext_iff
  rw [this]

/-- **(Bal) fails with probability at most `(|D0| + |E0| + |Ks|)/t_b²`.** -/
theorem s231sg_pr_notBal (Ks : Finset (Fin n)) (hrr : rr ∉ Ks) {tb : ℝ} (htb : 0 < tb) :
    pr (1 / 2) (fun x : s234_St n => ¬ s231sg_Bal D0 E0 o rr tb Ks x) ≤
      ((D0.card : ℝ) + E0.card + Ks.card) / tb ^ 2 := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hsplit : ∀ x : s234_St n, ¬ s231sg_Bal D0 E0 o rr tb Ks x →
      ((∃ i ∈ (univ : Finset Bool), ¬ |(s231sg_cnt o D0 x i : ℝ) - D0.card / 2| < tb) ∨
        (∃ i ∈ (univ : Finset Bool), ¬ |(s231sg_cnt o E0 x i : ℝ) - E0.card / 2| < tb)) ∨
      ∃ p ∈ (univ : Finset (Bool × Bool)),
        ¬ |(s231sg_cntK o rr Ks x p : ℝ) - Ks.card / 4| < tb := by
    intro x hx
    unfold s231sg_Bal at hx
    by_cases h1 : ∀ i, |(s231sg_cnt o D0 x i : ℝ) - D0.card / 2| < tb
    · by_cases h2 : ∀ i, |(s231sg_cnt o E0 x i : ℝ) - E0.card / 2| < tb
      · have h3 : ¬ ∀ p, |(s231sg_cntK o rr Ks x p : ℝ) - Ks.card / 4| < tb :=
          fun h3 => hx ⟨h1, h2, h3⟩
        push Not at h3
        obtain ⟨p, hp⟩ := h3
        exact Or.inr ⟨p, mem_univ _, not_lt.2 hp⟩
      · push Not at h2
        obtain ⟨i, hi⟩ := h2
        exact Or.inl (Or.inr ⟨i, mem_univ _, not_lt.2 hi⟩)
    · push Not at h1
      obtain ⟨i, hi⟩ := h1
      exact Or.inl (Or.inl ⟨i, mem_univ _, not_lt.2 hi⟩)
  have hD := (pr_exists_le hp hp1 univ _).trans (Finset.sum_le_sum fun i (_ : i ∈ univ) =>
    s231sg_pr_cnt_dev (o := o) D0 i htb)
  have hE := (pr_exists_le hp hp1 univ _).trans (Finset.sum_le_sum fun i (_ : i ∈ univ) =>
    s231sg_pr_cnt_dev (o := o) E0 i htb)
  have hK := (pr_exists_le hp hp1 univ _).trans (Finset.sum_le_sum fun p (_ : p ∈ univ) =>
    s231sg_pr_cntK_dev (o := o) Ks hrr p htb)
  rw [Finset.sum_const, nsmul_eq_mul] at hD hE hK
  have c2 : ((univ : Finset Bool).card : ℝ) = 2 := by simp
  have c4 : ((univ : Finset (Bool × Bool)).card : ℝ) = 4 := by simp [Finset.card_univ]
  rw [c2] at hD hE
  rw [c4] at hK
  refine (pr_mono hp hp1 hsplit).trans ((pr_or_le hp hp1 _ _).trans ?_)
  refine (add_le_add ((pr_or_le hp hp1 _ _).trans (add_le_add hD hE)) hK).trans (le_of_eq ?_)
  ring

/-! ## The gap: anticoncentration -/

/-- A sum of a count and a number that depends on the other coins. -/
lemma s231sg_ac_add (K : Set (Fin n × Fin n)) (N e : s234_St n → ℕ)
    (he : ∀ x x' : s234_St n, (∀ c ∈ K, x c = x' c) → e x = e x')
    (hN : ∀ x x' : s234_St n, (∀ c ∈ Kᶜ, x c = x' c) → N x = N x') {ε : ℝ} (hε : 0 ≤ ε)
    (hj : ∀ j, pr (1 / 2) (fun x : s234_St n => N x = j) ≤ ε) (s : ℕ) :
    pr (1 / 2) (fun x : s234_St n => N x + e x = s) ≤ ε := by
  have hF : ∀ a : ℕ, Dep (fun x : s234_St n => N x + a = s) Kᶜ := by
    intro a x x' h
    change _ + a = s ↔ _ + a = s
    rw [hN x x' h]
  have hc := pr_condition (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) e he (fun _ => True)
    (fun a x => N x + a = s) hF hε (fun a _ => by
      refine (pr_mono (by norm_num) (by norm_num) (B := fun x : s234_St n =>
        N x = s - a) fun x hx => by omega).trans ?_
      exact hj _)
  refine le_trans (le_of_eq (pr_congr fun x => ?_)) hc
  simp

/-- A class of `P` (by the arrow to `o`) has exactly `j` points with probability at most
`1/w`. -/
lemma s231sg_ac1 (P : Finset (Fin n)) (f : Bool → Bool) (h1 : ∃ i, f i = true)
    (h0 : ∃ i, f i = false) {w : ℕ} (hw : 0 < w) (hP : 4 * w ^ 2 ≤ P.card + 1) (j : ℕ) :
    pr (1 / 2) (fun x : s234_St n => (P.filter fun u => f (x (u, o)) = true).card = j) ≤
      1 / w := by
  classical
  obtain ⟨b, hb⟩ := h1
  have hf : ∀ c, f c = true ↔ c = b := by
    intro c
    obtain ⟨b', hb'⟩ := h0
    constructor
    · intro hc
      cases c <;> cases b <;> cases b' <;> simp_all
    · rintro rfl; exact hb
  have e : ∀ x : s234_St n, (P.filter fun u => f (x (u, o)) = true).card =
      s230_cnt (P.image fun u => ((u, o) : Fin n × Fin n)) (fun _ => b) x := by
    intro x
    unfold s230_cnt
    rw [filter_image, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    congr 1
    exact filter_congr fun u _ => by simp [hf]
  rw [pr_congr fun x => by rw [e x], s230_pr_cnt,
    card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
  exact s230_point j hw hP

/-- A union of `K`-classes has exactly `j` points with probability at most `2/w`. -/
lemma s231sg_ac2 (Ks : Finset (Fin n)) (hrr : rr ∉ Ks) (f : Bool × Bool → Bool)
    (h1 : ∃ i, f i = true) (h0 : ∃ i, f i = false) {w : ℕ} (hw : 0 < w)
    (hK : 16 * w ^ 2 ≤ Ks.card) (j : ℕ) :
    pr (1 / 2) (fun x : s234_St n =>
      (Ks.filter fun u => f (x (rr, u), x (u, o)) = true).card = j) ≤ 2 / w := by
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  have hK8 : 8 * w ≤ Ks.card := by nlinarith
  have hK0 : (0 : ℝ) < Ks.card := by
    have : 0 < Ks.card := by omega
    exact_mod_cast this
  have hb : (8 : ℝ) / Ks.card ≤ 1 / w := by
    rw [div_le_div_iff₀ hK0 hwr]
    have : ((8 * w : ℕ) : ℝ) ≤ Ks.card := by exact_mod_cast hK8
    push_cast at this; linarith
  have e : (2 : ℝ) / w = 1 / w + 1 / w := by ring
  have hco : s230_Coords Ks (fun u => ((rr, u) : Fin n × Fin n)) (fun u => (u, o)) :=
    ⟨fun _ _ _ _ h => (Prod.mk.inj h).2, fun _ _ _ _ h => (Prod.mk.inj h).1,
      fun u _ u' hu' h => hrr ((Prod.mk.inj h).1 ▸ hu')⟩
  have hco' : s230_Coords Ks (fun u => ((u, o) : Fin n × Fin n)) (fun u => (rr, u)) :=
    ⟨fun _ _ _ _ h => (Prod.mk.inj h).1, fun _ _ _ _ h => (Prod.mk.inj h).2,
      fun u hu u' _ h => hrr ((Prod.mk.inj h).1.symm ▸ hu)⟩
  by_cases h : ∃ β0, f (true, β0) ≠ f (false, β0)
  · obtain ⟨β0, hβ⟩ := h
    have := s230_ac hco (fun α β => f (α, β)) (β0 := β0) hβ hw hK j
    rw [e]
    exact this.trans (by linarith)
  · push Not at h
    have hβ : f (true, true) ≠ f (true, false) := by
      intro heq
      obtain ⟨⟨a1, b1⟩, h1⟩ := h1
      obtain ⟨⟨a0, b0⟩, h0⟩ := h0
      have ht := h true
      have hf := h false
      cases a1 <;> cases b1 <;> cases a0 <;> cases b0 <;> simp_all
    have := s230_ac hco' (fun β α => f (α, β)) (β0 := true) hβ hw hK j
    rw [e]
    exact this.trans (by linarith)

/-- `t` is not trivial on one of the three kinds of classes. -/
def s231sg_Nc (t : s231sg_Tri) : Prop :=
  ((∃ i, t.1 i = true) ∧ ∃ i, t.1 i = false) ∨
  ((∃ i, t.2.1 i = true) ∧ ∃ i, t.2.1 i = false) ∨
  ((∃ i, t.2.2 i = true) ∧ ∃ i, t.2.2 i = false)

/-- `s(t)` takes each value with probability at most `2/w`, for `t` not trivial. -/
lemma s231sg_pr_sF_le (hc : s231sg_Cf D0 E0 o d) (hrr : rr = o ∨ rr = d)
    {Ks : Finset (Fin n)} (hKs : Ks ⊆ s231sg_T D0 E0 o d) {w : ℕ} (hw : 0 < w)
    (hD : 16 * w ^ 2 ≤ D0.card) (hE : 16 * w ^ 2 ≤ E0.card) (hK : 16 * w ^ 2 ≤ Ks.card)
    {t : s231sg_Tri} (ht : s231sg_Nc t) (s : ℕ) :
    pr (1 / 2) (fun x : s234_St n => s231sg_sF (s231sg_Fxx D0 E0 o d rr Ks x) t = s) ≤
      2 / w := by
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  have h12 : (1 : ℝ) / w ≤ 2 / w := by gcongr; norm_num
  have hw1 : 1 ≤ w ^ 2 := Nat.one_le_pow _ _ hw
  have hrrK : rr ∉ Ks := fun h => s231sg_rr_notT hrr (hKs h)
  have hrD : rr ∉ D0 := by rcases hrr with rfl | rfl <;> [exact hc.hoD; exact hc.hdD]
  have hrE : rr ∉ E0 := by rcases hrr with rfl | rfl <;> [exact hc.hoE; exact hc.hdE]
  have hKD : ∀ w ∈ Ks, w ∉ D0 := fun w hw => (s231sg_mem_T'.1 (hKs hw)).2.2.1
  have hKE : ∀ w ∈ Ks, w ∉ E0 := fun w hw => (s231sg_mem_T'.1 (hKs hw)).2.2.2
  set ND : s234_St n → ℕ := fun x => (D0.filter fun u => t.1 (x (u, o)) = true).card with hND
  set NE : s234_St n → ℕ := fun x => (E0.filter fun u => t.2.1 (x (u, o)) = true).card
    with hNE
  set NK : s234_St n → ℕ := fun x =>
    (Ks.filter fun u => t.2.2 (x (rr, u), x (u, o)) = true).card with hNK
  have hsF : ∀ x, s231sg_sF (s231sg_Fxx D0 E0 o d rr Ks x) t = ND x + NE x + NK x :=
    fun x => rfl
  -- dependence
  have dD : ∀ (S : Set (Fin n × Fin n)), (∀ u ∈ D0, (u, o) ∈ S) →
      ∀ x x' : s234_St n, (∀ c ∈ S, x c = x' c) → ND x = ND x' := by
    intro S hS x x' h
    simp only [hND]
    congr 1; exact filter_congr fun u hu => by rw [h _ (hS u hu)]
  have dE : ∀ (S : Set (Fin n × Fin n)), (∀ u ∈ E0, (u, o) ∈ S) →
      ∀ x x' : s234_St n, (∀ c ∈ S, x c = x' c) → NE x = NE x' := by
    intro S hS x x' h
    simp only [hNE]
    congr 1; exact filter_congr fun u hu => by rw [h _ (hS u hu)]
  have dK : ∀ (S : Set (Fin n × Fin n)), (∀ u ∈ Ks, (u, o) ∈ S ∧ (rr, u) ∈ S) →
      ∀ x x' : s234_St n, (∀ c ∈ S, x c = x' c) → NK x = NK x' := by
    intro S hS x x' h
    simp only [hNK]
    congr 1; exact filter_congr fun u hu => by rw [h _ (hS u hu).1, h _ (hS u hu).2]
  rw [pr_congr fun x => by rw [hsF x]]
  rcases ht with ⟨h1, h0⟩ | ⟨h1, h0⟩ | ⟨h1, h0⟩
  · -- `D`
    have := s231sg_ac_add {c | c.1 ∉ D0} ND (fun x => NE x + NK x)
      (fun x x' h => by
        rw [dE _ (fun u hu => show u ∉ D0 from fun h' =>
            Finset.disjoint_left.1 hc.hDE h' hu) x x' h,
          dK _ (fun u hu => ⟨hKD u hu, hrD⟩) x x' h])
      (dD _ fun u hu => by simpa using hu) (by positivity)
      (fun j => (s231sg_ac1 D0 t.1 h1 h0 hw (by omega) j).trans h12) s
    exact le_trans (le_of_eq (pr_congr fun x => by rw [add_assoc])) this
  · -- `E`
    have := s231sg_ac_add {c | c.1 ∉ E0} NE (fun x => ND x + NK x)
      (fun x x' h => by
        rw [dD _ (fun u hu => show u ∉ E0 from fun h' =>
            Finset.disjoint_left.1 hc.hDE hu h') x x' h,
          dK _ (fun u hu => ⟨hKE u hu, hrE⟩) x x' h])
      (dE _ fun u hu => by simpa using hu) (by positivity)
      (fun j => (s231sg_ac1 E0 t.2.1 h1 h0 hw (by omega) j).trans h12) s
    exact le_trans (le_of_eq (pr_congr fun x => by
      rw [show ND x + NE x + NK x = NE x + (ND x + NK x) by ring])) this
  · -- `K`
    have := s231sg_ac_add {c | c.1 ∈ D0 ∪ E0} NK (fun x => ND x + NE x)
      (fun x x' h => by
        rw [dD _ (fun u hu => show u ∈ D0 ∪ E0 from mem_union_left _ hu) x x' h,
          dE _ (fun u hu => show u ∈ D0 ∪ E0 from mem_union_right _ hu) x x' h])
      (dK _ fun u hu => ⟨by simpa using ⟨hKD u hu, hKE u hu⟩, by simpa using ⟨hrD, hrE⟩⟩)
      (by positivity) (fun j => s231sg_ac2 Ks hrrK t.2.2 h1 h0 hw hK j) s
    exact le_trans (le_of_eq (pr_congr fun x => by
      rw [show ND x + NE x + NK x = NK x + (ND x + NE x) by ring])) this

lemma s231sg_card_tri : (univ : Finset s231sg_Tri).card = 256 := by
  rw [Finset.card_univ]
  simp [Fintype.card_prod, Fintype.card_bool]

/-- **The gap fails with probability at most `256 (s₁ - s₀) · 2/w`.** -/
theorem s231sg_pr_notGap (hc : s231sg_Cf D0 E0 o d) (hrr : rr = o ∨ rr = d)
    {Ks : Finset (Fin n)} (hKs : Ks ⊆ s231sg_T D0 E0 o d) {w s0 s1 : ℕ} (hw : 0 < w)
    (hD : 16 * w ^ 2 ≤ D0.card) (hE : 16 * w ^ 2 ≤ E0.card) (hK : 16 * w ^ 2 ≤ Ks.card)
    (hs1 : s1 ≤ Ks.card) :
    pr (1 / 2) (fun x : s234_St n => ¬ s231sg_Gap D0 E0 o d rr s0 s1 Ks x) ≤
      256 * ((s1 - s0 : ℕ) : ℝ) * (2 / w) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  have hsplit : ∀ x : s234_St n, ¬ s231sg_Gap D0 E0 o d rr s0 s1 Ks x →
      ∃ t ∈ (univ : Finset s231sg_Tri), ∃ s ∈ Ioo s0 s1,
        s231sg_Nc t ∧ s231sg_sF (s231sg_Fxx D0 E0 o d rr Ks x) t = s := by
    intro x hx
    unfold s231sg_Gap at hx
    push Not at hx
    obtain ⟨t, hadm, hs0', hs1'⟩ := hx
    refine ⟨t, mem_univ _, _, mem_Ioo.2 ⟨hs0', hs1'⟩, ?_, rfl⟩
    by_contra hnc
    unfold s231sg_Nc at hnc
    push Not at hnc
    obtain ⟨hd, he, hk⟩ := hnc
    have hMd : ∀ i, t.1 i = false := fun i => by
      by_contra hi
      obtain ⟨i0, hi0⟩ := hadm.1
      exact absurd hi0 (by simpa using hd ⟨i, by simpa using hi⟩ i0)
    have hMe : ∀ i, t.2.1 i = false := fun i => by
      by_contra hi
      obtain ⟨i0, hi0⟩ := hadm.2
      exact absurd hi0 (by simpa using he ⟨i, by simpa using hi⟩ i0)
    have eD : (D0.filter fun u => t.1 (x (u, o)) = true) = ∅ :=
      filter_false_of_mem fun u _ => by simp [hMd]
    have eE : (E0.filter fun u => t.2.1 (x (u, o)) = true) = ∅ :=
      filter_false_of_mem fun u _ => by simp [hMe]
    have hsF : s231sg_sF (s231sg_Fxx D0 E0 o d rr Ks x) t =
        (Ks.filter fun u => t.2.2 (x (rr, u), x (u, o)) = true).card := by
      change (D0.filter fun u => t.1 (x (u, o)) = true).card +
        (E0.filter fun u => t.2.1 (x (u, o)) = true).card + _ = _
      rw [eD, eE, card_empty, zero_add, zero_add]
      rfl
    rw [hsF] at hs0' hs1'
    by_cases hMk : ∃ i, t.2.2 i = true
    · have hall : ∀ i, t.2.2 i = true := fun i => by simpa using hk hMk i
      rw [filter_true_of_mem fun u _ => hall _] at hs1'
      omega
    · push Not at hMk
      rw [filter_false_of_mem fun u _ => by simp [hMk]] at hs0'
      simp at hs0'
  refine (pr_mono hp hp1 hsplit).trans ((pr_exists_le hp hp1 _ _).trans ?_)
  have hM : ∀ t ∈ (univ : Finset s231sg_Tri),
      pr (1 / 2) (fun x : s234_St n => ∃ s ∈ Ioo s0 s1,
        s231sg_Nc t ∧ s231sg_sF (s231sg_Fxx D0 E0 o d rr Ks x) t = s) ≤
        ((s1 - s0 : ℕ) : ℝ) * (2 / w) := by
    intro t _
    refine (pr_exists_le hp hp1 _ _).trans ?_
    have hone : ∀ s ∈ Ioo s0 s1, pr (1 / 2) (fun x : s234_St n =>
        s231sg_Nc t ∧ s231sg_sF (s231sg_Fxx D0 E0 o d rr Ks x) t = s) ≤ 2 / w := by
      intro s _
      by_cases ht : s231sg_Nc t
      · exact (pr_mono hp hp1 fun x hx => hx.2).trans
          (s231sg_pr_sF_le hc hrr hKs hw hD hE hK ht s)
      · rw [pr_congr (fun x : s234_St n => iff_false_intro (fun h => ht h.1)), pr_false]
        positivity
    refine (Finset.sum_le_sum hone).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioo]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (by omega : s1 - s0 - 1 ≤ s1 - s0)
  refine (Finset.sum_le_sum hM).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, s231sg_card_tri]
  push_cast; ring

/-- **The classes are good with probability near 1**, for a fixed set of `K`-points. -/
theorem s231sg_pr_notConcF (hc : s231sg_Cf D0 E0 o d) (hrr : rr = o ∨ rr = d)
    {Ks : Finset (Fin n)} (hKs : Ks ⊆ s231sg_T D0 E0 o d) {w h0 h1 s0 s1 : ℕ} {tb : ℝ}
    (htb : 0 < tb) (hw : 0 < w) (hD : 16 * w ^ 2 ≤ D0.card) (hE : 16 * w ^ 2 ≤ E0.card)
    (hK : 16 * w ^ 2 ≤ Ks.card) (hs1 : s1 ≤ Ks.card) (hK0 : h0 ≤ Ks.card)
    (hK1 : Ks.card ≤ h1) :
    pr (1 / 2) (fun x : s234_St n => ¬ s231sg_ConcF D0 E0 o d rr tb h0 h1 s0 s1 Ks x) ≤
      ((D0.card : ℝ) + E0.card + h1) / tb ^ 2 + 256 * ((s1 - s0 : ℕ) : ℝ) * (2 / w) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hrrK : rr ∉ Ks := fun h => s231sg_rr_notT hrr (hKs h)
  have hB := s231sg_pr_notBal (D0 := D0) (E0 := E0) (o := o) Ks hrrK htb
  have hG := s231sg_pr_notGap (s0 := s0) hc hrr hKs hw hD hE hK hs1
  have hKc : ((D0.card : ℝ) + E0.card + Ks.card) / tb ^ 2 ≤
      ((D0.card : ℝ) + E0.card + h1) / tb ^ 2 := by
    have : (Ks.card : ℝ) ≤ h1 := by exact_mod_cast hK1
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine (pr_mono hp hp1 (B := fun x : s234_St n =>
    ¬ s231sg_Bal D0 E0 o rr tb Ks x ∨ ¬ s231sg_Gap D0 E0 o d rr s0 s1 Ks x)
    fun x hx => ?_).trans ((pr_or_le hp hp1 _ _).trans (add_le_add (hB.trans hKc) hG))
  by_contra hno
  push Not at hno
  exact hx ⟨hno.1, hno.2, hK0, hK1⟩

/-- **The classes are good**, given `Core` and the number of `K`-points. -/
theorem s231sg_pr_key (hc : s231sg_Cf D0 E0 o d) (hrr : rr = o ∨ rr = d)
    (A : s234_St n → Prop) {SA : Set (Fin n × Fin n)} (hA : Dep A SA)
    (hok : s231sg_AOk D0 E0 o d SA) {w h0 h1 s0 s1 : ℕ} {tb : ℝ} (htb : 0 < tb) (hw : 0 < w)
    (hD : 16 * w ^ 2 ≤ D0.card) (hE : 16 * w ^ 2 ≤ E0.card) (hK : 16 * w ^ 2 ≤ h0)
    (hs1 : s1 ≤ h0) :
    pr (1 / 2) (fun x => s231sg_Core D0 E0 o d A x ∧
      (h0 ≤ (s231sg_KS D0 E0 o d x).card ∧ (s231sg_KS D0 E0 o d x).card ≤ h1) ∧
      ¬ s231sg_ConcF D0 E0 o d rr tb h0 h1 s0 s1 (s231sg_KS D0 E0 o d x) x) ≤
      pr (1 / 2) (s231sg_Core D0 E0 o d A) *
        (((D0.card : ℝ) + E0.card + h1) / tb ^ 2 + 256 * ((s1 - s0 : ℕ) : ℝ) * (2 / w)) := by
  classical
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  set K := (s231sg_Coins D0 E0 o d rr)ᶜ with hK'
  have hH : Dep (s231sg_Core D0 E0 o d A) K := by
    refine (hA.and (DependsOn.forall_finset (s231sg_T D0 E0 o d) _
      (fun w => s238_RowBlk D0 E0 d w) fun w _ => s238_dep_RowOK w)).mono ?_
    rintro c' (hc' | hc')
    · exact s231sg_SA_notCoin hok hc'
    · simp only [Set.mem_iUnion] at hc'
      obtain ⟨w, hw, hcw⟩ := hc'
      exact s231sg_RowBlk_notCoin hc hrr hw hcw
  have hG : Dep (fun x : s234_St n => h0 ≤ (s231sg_KS D0 E0 o d x).card ∧
      (s231sg_KS D0 E0 o d x).card ≤ h1) K := fun x x' h => by
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [s231sg_KS_congr hc hrr h]
  refine Modal.S212.cond_restrict K _ _ _ hH hG (by positivity) fun a' ha' => ?_
  set Ks := s231sg_KS D0 E0 o d a' with hKs
  have hsub : Ks ⊆ s231sg_T D0 E0 o d := s231sg_KS_sub
  have hcongr : ∀ x : s234_St n,
      (¬ s231sg_ConcF D0 E0 o d rr tb h0 h1 s0 s1
        (s231sg_KS D0 E0 o d (Modal.S212.merge K a' x)) (Modal.S212.merge K a' x)) ↔
      ¬ s231sg_ConcF D0 E0 o d rr tb h0 h1 s0 s1 Ks x := by
    intro x
    have e1 : s231sg_KS D0 E0 o d (Modal.S212.merge K a' x) = Ks :=
      s231sg_KS_congr hc hrr fun c' hc' => Modal.S212.merge_on hc'
    rw [e1]
    refine not_congr (s231sg_ConcF_congr ⟨fun q hq => ?_, fun q hq => ?_⟩ _ _ _ _ _)
    · have hq' : q ∈ D0 ∪ E0 ∪ s231sg_T D0 E0 o d := by
        rcases mem_union.1 hq with h | h
        · exact mem_union_left _ h
        · exact mem_union_right _ (hsub h)
      exact Modal.S212.merge_off (fun h : (q, o) ∈ K => h (Or.inl ⟨hq', rfl⟩))
    · exact Modal.S212.merge_off (fun h : (rr, q) ∈ K => h (Or.inr ⟨rfl, hsub hq⟩))
  rw [pr_congr hcongr]
  exact s231sg_pr_notConcF hc hrr hsub htb hw hD hE (hK.trans ha'.1) (hs1.trans ha'.1) ha'.1
    ha'.2

end Modal.S231
