import Maths.Random.S238Key

/-!
# S238, part 5: the shape conditions hold with conditional probability near `1`

For an event `A` on arrows inside `U = D0 ∪ E0 ∪ {r, c, b}` that uses neither the patterns of
`D0 ∪ E0` nor the arrows that the conditions N2 ask for (`s238_AOk`), and
`Core = A ∧ (every point of T is a K-point or has an arrow into D0 and into E0)`:

* `s238_pr_prod`: `P(A ∧ (∀ w ∈ S, RowOK w) ∧ C) = P(A) ρ^{|S|} P(C)`;
* `s238_pr_notK`: Chebyshev for the number of `K`-points given `Core`;
* `s238_pr_key`: given `Core` and the set `K` (with `h₀ ≤ |K| ≤ h₁`), the classes are good with
  probability near `1`: conditioning on everything but the patterns of `D0 ∪ E0 ∪ T`
  (`cond_restrict`), then `s238_pr_notConcF`;
* `s238_cond_K`: for a fixed set `Ks` of `K`-points with good classes, conditioning on `A`, the
  patterns of `D0 ∪ E0 ∪ Ks` and the rows of the points of `Ks` into `D`: the rows of the bulk
  points are independent, and N2, N3, N4 fail with small probability (`s238_pr_fail3`);
* `s238_pr_bulk`: summing over the sets `Ks` (they partition the event);
* `s238_shape_fail`: `P(Core ∧ ¬ (ConcF ∧ GoodF)) ≤ P(Core) (ε_K + ε_key + ε)`.

This is the book's "given the core, the set `E`, `Q` and `r`, the conditions (S4)–(S6) hold with
probability `1 - o(1)`", with the order of conditioning made explicit as for Theorem 234.
-/

namespace Modal.S238

open Finset Modal.Random Modal.S045 Modal.S230 Modal.S234

local notation "Dep" => Modal.Random.DependsOn

variable {n : ℕ} (D0 E0 Em XE XD : Finset (Fin n)) (r c b : Fin n)

/-- The probability of a `K`-row. -/
noncomputable def s238_kap : ℝ := (1 / 2 : ℝ) ^ (D0.card + 1)

/-- The probability of a bulk row. -/
noncomputable def s238_g : ℝ := (1 - (1 / 2 : ℝ) ^ D0.card) * (1 - (1 / 2 : ℝ) ^ E0.card)

/-- The probability of a row of `T`. -/
noncomputable def s238_rho : ℝ := s238_kap D0 + s238_g D0 E0

/-- The arrows from `v` into `D0 ∪ E0 ∪ {c}`. -/
def s238_RowBlk (v : Fin n) : Set (Fin n × Fin n) :=
  {c' | c'.1 = v ∧ c'.2 ∈ insert c (D0 ∪ E0)}

/-- The arrows from `v` into `D0 ∪ {c}`. -/
def s238_KpBlk (v : Fin n) : Set (Fin n × Fin n) := {c' | c'.1 = v ∧ c'.2 ∈ insert c D0}

/-- The coordinates of `A` are inside `U` and are not used elsewhere. -/
structure s238_AOk (SA : Set (Fin n × Fin n)) : Prop where
  sub : SA ⊆ ↑(s238_U D0 E0 r c b ×ˢ s238_U D0 E0 r c b)
  coin : ∀ c' ∈ SA, ¬ (c'.1 ∈ D0 ∪ E0 ∧ (c'.2 = r ∨ c'.2 = b))
  xe : ∀ c' ∈ SA, ¬ (c'.1 ∈ XE ∧ c'.2 ∈ E0 \ Em)
  xd : ∀ c' ∈ SA, ¬ (c'.1 ∈ XD ∧ c'.2 ∈ D0)
  hXE : XE ⊆ s238_U D0 E0 r c b
  hXD : XD ⊆ s238_U D0 E0 r c b

/-- `A` and the rows of the points of `T`. -/
def s238_Core (A : s234_St n → Prop) (x : s234_St n) : Prop :=
  A x ∧ ∀ v ∈ s238_T D0 E0 r c b, s238_RowOK D0 E0 c v x

/-- The patterns of the points of `D0 ∪ E0 ∪ T`. -/
def s238_Coins : Set (Fin n × Fin n) :=
  {c' | c'.1 ∈ D0 ∪ E0 ∪ s238_T D0 E0 r c b ∧ (c'.2 = r ∨ c'.2 = b)}

variable {D0 E0 Em XE XD r c b}

lemma s238_kap_pos : 0 < s238_kap D0 := by unfold s238_kap; positivity

lemma s238_g_nonneg : 0 ≤ s238_g D0 E0 := by
  unfold s238_g
  have h1 : (1 / 2 : ℝ) ^ D0.card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : (1 / 2 : ℝ) ^ E0.card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact mul_nonneg (by linarith) (by linarith)

lemma s238_rho_pos : 0 < s238_rho D0 E0 := by
  unfold s238_rho
  exact add_pos_of_pos_of_nonneg s238_kap_pos s238_g_nonneg

/-! ## Rows -/

lemma s238_dep_Kp (v : Fin n) : Dep (s238_Kp D0 c v) (s238_KpBlk D0 c v) := by
  intro x x' h
  unfold s238_Kp
  rw [h (v, c) ⟨rfl, mem_insert_self _ _⟩]
  exact and_congr Iff.rfl (forall₂_congr fun d hd => by
    rw [h (v, d) ⟨rfl, mem_insert_of_mem hd⟩])

lemma s238_dep_Gb (v : Fin n) :
    Dep (s238_Gb D0 E0 v) {c' : Fin n × Fin n | c'.1 = v ∧ c'.2 ∈ D0 ∪ E0} := by
  have h := (s230_dep_hit v D0).and (s230_dep_hit v E0)
  refine Modal.Random.DependsOn.mono h ?_
  rintro c' (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact ⟨h1, mem_union_left _ h2⟩
  · exact ⟨h1, mem_union_right _ h2⟩

lemma s238_KpBlk_sub (v : Fin n) : s238_KpBlk D0 c v ⊆ s238_RowBlk D0 E0 c v := by
  rintro c' ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  rcases mem_insert.1 h2 with h | h
  · rw [h]; exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_union_left _ h)

lemma s238_dep_RowOK (v : Fin n) : Dep (s238_RowOK D0 E0 c v) (s238_RowBlk D0 E0 c v) := by
  intro x x' h
  unfold s238_RowOK
  refine or_congr (s238_dep_Kp v x x' fun c' hc' => h c' (s238_KpBlk_sub v hc'))
    (s238_dep_Gb v x x' fun c' hc' => h c' ⟨hc'.1, mem_insert_of_mem hc'.2⟩)

lemma s238_pr_Kp (hcD : c ∉ D0) (v : Fin n) :
    pr (1 / 2) (s238_Kp D0 c v) = s238_kap D0 := by
  classical
  have hd2 : Dep (fun x : s234_St n => ∀ d ∈ D0, x (v, d) = false)
      {c' | c'.1 = v ∧ c'.2 ∈ D0} := fun x x' h =>
    forall₂_congr fun d hd => by rw [h (v, d) ⟨rfl, hd⟩]
  unfold s238_Kp
  rw [pr_and (s230_dep_eq ((v, c) : Fin n × Fin n) true) hd2, s230_pr_eq]
  · have e : pr (1 / 2) (fun x : s234_St n => ∀ d ∈ D0, x (v, d) = false) =
        (1 / 2 : ℝ) ^ D0.card := by
      have h := pr_allFalse (p := (1 / 2 : ℝ)) (D0.image fun d => ((v, d) : Fin n × Fin n))
      rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h
      rw [← h]
      exact pr_congr fun x => by simp
    rw [e]; unfold s238_kap; rw [pow_succ]; ring
  · rw [Set.disjoint_singleton_left]
    rintro ⟨-, h⟩
    exact hcD h

lemma s238_pr_Gb (hDE : Disjoint D0 E0) (v : Fin n) :
    pr (1 / 2) (s238_Gb D0 E0 v) = s238_g D0 E0 := by
  unfold s238_Gb
  rw [pr_and (s230_dep_hit v D0) (s230_dep_hit v E0), s230_pr_hit, s230_pr_hit]
  · rfl
  · rw [Set.disjoint_left]
    rintro c' ⟨-, h1⟩ ⟨-, h2⟩
    exact Finset.disjoint_left.1 hDE h1 h2

lemma s238_pr_RowOK (hc : s238_Cf D0 E0 r c b) (v : Fin n) :
    pr (1 / 2) (s238_RowOK D0 E0 c v) = s238_rho D0 E0 := by
  unfold s238_RowOK s238_rho
  rw [s230_pr_or_disj, s238_pr_Kp hc.hcD, s238_pr_Gb hc.hDE]
  rintro x ⟨⟨-, h1⟩, ⟨d, hd, h2⟩, -⟩
  rw [h1 d hd] at h2
  exact Bool.false_ne_true h2

/-- **The product**: `P(A ∧ (∀ w ∈ S, RowOK w) ∧ C) = P(A) ρ^{|S|} P(C)`. -/
theorem s238_pr_prod (hc : s238_Cf D0 E0 r c b) (A C : s234_St n → Prop)
    {SA : Set (Fin n × Fin n)} (hA : Dep A SA)
    (hSA : SA ⊆ ↑(s238_U D0 E0 r c b ×ˢ s238_U D0 E0 r c b)) (S : Finset (Fin n))
    (hS : S ⊆ s238_T D0 E0 r c b) (KC : Set (Fin n × Fin n)) (hC : Dep C KC)
    (h1 : ∀ c' ∈ KC, c' ∉ SA)
    (h2 : ∀ c' ∈ KC, c'.1 ∉ S ∨ c'.2 ∉ insert c (D0 ∪ E0)) :
    pr (1 / 2) (fun x => A x ∧ (∀ w ∈ S, s238_RowOK D0 E0 c w x) ∧ C x) =
      pr (1 / 2) A * s238_rho D0 E0 ^ S.card * pr (1 / 2) C := by
  have hdep : ∀ w ∈ S, Dep (s238_RowOK D0 E0 c w) (s238_RowBlk D0 E0 c w) :=
    fun w _ => s238_dep_RowOK w
  have hall := DependsOn.forall_finset S _ (fun w => s238_RowBlk D0 E0 c w) hdep
  rw [pr_and hA (hall.and hC), pr_and hall hC,
    pr_forall_finset _ _ (fun w => s238_RowBlk D0 E0 c w) hdep,
    Finset.prod_congr rfl fun w _ => s238_pr_RowOK hc w, Finset.prod_const, mul_assoc]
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
      exact s238_T_notMem_U (hS hw) (hcw ▸ (mem_product.1 (mem_coe.1 (hSA hcU))).1)
    · exact h1 c' hc2 hcU

/-- `P(Core) = P(A) ρ^{|T|}`. -/
lemma s238_pr_Core (hc : s238_Cf D0 E0 r c b) (A : s234_St n → Prop)
    {SA : Set (Fin n × Fin n)} (hA : Dep A SA)
    (hSA : SA ⊆ ↑(s238_U D0 E0 r c b ×ˢ s238_U D0 E0 r c b)) :
    pr (1 / 2) (s238_Core D0 E0 r c b A) =
      pr (1 / 2) A * s238_rho D0 E0 ^ (s238_T D0 E0 r c b).card := by
  have := s238_pr_prod hc A (fun _ => True) hA hSA (s238_T D0 E0 r c b) subset_rfl ∅
    (fun _ _ _ => Iff.rfl) (fun c' hc' => absurd hc' (Set.notMem_empty c'))
    (fun c' hc' => absurd hc' (Set.notMem_empty c'))
  rw [pr_true, mul_one] at this
  rw [← this]
  exact pr_congr fun x => by simp [s238_Core]

lemma s238_KpBlk_off {v : Fin n} (hv : v ∈ s238_T D0 E0 r c b) {SA : Set (Fin n × Fin n)}
    (hSA : SA ⊆ ↑(s238_U D0 E0 r c b ×ˢ s238_U D0 E0 r c b)) :
    ∀ c' ∈ s238_KpBlk D0 c v, c' ∉ SA := by
  rintro c' ⟨h, -⟩ hcU
  exact s238_T_notMem_U hv (h ▸ (mem_product.1 (mem_coe.1 (hSA hcU))).1)

/-- **The number of `K`-points**: Chebyshev on the event `Core`. -/
theorem s238_pr_notK (hc : s238_Cf D0 E0 r c b) (A : s234_St n → Prop)
    {SA : Set (Fin n × Fin n)} (hA : Dep A SA)
    (hSA : SA ⊆ ↑(s238_U D0 E0 r c b ×ˢ s238_U D0 E0 r c b)) {s : ℝ} (hs : 0 < s) :
    pr (1 / 2) (fun x => s238_Core D0 E0 r c b A x ∧
      s ≤ |((s238_KS D0 E0 r c b x).card : ℝ) -
        (s238_T D0 E0 r c b).card * (s238_kap D0 / s238_rho D0 E0)|) ≤
      pr (1 / 2) (s238_Core D0 E0 r c b A) *
        ((s238_T D0 E0 r c b).card * (s238_kap D0 / s238_rho D0 E0) / s ^ 2) := by
  classical
  set R := s238_T D0 E0 r c b with hR
  set ρ := s238_rho D0 E0 with hρ
  set κ := s238_kap D0 with hκ
  have hρ0 : 0 < ρ := s238_rho_pos
  have hκ0 : 0 < κ := s238_kap_pos
  have ht0 : 0 ≤ κ / ρ := by positivity
  set H := s238_Core D0 E0 r c b A with hH
  have hPH : pr (1 / 2) H = pr (1 / 2) A * ρ ^ R.card := s238_pr_Core hc A hA hSA
  have hKR : ∀ v x, s238_Kp D0 c v x → s238_RowOK D0 E0 c v x := fun v x h => Or.inl h
  have h1 : ∀ v ∈ R, pr (1 / 2) (fun x => H x ∧ s238_Kp D0 c v x) =
      κ / ρ * pr (1 / 2) H := by
    intro v hv
    have e := s238_pr_prod hc A (s238_Kp D0 c v) hA hSA (R.erase v) (erase_subset _ _)
      (s238_KpBlk D0 c v) (s238_dep_Kp v) (s238_KpBlk_off hv hSA) (fun c' hc' =>
        Or.inl fun hm => (ne_of_mem_erase hm) hc'.1)
    rw [card_erase_of_mem hv, s238_pr_Kp hc.hcD, ← hρ, ← hκ] at e
    have e2 : pr (1 / 2) (fun x => H x ∧ s238_Kp D0 c v x) =
        pr (1 / 2) (fun x => A x ∧ (∀ w ∈ R.erase v, s238_RowOK D0 E0 c w x) ∧
          s238_Kp D0 c v x) := by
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
      pr (1 / 2) (fun x => H x ∧ s238_Kp D0 c v x ∧ s238_Kp D0 c w x) =
      (κ / ρ) ^ 2 * pr (1 / 2) H := by
    intro v hv w hw hvw
    have hdisj : Disjoint (s238_KpBlk D0 c v) (s238_KpBlk D0 c w) := by
      rw [Set.disjoint_left]
      rintro c' ⟨h1, -⟩ ⟨h2, -⟩
      exact hvw (h1.symm.trans h2)
    have hCC : pr (1 / 2) (fun x => s238_Kp D0 c v x ∧ s238_Kp D0 c w x) = κ * κ := by
      rw [pr_and (s238_dep_Kp v) (s238_dep_Kp w) hdisj, s238_pr_Kp hc.hcD, s238_pr_Kp hc.hcD]
    have e := s238_pr_prod hc A (fun x => s238_Kp D0 c v x ∧ s238_Kp D0 c w x) hA hSA
      ((R.erase v).erase w) ((erase_subset _ _).trans (erase_subset _ _))
      (s238_KpBlk D0 c v ∪ s238_KpBlk D0 c w) ((s238_dep_Kp v).and (s238_dep_Kp w))
      (fun c' hc' => hc'.elim (s238_KpBlk_off hv hSA c') (s238_KpBlk_off hw hSA c'))
      (fun c' hc' => by
        rcases hc' with ⟨h, -⟩ | ⟨h, -⟩
        · exact Or.inl fun hm => (ne_of_mem_erase (mem_of_mem_erase hm)) h
        · exact Or.inl fun hm => (ne_of_mem_erase hm) h)
    have hw' : w ∈ R.erase v := mem_erase.2 ⟨hvw.symm, hw⟩
    rw [card_erase_of_mem hw', card_erase_of_mem hv, hCC, ← hρ] at e
    have e2 : pr (1 / 2) (fun x => H x ∧ s238_Kp D0 c v x ∧ s238_Kp D0 c w x) =
        pr (1 / 2) (fun x => A x ∧ (∀ u ∈ (R.erase v).erase w, s238_RowOK D0 E0 c u x) ∧
          s238_Kp D0 c v x ∧ s238_Kp D0 c w x) := by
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
  have hch := Modal.S207.s207_cheb R H (fun v x => s238_Kp D0 c v x) ht0 h1 h2 hs
  refine le_trans (le_of_eq (pr_congr fun x => ?_)) hch
  unfold s238_KS
  exact Iff.of_eq (by congr!)

/-! ## The classes, given the set `K` -/

lemma s238_cls_congr' {Ks : Finset (Fin n)} {x x' : s234_St n}
    (h : ∀ q ∈ D0 ∪ E0 ∪ Ks, s230_pat r b x q = s230_pat r b x' q) :
    s238_cls D0 E0 r c b Ks x = s238_cls D0 E0 r c b Ks x' := by
  funext u
  unfold s238_cls
  split_ifs with h1 h2 h3 h4 h5 h6
  · rfl
  · rfl
  · rfl
  · rw [h u (by simp [h4])]
  · rw [h u (by simp [h5])]
  · rw [h u (by simp [h6])]
  · rfl

lemma s238_ConcF_congr {Ks : Finset (Fin n)} {x x' : s234_St n}
    (h : ∀ q ∈ D0 ∪ E0 ∪ Ks, s230_pat r b x q = s230_pat r b x' q) (smin h1 s0 s1 : ℕ) :
    s238_ConcF D0 E0 Em r c b smin h1 s0 s1 Ks x ↔
      s238_ConcF D0 E0 Em r c b smin h1 s0 s1 Ks x' := by
  unfold s238_ConcF
  rw [s238_cls_congr' h]
  have e1 : ∀ i, ((E0 \ Em).filter fun e => s230_pat r b x e = i) =
      (E0 \ Em).filter fun e => s230_pat r b x' e = i := fun i =>
    filter_congr fun e he => by rw [h e (by simp [(mem_sdiff.1 he).1])]
  have e2 : ∀ i, (D0.filter fun e => s230_pat r b x e = i) =
      D0.filter fun e => s230_pat r b x' e = i := fun i =>
    filter_congr fun e he => by rw [h e (by simp [he])]
  have e3 : ∀ i, (Ks.filter fun e => s230_pat r b x e = i) =
      Ks.filter fun e => s230_pat r b x' e = i := fun i =>
    filter_congr fun e he => by rw [h e (by simp [he])]
  simp only [e1, e2, e3]

lemma s238_KpBlk_notCoin (hc : s238_Cf D0 E0 r c b) (v : Fin n) :
    s238_KpBlk D0 c v ⊆ (s238_Coins D0 E0 r c b)ᶜ := by
  rintro c' ⟨-, h2⟩ ⟨-, h3⟩
  rcases mem_insert.1 h2 with h | h
  · rcases h3 with h3 | h3
    · exact hc.hrc (h3.symm.trans h)
    · exact hc.hcb (h.symm.trans h3)
  · rcases h3 with h3 | h3
    · exact hc.hrD (h3 ▸ h)
    · exact hc.hbD (h3 ▸ h)

lemma s238_RowBlk_notCoin (hc : s238_Cf D0 E0 r c b) (v : Fin n) :
    s238_RowBlk D0 E0 c v ⊆ (s238_Coins D0 E0 r c b)ᶜ := by
  rintro c' ⟨-, h2⟩ ⟨-, h3⟩
  rcases mem_insert.1 h2 with h | h
  · rcases h3 with h3 | h3
    · exact hc.hrc (h3.symm.trans h)
    · exact hc.hcb (h.symm.trans h3)
  · rcases mem_union.1 h with h | h
    · rcases h3 with h3 | h3
      · exact hc.hrD (h3 ▸ h)
      · exact hc.hbD (h3 ▸ h)
    · rcases h3 with h3 | h3
      · exact hc.hrE (h3 ▸ h)
      · exact hc.hbE (h3 ▸ h)

lemma s238_KS_congr (hc : s238_Cf D0 E0 r c b) {x x' : s234_St n}
    (h : ∀ c' ∈ (s238_Coins D0 E0 r c b)ᶜ, x c' = x' c') :
    s238_KS D0 E0 r c b x = s238_KS D0 E0 r c b x' := by
  unfold s238_KS
  refine filter_congr fun v _ => ?_
  exact s238_dep_Kp v x x' fun c' hc' => h c' (s238_KpBlk_notCoin hc v hc')

/-- **The classes are good**, given `Core` and the number of `K`-points. -/
theorem s238_pr_key (hc : s238_Cf D0 E0 r c b) (A : s234_St n → Prop)
    {SA : Set (Fin n × Fin n)} (hA : Dep A SA) (hok : s238_AOk D0 E0 Em XE XD r c b SA)
    {w smin h0 h1 s0 s1 : ℕ} (hw : 0 < w) (hD : 16 * w ^ 2 ≤ D0.card)
    (hE : 16 * w ^ 2 ≤ (E0 \ Em).card) (hK : 16 * w ^ 2 ≤ h0) (hs1 : s1 ≤ h0)
    (hs0 : 3 ≤ s0) (hsmin : 1 ≤ smin) :
    pr (1 / 2) (fun x => s238_Core D0 E0 r c b A x ∧
      (h0 ≤ (s238_KS D0 E0 r c b x).card ∧ (s238_KS D0 E0 r c b x).card ≤ h1) ∧
      ¬ s238_ConcF D0 E0 Em r c b smin h1 s0 s1 (s238_KS D0 E0 r c b x) x) ≤
      pr (1 / 2) (s238_Core D0 E0 r c b A) *
        ((12 * (smin : ℝ) + 32768 * ((s1 - s0 : ℕ) : ℝ)) * (2 / w)) := by
  classical
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  set K := (s238_Coins D0 E0 r c b)ᶜ with hK'
  have hSAK : SA ⊆ K := by
    rintro c' hc' ⟨h1, h2⟩
    rcases mem_union.1 h1 with h | h
    · exact hok.coin c' hc' ⟨h, h2⟩
    · exact s238_T_notMem_U h (mem_product.1 (mem_coe.1 (hok.sub hc'))).1
  have hH : Dep (s238_Core D0 E0 r c b A) K := by
    refine (hA.and (DependsOn.forall_finset (s238_T D0 E0 r c b) _
      (fun w => s238_RowBlk D0 E0 c w) fun w _ => s238_dep_RowOK w)).mono ?_
    rintro c' (hc' | hc')
    · exact hSAK hc'
    · simp only [Set.mem_iUnion] at hc'
      obtain ⟨w, -, hcw⟩ := hc'
      exact s238_RowBlk_notCoin hc w hcw
  have hG : Dep (fun x : s234_St n => h0 ≤ (s238_KS D0 E0 r c b x).card ∧
      (s238_KS D0 E0 r c b x).card ≤ h1) K := fun x x' h => by
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [s238_KS_congr hc h]
  refine Modal.S212.cond_restrict K _ _ _ hH hG (by positivity) fun a' ha' => ?_
  set Ks := s238_KS D0 E0 r c b a' with hKs
  have hsub : Ks ⊆ s238_T D0 E0 r c b := s238_KS_sub
  have hcongr : ∀ x : s234_St n,
      (¬ s238_ConcF D0 E0 Em r c b smin h1 s0 s1
        (s238_KS D0 E0 r c b (Modal.S212.merge K a' x)) (Modal.S212.merge K a' x)) ↔
      ¬ s238_ConcF D0 E0 Em r c b smin h1 s0 s1 Ks x := by
    intro x
    have e1 : s238_KS D0 E0 r c b (Modal.S212.merge K a' x) = Ks :=
      s238_KS_congr hc fun c' hc' => Modal.S212.merge_on hc'
    rw [e1]
    refine not_congr (s238_ConcF_congr (fun q hq => ?_) _ _ _ _)
    have hq' : q ∈ D0 ∪ E0 ∪ s238_T D0 E0 r c b := by
      rcases mem_union.1 hq with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (hsub h)
    unfold s230_pat
    rw [Modal.S212.merge_off (fun h : (q, r) ∈ K => h ⟨hq', Or.inl rfl⟩),
      Modal.S212.merge_off (fun h : (q, b) ∈ K => h ⟨hq', Or.inr rfl⟩)]
  rw [pr_congr hcongr]
  exact s238_pr_notConcF hc hsub hw hD hE (hK.trans ha'.1) ha'.2 (hs1.trans ha'.1) hs0 hsmin

/-! ## The bulk, for a fixed set of `K`-points -/

/-- For classes `π` whose `D`-classes are `D0` and whose `E`-classes are `E0`: a label is
admissible iff the point has an arrow into `D0` and one into `E0`. -/
lemma s238_Gd_iff' {Q : Finset (Fin n)} {π : Fin n → s238_C}
    (hD : ∀ q ∈ Q, (∃ i, π q = .d i) ↔ q ∈ D0) (hDQ : D0 ⊆ Q)
    (hE : ∀ q ∈ Q, (∃ i, π q = .e i) ↔ q ∈ E0) (hEQ : E0 ⊆ Q) (v : Fin n) (x : s234_St n) :
    s238_Gd Q π v x ↔ s238_Gb D0 E0 v x := by
  unfold s238_Gd s238_admL s238_Gb
  refine and_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨i, hi⟩
    obtain ⟨d, hd, hcl, hx⟩ := s234_miss_false.1 hi
    exact ⟨d, (hD d hd).1 ⟨i, hcl⟩, hx⟩
  · rintro ⟨d, hd, hx⟩
    obtain ⟨i, hi⟩ := (hD d (hDQ hd)).2 hd
    exact ⟨i, s234_miss_false.2 ⟨d, hDQ hd, hi, hx⟩⟩
  · rintro ⟨i, hi⟩
    obtain ⟨d, hd, hcl, hx⟩ := s234_miss_false.1 hi
    exact ⟨d, (hE d hd).1 ⟨i, hcl⟩, hx⟩
  · rintro ⟨d, hd, hx⟩
    obtain ⟨i, hi⟩ := (hE d (hEQ hd)).2 hd
    exact ⟨i, s234_miss_false.2 ⟨d, hEQ hd, hi, hx⟩⟩

/-- A union bound over the points of `X` and the four classes of one kind. -/
lemma s238_pr_union2 (X : Finset (Fin n)) (P : Fin n → Bool × Bool → s234_St n → Prop) {ε : ℝ}
    (h : ∀ u ∈ X, ∀ i, pr (1 / 2) (P u i) ≤ ε) :
    pr (1 / 2) (fun x => ∃ u ∈ X, ∃ i ∈ (univ : Finset (Bool × Bool)), P u i x) ≤
      4 * (X.card : ℝ) * ε := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  refine (pr_exists_le hp hp1 _ _).trans ?_
  refine (Finset.sum_le_sum fun u hu => (pr_exists_le hp hp1 _ _).trans
    (Finset.sum_le_sum fun i _ => h u hu i)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have : ((univ : Finset (Bool × Bool)).card : ℝ) = 4 := by simp [Finset.card_univ]
  rw [this]; ring

/-- **The arrows into the classes of `E0`, `D0` and `K`**, for fixed classes. -/
theorem s238_pr_notN2f (Ks : Finset (Fin n)) (π : Fin n → s238_C) {smin : ℕ}
    (hE : ∀ i, smin ≤ ((E0 \ Em).filter fun e => π e = .e i).card)
    (hD : ∀ i, smin ≤ (D0.filter fun e => π e = .d i).card)
    (hK : ∀ i, smin ≤ (Ks.filter fun e => π e = .k i).card) :
    pr (1 / 2) (fun x : s234_St n => ¬ s238_N2f D0 E0 Em XE XD r c b Ks π x) ≤
      (4 * ((XE ∪ Ks).card : ℝ) + 4 * (XD.card : ℝ) +
        4 * ((s238_U D0 E0 r c b ∪ Ks).card : ℝ)) * (1 / 2 : ℝ) ^ smin := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hsplit : ∀ x : s234_St n, ¬ s238_N2f D0 E0 Em XE XD r c b Ks π x →
      (∃ u ∈ XE ∪ Ks, ∃ i ∈ (univ : Finset (Bool × Bool)),
        ¬ ∃ e ∈ E0 \ Em, π e = .e i ∧ x (u, e) = true) ∨
      (∃ u ∈ XD, ∃ i ∈ (univ : Finset (Bool × Bool)),
        ¬ ∃ e ∈ D0, π e = .d i ∧ x (u, e) = true) ∨
      (∃ u ∈ s238_U D0 E0 r c b ∪ Ks, ∃ i ∈ (univ : Finset (Bool × Bool)),
        ¬ ∃ e ∈ Ks, π e = .k i ∧ x (u, e) = true) := by
    intro x hx
    by_contra hno
    push Not at hno
    obtain ⟨h1, h2, h3⟩ := hno
    exact hx ⟨fun u hu i => h1 u hu i (mem_univ _), fun u hu i => h2 u hu i (mem_univ _),
      fun u hu i => h3 u hu i (mem_univ _)⟩
  refine (pr_mono hp hp1 hsplit).trans ((pr_or_le hp hp1 _ _).trans ?_)
  have h1 := s238_pr_union2 (XE ∪ Ks)
    (fun u i (x : s234_St n) => ¬ ∃ e ∈ E0 \ Em, π e = .e i ∧ x (u, e) = true)
    (fun u _ i => s238_pr_miss (E0 \ Em) π u (.e i) (hE i))
  have h2 := s238_pr_union2 XD
    (fun u i (x : s234_St n) => ¬ ∃ e ∈ D0, π e = .d i ∧ x (u, e) = true)
    (fun u _ i => s238_pr_miss D0 π u (.d i) (hD i))
  have h3 := s238_pr_union2 (s238_U D0 E0 r c b ∪ Ks)
    (fun u i (x : s234_St n) => ¬ ∃ e ∈ Ks, π e = .k i ∧ x (u, e) = true)
    (fun u _ i => s238_pr_miss Ks π u (.k i) (hK i))
  refine (add_le_add h1 ((pr_or_le hp hp1 _ _).trans (add_le_add h2 h3))).trans (le_of_eq ?_)
  ring

variable (D0 E0 r c b) in
/-- The coordinates conditioned on, for a set `Ks` of `K`-points: those of `A`, the patterns of
`D0 ∪ E0 ∪ Ks` and the arrows from `Ks` into `D`. -/
def s238_Kc (SA : Set (Fin n × Fin n)) (Ks : Finset (Fin n)) : Set (Fin n × Fin n) :=
  {c' | c' ∈ SA ∨ (c'.1 ∈ D0 ∪ E0 ∪ Ks ∧ (c'.2 = r ∨ c'.2 = b)) ∨
    (c'.1 ∈ Ks ∧ c'.2 ∈ insert c D0)}

section off

variable {SA : Set (Fin n × Fin n)} {Ks : Finset (Fin n)}
  (hok : s238_AOk D0 E0 Em XE XD r c b SA) (hKs : Ks ⊆ s238_T D0 E0 r c b)
include hok hKs

omit hKs in
/-- An arrow into a point of `T` is not conditioned on. -/
lemma s238_off_col {u v : Fin n} (hv : v ∈ s238_T D0 E0 r c b) :
    (u, v) ∉ s238_Kc D0 E0 r c b SA Ks := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := s238_mem_T.1 hv
  rintro (h | ⟨-, h | h⟩ | ⟨-, h⟩)
  · exact s238_T_notMem_U hv (mem_product.1 (mem_coe.1 (hok.sub h))).2
  · exact h3 h
  · exact h5 h
  · rcases mem_insert.1 h with h | h
    · exact h4 h
    · exact h1 h

omit hKs in
/-- An arrow from a bulk point is not conditioned on. -/
lemma s238_off_row {v w : Fin n} (hv : v ∈ s238_B D0 E0 r c b Ks) :
    (v, w) ∉ s238_Kc D0 E0 r c b SA Ks := by
  obtain ⟨hT, hK⟩ := s238_mem_B.1 hv
  obtain ⟨h1, h2, -, -, -⟩ := s238_mem_T.1 hT
  rintro (h | ⟨h, -⟩ | ⟨h, -⟩)
  · exact s238_T_notMem_U hT (mem_product.1 (mem_coe.1 (hok.sub h))).1
  · rcases mem_union.1 h with h | h
    · rcases mem_union.1 h with h | h
      · exact h1 h
      · exact h2 h
    · exact hK h
  · exact hK h

/-- An arrow from a `K`-point into `E0` is not conditioned on. -/
lemma s238_off_KE (hc : s238_Cf D0 E0 r c b) {u e : Fin n} (hu : u ∈ Ks) (he : e ∈ E0) :
    (u, e) ∉ s238_Kc D0 E0 r c b SA Ks := by
  rintro (h | ⟨-, h | h⟩ | ⟨-, h⟩)
  · exact s238_T_notMem_U (hKs hu) (mem_product.1 (mem_coe.1 (hok.sub h))).1
  · exact hc.hrE (h ▸ he)
  · exact hc.hbE (h ▸ he)
  · rcases mem_insert.1 h with h | h
    · exact hc.hcE (h ▸ he)
    · exact Finset.disjoint_left.1 hc.hDE h he

/-- An arrow from `XE` into `E0 \ Em` is not conditioned on. -/
lemma s238_off_XE (hc : s238_Cf D0 E0 r c b) {u e : Fin n} (hu : u ∈ XE) (he : e ∈ E0 \ Em) :
    (u, e) ∉ s238_Kc D0 E0 r c b SA Ks := by
  have he' := (mem_sdiff.1 he).1
  rintro (h | ⟨-, h | h⟩ | ⟨h, -⟩)
  · exact hok.xe _ h ⟨hu, he⟩
  · exact hc.hrE (h ▸ he')
  · exact hc.hbE (h ▸ he')
  · exact s238_T_notMem_U (hKs h) (hok.hXE hu)

/-- An arrow from `XD` into `D0` is not conditioned on. -/
lemma s238_off_XD (hc : s238_Cf D0 E0 r c b) {u d : Fin n} (hu : u ∈ XD) (hd : d ∈ D0) :
    (u, d) ∉ s238_Kc D0 E0 r c b SA Ks := by
  rintro (h | ⟨-, h | h⟩ | ⟨h, -⟩)
  · exact hok.xd _ h ⟨hu, hd⟩
  · exact hc.hrD (h ▸ hd)
  · exact hc.hbD (h ▸ hd)
  · exact s238_T_notMem_U (hKs h) (hok.hXD hu)

end off

lemma s238_g_ge (hD2 : 2 ≤ D0.card) (hE2 : 2 ≤ E0.card) : 1 / 2 ≤ s238_g D0 E0 := by
  unfold s238_g
  have h1 : (1 / 2 : ℝ) ^ D0.card ≤ (1 / 2) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hD2
  have h2 : (1 / 2 : ℝ) ^ E0.card ≤ (1 / 2) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hE2
  nlinarith

/-- **Conditioning for a fixed set of `K`-points**: given `A`, the patterns and the rows of the
points of `Ks` into `D`, the bulk fails with small probability. -/
theorem s238_cond_K (hc : s238_Cf D0 E0 r c b) (A : s234_St n → Prop)
    {SA : Set (Fin n × Fin n)} (hA : Dep A SA) (hok : s238_AOk D0 E0 Em XE XD r c b SA)
    {Ks : Finset (Fin n)} (hKs : Ks ⊆ s238_T D0 E0 r c b) {smin h1 s0 s1 : ℕ}
    (hD2 : 2 ≤ D0.card) (hE2 : 2 ≤ E0.card) :
    pr (1 / 2) (fun x => (A x ∧ ∀ v ∈ Ks, s238_Kp D0 c v x) ∧
      s238_ConcF D0 E0 Em r c b smin h1 s0 s1 Ks x ∧
      ((∀ v ∈ s238_B D0 E0 r c b Ks, s238_Gb D0 E0 v x) ∧
        ¬ s238_GoodF D0 E0 Em XE XD r c b s0 Ks x)) ≤
      pr (1 / 2) (fun x => A x ∧ ∀ v ∈ Ks, s238_Kp D0 c v x) *
        (s238_g D0 E0 ^ (s238_B D0 E0 r c b Ks).card *
          ((4 * ((XE ∪ Ks).card : ℝ) + 4 * (XD.card : ℝ) +
            4 * ((s238_U D0 E0 r c b ∪ Ks).card : ℝ)) * (1 / 2 : ℝ) ^ smin) +
          s238_eps3 n (s238_B D0 E0 r c b Ks).card s0 s1 (s238_g D0 E0)) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set Kc := s238_Kc D0 E0 r c b SA Ks with hKc
  set Q := s238_Q D0 E0 r c b Ks with hQ
  set B := s238_B D0 E0 r c b Ks with hB
  have hg1 := s238_g_ge hD2 hE2
  have hg0 : 0 ≤ s238_g D0 E0 := s238_g_nonneg
  have hH : Dep (fun x => A x ∧ ∀ v ∈ Ks, s238_Kp D0 c v x) Kc := by
    refine (hA.and (DependsOn.forall_finset Ks _ (fun v => s238_KpBlk D0 c v)
      fun v _ => s238_dep_Kp v)).mono ?_
    rintro c' (hc' | hc')
    · exact Or.inl hc'
    · simp only [Set.mem_iUnion] at hc'
      obtain ⟨v, hv, hcv, hcD⟩ := hc'
      exact Or.inr (Or.inr ⟨hcv ▸ hv, hcD⟩)
  have hG : Dep (s238_ConcF D0 E0 Em r c b smin h1 s0 s1 Ks) Kc := fun x x' h =>
    s238_ConcF_congr (fun q hq => by
      unfold s230_pat
      rw [h (q, r) (Or.inr (Or.inl ⟨hq, Or.inl rfl⟩)),
        h (q, b) (Or.inr (Or.inl ⟨hq, Or.inr rfl⟩))]) _ _ _ _
  have hε0 : 0 ≤ s238_g D0 E0 ^ B.card * ((4 * ((XE ∪ Ks).card : ℝ) + 4 * (XD.card : ℝ) +
      4 * ((s238_U D0 E0 r c b ∪ Ks).card : ℝ)) * (1 / 2 : ℝ) ^ smin) +
      s238_eps3 n B.card s0 s1 (s238_g D0 E0) :=
    add_nonneg (by positivity) (s238_eps3_nonneg hg1 _ _ _ _)
  refine Modal.S212.cond_restrict Kc _ _ _ hH hG hε0 fun a' ha' => ?_
  -- the fixed classes
  set π := s238_cls D0 E0 r c b Ks a' with hπ
  obtain ⟨hsE, hsD, hsK, -, hKG⟩ := ha'
  have hoff : ∀ x : s234_St n, ∀ c', c' ∉ Kc → Modal.S212.merge Kc a' x c' = x c' :=
    fun x c' hc' => Modal.S212.merge_off hc'
  have hBT : ∀ {v}, v ∈ B → v ∈ s238_T D0 E0 r c b := fun h => (s238_mem_B.1 h).1
  have hcls : ∀ x : s234_St n, s238_cls D0 E0 r c b Ks (Modal.S212.merge Kc a' x) = π :=
    fun x => s238_cls_congr' fun q hq => by
      unfold s230_pat
      rw [Modal.S212.merge_on (show (q, r) ∈ Kc from Or.inr (Or.inl ⟨hq, Or.inl rfl⟩)),
        Modal.S212.merge_on (show (q, b) ∈ Kc from Or.inr (Or.inl ⟨hq, Or.inr rfl⟩))]
  have hGb : ∀ x : s234_St n, ∀ v ∈ B,
      (s238_Gb D0 E0 v (Modal.S212.merge Kc a' x) ↔ s238_Gb D0 E0 v x) := by
    intro x v hv
    unfold s238_Gb
    refine and_congr (exists_congr fun d => and_congr Iff.rfl ?_)
      (exists_congr fun d => and_congr Iff.rfl ?_)
    · rw [hoff x _ (s238_off_row hok hv)]
    · rw [hoff x _ (s238_off_row hok hv)]
  have hmiss : ∀ x : s234_St n, ∀ v ∈ B,
      s234_miss Q π (Modal.S212.merge Kc a' x) v = s234_miss Q π x v := fun x v hv =>
    s234_miss_congr (fun _ _ => rfl) fun d _ => hoff x _ (s238_off_row hok hv)
  have hN2 : ∀ x : s234_St n,
      (s238_N2f D0 E0 Em XE XD r c b Ks π (Modal.S212.merge Kc a' x) ↔
        s238_N2f D0 E0 Em XE XD r c b Ks π x) := by
    intro x
    unfold s238_N2f
    refine and_congr (forall₂_congr fun u hu => forall_congr' fun i => exists_congr fun e =>
      and_congr_right fun he => and_congr_right fun _ => ?_)
      (and_congr (forall₂_congr fun u hu => forall_congr' fun i => exists_congr fun e =>
      and_congr_right fun he => and_congr_right fun _ => ?_)
      (forall₂_congr fun u hu => forall_congr' fun i => exists_congr fun e =>
      and_congr_right fun he => and_congr_right fun _ => ?_))
    · rcases mem_union.1 hu with h | h
      · rw [hoff x _ (s238_off_XE hok hKs hc h he)]
      · rw [hoff x _ (s238_off_KE hok hKs hc h (mem_sdiff.1 he).1)]
    · rw [hoff x _ (s238_off_XD hok hKs hc hu he)]
    · rw [hoff x _ (s238_off_col hok (hKs he))]
  have hN3 : ∀ x : s234_St n, (s238_N3 Q B π s0 (Modal.S212.merge Kc a' x) ↔
      s238_N3 Q B π s0 x) := by
    intro x
    unfold s238_N3
    exact forall₂_congr fun v hv => by rw [hmiss x v hv]
  have hN4 : ∀ x : s234_St n, (s238_N4 Q B π s0 (Modal.S212.merge Kc a' x) ↔
      s238_N4 Q B π s0 x) := by
    intro x
    unfold s238_N4
    refine forall_congr' fun M => forall₂_congr fun _ _ => forall_congr' fun u =>
      exists_congr fun v => and_congr_right fun hv => ?_
    rw [hmiss x v hv, hoff x _ (s238_off_col hok (hBT hv))]
  have hcongr : ∀ x : s234_St n,
      ((∀ v ∈ B, s238_Gb D0 E0 v (Modal.S212.merge Kc a' x)) ∧
        ¬ s238_GoodF D0 E0 Em XE XD r c b s0 Ks (Modal.S212.merge Kc a' x)) ↔
      ((∀ v ∈ B, s238_Gb D0 E0 v x) ∧
        ¬ (s238_N2f D0 E0 Em XE XD r c b Ks π x ∧ s238_N3 Q B π s0 x ∧
          s238_N4 Q B π s0 x)) := by
    intro x
    unfold s238_GoodF
    rw [hcls, hN2, hN3, hN4]
    exact and_congr (forall₂_congr fun v hv => hGb x v hv) Iff.rfl
  rw [pr_congr hcongr]
  -- admissible labels and rows
  have hπD : ∀ q ∈ Q, (∃ i, π q = .d i) ↔ q ∈ D0 := fun q hq =>
    ⟨fun ⟨i, hi⟩ => (s238_of_cls_D hc hKs hq hi).1, fun h => ⟨_, s238_cls_D hc h⟩⟩
  have hπE : ∀ q ∈ Q, (∃ i, π q = .e i) ↔ q ∈ E0 := fun q hq =>
    ⟨fun ⟨i, hi⟩ => (s238_of_cls_E hc hKs hq hi).1, fun h => ⟨_, s238_cls_E hc h⟩⟩
  have hDQ : D0 ⊆ Q := fun u hu => s238_mem_Q.2 (Or.inl hu)
  have hEQ : E0 ⊆ Q := fun u hu => s238_mem_Q.2 (Or.inr (Or.inl hu))
  have hGd : ∀ v (x : s234_St n), s238_Gd Q π v x ↔ s238_Gb D0 E0 v x :=
    s238_Gd_iff' hπD hDQ hπE hEQ
  have hgv : ∀ v ∈ B, pr (1 / 2) (s238_Gd Q π v) = s238_g D0 E0 := fun v _ => by
    rw [pr_congr (hGd v), s238_pr_Gb hc.hDE]
  have hGball : ∀ x : s234_St n, (∀ v ∈ B, s238_Gb D0 E0 v x) ↔ ∀ v ∈ B, s238_Gd Q π v x :=
    fun x => forall₂_congr fun v _ => (hGd v x).symm
  -- split
  have hsplit : ∀ x : s234_St n, ((∀ v ∈ B, s238_Gb D0 E0 v x) ∧
      ¬ (s238_N2f D0 E0 Em XE XD r c b Ks π x ∧ s238_N3 Q B π s0 x ∧
        s238_N4 Q B π s0 x)) →
      ((∀ v ∈ B, s238_Gb D0 E0 v x) ∧ ¬ s238_N2f D0 E0 Em XE XD r c b Ks π x) ∨
      ((∀ v ∈ B, s238_Gd Q π v x) ∧ ¬ (s238_N3 Q B π s0 x ∧ s238_N4 Q B π s0 x)) := by
    rintro x ⟨hGx, hno⟩
    by_cases h2 : s238_N2f D0 E0 Em XE XD r c b Ks π x
    · exact Or.inr ⟨(hGball x).1 hGx, fun h => hno ⟨h2, h⟩⟩
    · exact Or.inl ⟨hGx, h2⟩
  refine (pr_mono hp hp1 hsplit).trans ((pr_or_le hp hp1 _ _).trans (add_le_add ?_
    (s238_pr_fail3 s238_B_disj hgv hg1 hKG)))
  -- the rows of the bulk are independent of the arrows from `Q`
  have hdepG : ∀ v ∈ B, Dep (s238_Gb D0 E0 v)
      {c' : Fin n × Fin n | c'.1 = v ∧ c'.2 ∈ D0 ∪ E0} := fun v _ => s238_dep_Gb v
  have hdepN : Dep (fun x : s234_St n => ¬ s238_N2f D0 E0 Em XE XD r c b Ks π x)
      {c' : Fin n × Fin n | c'.1 ∈ Q} := by
    intro x x' hx
    unfold s238_N2f
    refine not_congr (and_congr (forall₂_congr fun u hu => forall_congr' fun i =>
      exists_congr fun e => ?_) (and_congr (forall₂_congr fun u hu => forall_congr' fun i =>
      exists_congr fun e => ?_) (forall₂_congr fun u hu => forall_congr' fun i =>
      exists_congr fun e => ?_)))
    · have huQ : u ∈ Q := by
        rcases mem_union.1 hu with h | h
        · exact mem_union_left _ (hok.hXE h)
        · exact mem_union_right _ h
      rw [hx (u, e) huQ]
    · rw [hx (u, e) (mem_union_left _ (hok.hXD hu))]
    · rw [hx (u, e) hu]
  have hmin : ∀ (P : Finset (Fin n)) (g : Bool × Bool → s238_C),
      (∀ u ∈ P, π u = g (s230_pat r b a' u)) → ∀ i,
      smin ≤ (P.filter fun e => s230_pat r b a' e = i).card →
      smin ≤ (P.filter fun e => π e = g i).card := by
    intro P g hcl i h
    refine h.trans (card_le_card fun e he => ?_)
    obtain ⟨heP, hi⟩ := mem_filter.1 he
    exact mem_filter.2 ⟨heP, by rw [hcl e heP, hi]⟩
  rw [pr_and (DependsOn.forall_finset B _
    (fun v => {c' : Fin n × Fin n | c'.1 = v ∧ c'.2 ∈ D0 ∪ E0}) hdepG) hdepN,
    pr_forall_finset _ _ (fun v => {c' : Fin n × Fin n | c'.1 = v ∧ c'.2 ∈ D0 ∪ E0}) hdepG,
    Finset.prod_congr rfl fun v _ => s238_pr_Gb hc.hDE v, Finset.prod_const]
  · refine mul_le_mul_of_nonneg_left (s238_pr_notN2f Ks π
      (fun i => hmin (E0 \ Em) .e (fun u hu => s238_cls_E hc (mem_sdiff.1 hu).1) i (hsE i))
      (fun i => hmin D0 .d (fun u hu => s238_cls_D hc hu) i (hsD i))
      (fun i => hmin Ks .k (fun u hu => s238_cls_K hKs hu) i (hsK i))) (pow_nonneg hg0 _)
  · intro v _ v' _ hvv'
    rw [Set.disjoint_left]
    rintro c' ⟨h1, -⟩ ⟨h2, -⟩
    exact hvv' (h1.symm.trans h2)
  · rw [Set.disjoint_left]
    intro c' hc1 hc2
    simp only [Set.mem_iUnion] at hc1
    obtain ⟨v, hv, hcv, -⟩ := hc1
    have hc2' : c'.1 ∈ Q := hc2
    rw [hcv] at hc2'
    exact Finset.disjoint_left.1 s238_B_disj hv hc2'

/-! ## Summing over the sets of `K`-points -/

/-- **The set `K` and the rows**: a product description of `KS x = Ks ∧ rows`. -/
lemma s238_ks_iff {Ks : Finset (Fin n)} {x : s234_St n} :
    (s238_KS D0 E0 r c b x = Ks ∧ ∀ v ∈ s238_T D0 E0 r c b, s238_RowOK D0 E0 c v x) ↔
    (Ks ⊆ s238_T D0 E0 r c b ∧ (∀ v ∈ Ks, s238_Kp D0 c v x) ∧
      ∀ v ∈ s238_B D0 E0 r c b Ks, s238_Gb D0 E0 v x) := by
  constructor
  · rintro ⟨rfl, hrow⟩
    refine ⟨s238_KS_sub, fun v hv => (s238_mem_KS.1 hv).2, fun v hv => ?_⟩
    obtain ⟨hT, hK⟩ := s238_mem_B.1 hv
    rcases hrow v hT with h | h
    · exact absurd (s238_mem_KS.2 ⟨hT, h⟩) hK
    · exact h
  · rintro ⟨hsub, hK, hG⟩
    refine ⟨?_, fun v hv => ?_⟩
    · ext v
      rw [s238_mem_KS]
      constructor
      · rintro ⟨hT, hKp⟩
        by_contra hv
        obtain ⟨⟨d, hd, hx⟩, -⟩ := hG v (s238_mem_B.2 ⟨hT, hv⟩)
        rw [hKp.2 d hd] at hx
        exact Bool.false_ne_true hx
      · exact fun hv => ⟨hsub hv, hK v hv⟩
    · by_cases hvK : v ∈ Ks
      · exact Or.inl (hK v hvK)
      · exact Or.inr (hG v (s238_mem_B.2 ⟨hv, hvK⟩))

/-- **The bulk conditions fail with small conditional probability**, summed over the sets of
`K`-points. -/
theorem s238_pr_bulk (hc : s238_Cf D0 E0 r c b) (A : s234_St n → Prop)
    {SA : Set (Fin n × Fin n)} (hA : Dep A SA) (hok : s238_AOk D0 E0 Em XE XD r c b SA)
    {smin h1 s0 s1 : ℕ} (hD2 : 2 ≤ D0.card) (hE2 : 2 ≤ E0.card) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ bb kk : ℕ, bb + kk = (s238_T D0 E0 r c b).card → kk ≤ h1 →
      s238_g D0 E0 ^ bb * ((4 * ((XE.card : ℝ) + kk) + 4 * (XD.card : ℝ) +
        4 * (((s238_U D0 E0 r c b).card : ℝ) + kk)) * (1 / 2 : ℝ) ^ smin) +
        s238_eps3 n bb s0 s1 (s238_g D0 E0) ≤ s238_g D0 E0 ^ bb * ε) :
    pr (1 / 2) (fun x => s238_Core D0 E0 r c b A x ∧
      (s238_ConcF D0 E0 Em r c b smin h1 s0 s1 (s238_KS D0 E0 r c b x) x ∧
        ¬ s238_GoodF D0 E0 Em XE XD r c b s0 (s238_KS D0 E0 r c b x) x)) ≤
      pr (1 / 2) (s238_Core D0 E0 r c b A) * ε := by
  classical
  have hg0 : 0 ≤ s238_g D0 E0 := s238_g_nonneg
  refine s234b_sum_cond (s238_KS D0 E0 r c b) (s238_Core D0 E0 r c b A)
    (fun Ks x => s238_ConcF D0 E0 Em r c b smin h1 s0 s1 Ks x ∧
      ¬ s238_GoodF D0 E0 Em XE XD r c b s0 Ks x) fun Ks => ?_
  by_cases hgood : Ks ⊆ s238_T D0 E0 r c b ∧ Ks.card ≤ h1
  · obtain ⟨hKs, hK1⟩ := hgood
    set B := s238_B D0 E0 r c b Ks with hB
    have e1 : ∀ x : s234_St n, (s238_KS D0 E0 r c b x = Ks ∧ s238_Core D0 E0 r c b A x) ↔
        ((A x ∧ ∀ v ∈ Ks, s238_Kp D0 c v x) ∧ ∀ v ∈ B, s238_Gb D0 E0 v x) := by
      intro x
      have := s238_ks_iff (D0 := D0) (E0 := E0) (r := r) (c := c) (b := b) (x := x) (Ks := Ks)
      constructor
      · rintro ⟨h1, h2, h3⟩
        obtain ⟨-, h4, h5⟩ := this.1 ⟨h1, h3⟩
        exact ⟨⟨h2, h4⟩, h5⟩
      · rintro ⟨⟨h2, h4⟩, h5⟩
        obtain ⟨h1, h3⟩ := this.2 ⟨hKs, h4, h5⟩
        exact ⟨h1, h2, h3⟩
    have e2 : ∀ x : s234_St n, (s238_KS D0 E0 r c b x = Ks ∧ (s238_Core D0 E0 r c b A x ∧
        (s238_ConcF D0 E0 Em r c b smin h1 s0 s1 Ks x ∧
          ¬ s238_GoodF D0 E0 Em XE XD r c b s0 Ks x))) ↔
        ((A x ∧ ∀ v ∈ Ks, s238_Kp D0 c v x) ∧ s238_ConcF D0 E0 Em r c b smin h1 s0 s1 Ks x ∧
          ((∀ v ∈ B, s238_Gb D0 E0 v x) ∧ ¬ s238_GoodF D0 E0 Em XE XD r c b s0 Ks x)) := by
      intro x
      have := e1 x
      tauto
    rw [pr_congr e1, pr_congr e2]
    have hH : Dep (fun x => A x ∧ ∀ v ∈ Ks, s238_Kp D0 c v x)
        (SA ∪ ⋃ v ∈ Ks, s238_KpBlk D0 c v) :=
      hA.and (DependsOn.forall_finset Ks _ (fun v => s238_KpBlk D0 c v)
        fun v _ => s238_dep_Kp v)
    have hdepG : ∀ v ∈ B, Dep (s238_Gb D0 E0 v)
        {c' : Fin n × Fin n | c'.1 = v ∧ c'.2 ∈ D0 ∪ E0} := fun v _ => s238_dep_Gb v
    have hden : pr (1 / 2) (fun x => (A x ∧ ∀ v ∈ Ks, s238_Kp D0 c v x) ∧
        ∀ v ∈ B, s238_Gb D0 E0 v x) =
        pr (1 / 2) (fun x => A x ∧ ∀ v ∈ Ks, s238_Kp D0 c v x) * s238_g D0 E0 ^ B.card := by
      rw [pr_and hH (DependsOn.forall_finset B _
        (fun v => {c' : Fin n × Fin n | c'.1 = v ∧ c'.2 ∈ D0 ∪ E0}) hdepG),
        pr_forall_finset _ _ (fun v => {c' : Fin n × Fin n | c'.1 = v ∧ c'.2 ∈ D0 ∪ E0}) hdepG,
        Finset.prod_congr rfl fun v _ => s238_pr_Gb hc.hDE v, Finset.prod_const]
      · intro v _ v' _ hvv'
        rw [Set.disjoint_left]
        rintro c' ⟨h1, -⟩ ⟨h2, -⟩
        exact hvv' (h1.symm.trans h2)
      · rw [Set.disjoint_left]
        intro c' hc1 hc2
        simp only [Set.mem_iUnion] at hc2
        obtain ⟨v, hv, hcv, -⟩ := hc2
        obtain ⟨hT, hK⟩ := s238_mem_B.1 hv
        rcases hc1 with h | h
        · exact s238_T_notMem_U hT (hcv ▸ (mem_product.1 (mem_coe.1 (hok.sub h))).1)
        · simp only [Set.mem_iUnion] at h
          obtain ⟨v', hv', hcv', -⟩ := h
          exact hK (by rw [← hcv, hcv']; exact hv')
    rw [hden]
    refine (s238_cond_K hc A hA hok hKs hD2 hE2 (smin := smin) (h1 := h1) (s0 := s0)
      (s1 := s1)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (s230_pr_nonneg _)
    have hcard : B.card + Ks.card = (s238_T D0 E0 r c b).card := by
      rw [hB]; unfold s238_B
      exact card_sdiff_add_card_eq_card hKs
    refine le_trans ?_ (hε B.card Ks.card hcard hK1)
    refine add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ?_ (by positivity)) (pow_nonneg hg0 _)) le_rfl
    have h1' : ((XE ∪ Ks).card : ℝ) ≤ (XE.card : ℝ) + Ks.card := by
      exact_mod_cast card_union_le XE Ks
    have h2' : ((s238_U D0 E0 r c b ∪ Ks).card : ℝ) ≤
        ((s238_U D0 E0 r c b).card : ℝ) + Ks.card := by
      exact_mod_cast card_union_le _ Ks
    linarith
  · have hz : pr (1 / 2) (fun x => s238_KS D0 E0 r c b x = Ks ∧ (s238_Core D0 E0 r c b A x ∧
        (s238_ConcF D0 E0 Em r c b smin h1 s0 s1 Ks x ∧
          ¬ s238_GoodF D0 E0 Em XE XD r c b s0 Ks x))) = 0 := by
      rw [← pr_false (p := (1 / 2 : ℝ)) (ι := Fin n × Fin n)]
      refine pr_congr fun x => iff_of_false ?_ id
      rintro ⟨h1', -, h2, -⟩
      exact hgood ⟨h1' ▸ s238_KS_sub, h2.2.2.2.1⟩
    rw [hz]
    exact mul_nonneg (s230_pr_nonneg _) hε0

/-- **The shape conditions fail with small conditional probability.** -/
theorem s238_shape_fail (hc : s238_Cf D0 E0 r c b) (A : s234_St n → Prop)
    {SA : Set (Fin n × Fin n)} (hA : Dep A SA) (hok : s238_AOk D0 E0 Em XE XD r c b SA)
    {w smin h0 h1 s0 s1 : ℕ} {s ε : ℝ} (hw : 0 < w) (hD : 16 * w ^ 2 ≤ D0.card)
    (hE : 16 * w ^ 2 ≤ (E0 \ Em).card) (hK : 16 * w ^ 2 ≤ h0) (hs1 : s1 ≤ h0)
    (hs0 : 3 ≤ s0) (hsmin : 1 ≤ smin) (hs : 0 < s)
    (hμ0 : (h0 : ℝ) + s ≤ (s238_T D0 E0 r c b).card * (s238_kap D0 / s238_rho D0 E0))
    (hμ1 : (s238_T D0 E0 r c b).card * (s238_kap D0 / s238_rho D0 E0) + s ≤ h1)
    (hε0 : 0 ≤ ε)
    (hε : ∀ bb kk : ℕ, bb + kk = (s238_T D0 E0 r c b).card → kk ≤ h1 →
      s238_g D0 E0 ^ bb * ((4 * ((XE.card : ℝ) + kk) + 4 * (XD.card : ℝ) +
        4 * (((s238_U D0 E0 r c b).card : ℝ) + kk)) * (1 / 2 : ℝ) ^ smin) +
        s238_eps3 n bb s0 s1 (s238_g D0 E0) ≤ s238_g D0 E0 ^ bb * ε) :
    pr (1 / 2) (fun x => s238_Core D0 E0 r c b A x ∧
      ¬ (s238_ConcF D0 E0 Em r c b smin h1 s0 s1 (s238_KS D0 E0 r c b x) x ∧
        s238_GoodF D0 E0 Em XE XD r c b s0 (s238_KS D0 E0 r c b x) x)) ≤
      pr (1 / 2) (s238_Core D0 E0 r c b A) *
        ((s238_T D0 E0 r c b).card * (s238_kap D0 / s238_rho D0 E0) / s ^ 2 +
          (12 * (smin : ℝ) + 32768 * ((s1 - s0 : ℕ) : ℝ)) * (2 / w) + ε) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hw1 : 1 ≤ w ^ 2 := Nat.one_le_pow _ _ hw
  have hD2 : 2 ≤ D0.card := by omega
  have hE2 : 2 ≤ E0.card := by
    have := card_le_card (sdiff_subset : E0 \ Em ⊆ E0)
    omega
  have hT1 := s238_pr_notK hc A hA hok.sub hs
  have hT2 := s238_pr_key hc A hA hok hw hD hE hK hs1 hs0 hsmin (h1 := h1)
  have hT3 := s238_pr_bulk hc A hA hok hD2 hE2 hε0 hε
  have hsplit : ∀ x : s234_St n, (s238_Core D0 E0 r c b A x ∧
      ¬ (s238_ConcF D0 E0 Em r c b smin h1 s0 s1 (s238_KS D0 E0 r c b x) x ∧
        s238_GoodF D0 E0 Em XE XD r c b s0 (s238_KS D0 E0 r c b x) x)) →
      ((s238_Core D0 E0 r c b A x ∧
        s ≤ |((s238_KS D0 E0 r c b x).card : ℝ) -
          (s238_T D0 E0 r c b).card * (s238_kap D0 / s238_rho D0 E0)|) ∨
      (s238_Core D0 E0 r c b A x ∧
        (h0 ≤ (s238_KS D0 E0 r c b x).card ∧ (s238_KS D0 E0 r c b x).card ≤ h1) ∧
        ¬ s238_ConcF D0 E0 Em r c b smin h1 s0 s1 (s238_KS D0 E0 r c b x) x)) ∨
      (s238_Core D0 E0 r c b A x ∧
        (s238_ConcF D0 E0 Em r c b smin h1 s0 s1 (s238_KS D0 E0 r c b x) x ∧
          ¬ s238_GoodF D0 E0 Em XE XD r c b s0 (s238_KS D0 E0 r c b x) x)) := by
    rintro x ⟨hC, hno⟩
    by_cases hsz : h0 ≤ (s238_KS D0 E0 r c b x).card ∧ (s238_KS D0 E0 r c b x).card ≤ h1
    · by_cases hCo : s238_ConcF D0 E0 Em r c b smin h1 s0 s1 (s238_KS D0 E0 r c b x) x
      · exact Or.inr ⟨hC, hCo, fun hG => hno ⟨hCo, hG⟩⟩
      · exact Or.inl (Or.inr ⟨hC, hsz, hCo⟩)
    · refine Or.inl (Or.inl ⟨hC, ?_⟩)
      generalize (s238_KS D0 E0 r c b x).card = kk at hsz
      generalize ((s238_T D0 E0 r c b).card : ℝ) * (s238_kap D0 / s238_rho D0 E0) = μ
        at hμ0 hμ1
      by_cases h : h0 ≤ kk
      · have h' : h1 + 1 ≤ kk := by
          by_contra hlt
          exact hsz ⟨h, by omega⟩
        have h'' : (h1 : ℝ) + 1 ≤ kk := by exact_mod_cast h'
        rw [le_abs]; left; linarith
      · have h' : kk + 1 ≤ h0 := by omega
        have h'' : (kk : ℝ) + 1 ≤ h0 := by exact_mod_cast h'
        rw [le_abs]; right; linarith
  refine (pr_mono hp hp1 hsplit).trans ((pr_or_le hp hp1 _ _).trans
    ((add_le_add ((pr_or_le hp hp1 _ _).trans (add_le_add hT1 hT2)) hT3).trans (le_of_eq ?_)))
  ring

end Modal.S238
