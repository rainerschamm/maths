import Maths.Random.S222Frame

/-!
# S222(b): the configuration `(S, r, J)`: product formula and signatures

`Dj = D_{S,r} ∧ Jm` (the arrows from `S` to `r` are exactly those from `J`).

* `pr_DjX`: `P(Dj ∧ ∀ v ∈ X, A v) = 2^{-(k²+2k+1)} ∏_{v∈X} P(A v) β^{N-|X|}` for events `A v` on
  the arrows `r → v`, `v → r`, `v → S` that imply the condition of `B_{S,r}` at `v`;
* `pr_Dj`: `P(Dj) = 2^{-k} P(D)`;
* `pr_sig4`: the signature `(r → v, v → r, [v → J], [v → S \ J])` has the probability
  `¼ p(|J|, b₁) p(|S \ J|, b₀)` (`p(j, 1) = 1 - 2^{-j}`, `p(j, 0) = 2^{-j}`), at least `2^{-(k+2)}`
  when `J ≠ ∅ ≠ S \ J` (`ps_ge`).
-/

namespace Modal.S222

open Modal.Random Modal.S207 Modal.S208 Finset

variable {n : ℕ} {S : Finset (Fin n)} {r : Fin n} {J : Finset (Fin n)}

/-! ## The product formula -/

/-- The product formula with a prescribed pattern on `Z`. -/
theorem pr_eq_prod {κ : Type*} (Z : Finset (Fin n × Fin n)) (c : Fin n × Fin n → Bool)
    (I : Finset κ) (e : κ → St n → Prop) (K : κ → Finset (Fin n × Fin n))
    (he : ∀ v ∈ I, Modal.Random.DependsOn (e v) ↑(K v))
    (hd : ∀ v ∈ I, ∀ v' ∈ I, v ≠ v' → Disjoint (K v) (K v'))
    (hZ : ∀ v ∈ I, Disjoint Z (K v)) :
    pr (1 / 2) (fun x => (∀ i ∈ Z, x i = c i) ∧ ∀ v ∈ I, e v x) =
      (1 / 2) ^ Z.card * ∏ v ∈ I, pr (1 / 2) (e v) := by
  have hdep := DependsOn.forall_finset I e (fun v => (↑(K v) : Set (Fin n × Fin n))) he
  have hZd : Modal.Random.DependsOn (fun x : St n => ∀ i ∈ Z, x i = c i) ↑Z := fun x y h =>
    forall₂_congr fun i hi => by rw [h i hi]
  rw [pr_and hZd hdep, pr_allEq_half,
    pr_forall_finset I e _ he (fun v hv v' hv' h => Finset.disjoint_coe.2 (hd v hv v' hv' h))]
  exact Set.disjoint_iUnion₂_right.2 fun v hv => Finset.disjoint_coe.2 (hZ v hv)

/-- The arrows at an outside point `v`, now with `v → r`. -/
def Kw (S : Finset (Fin n)) (r v : Fin n) : Finset (Fin n × Fin n) := Kv S r v ∪ {(v, r)}

/-- The prescribed arrows of `Dj`. -/
def Zj (S : Finset (Fin n)) (r : Fin n) : Finset (Fin n × Fin n) := Zr S r ∪ (S ×ˢ {r})

open Classical in
/-- The prescribed pattern of `Dj`. -/
noncomputable def cj (S J : Finset (Fin n)) (r : Fin n) (i : Fin n × Fin n) : Bool :=
  if i.1 ∈ S ∧ i.2 = r then decide (i.1 ∈ J) else false

lemma card_Zj (hr : r ∉ S) : (Zj S r).card = S.card ^ 2 + (S.card + 1) + S.card := by
  unfold Zj
  rw [card_union_of_disjoint, card_Zr hr, card_product, card_singleton, mul_one]
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  simp only [Zr, mem_union, mem_product, mem_singleton] at h1 h2
  rcases h1 with ⟨-, hb⟩ | ⟨rfl, -⟩
  · exact hr (h2.2 ▸ hb)
  · exact hr h2.1

lemma Zj_iff (hr : r ∉ S) (x : St n) :
    (∀ i ∈ Zj S r, x i = cj S J r i) ↔ Ain S x ∧ Nr S r x ∧ Jm S r J x := by
  have hc1 : ∀ i ∈ Zr S r, cj S J r i = false := by
    rintro ⟨a, b⟩ hi
    simp only [Zr, mem_union, mem_product, mem_singleton] at hi
    simp only [cj]
    rcases hi with ⟨-, hb⟩ | ⟨rfl, -⟩
    · split_ifs with h
      · exact absurd (h.2 ▸ hb) hr
      · rfl
    · split_ifs with h
      · exact absurd h.1 hr
      · rfl
  constructor
  · intro h
    have h1 : ∀ i ∈ Zr S r, x i = false := fun i hi => by
      rw [h i (mem_union_left _ hi), hc1 i hi]
    obtain ⟨hA, hN⟩ := (Zr_iff x).1 h1
    refine ⟨hA, hN, fun s hs => ?_⟩
    rw [h (s, r) (mem_union_right _ (by simp [hs]))]
    simp [cj, hs]
  · rintro ⟨hA, hN, hJ⟩ i hi
    rcases mem_union.1 hi with h | h
    · rw [(Zr_iff x).2 ⟨hA, hN⟩ i h, hc1 i h]
    · obtain ⟨a, b⟩ := i
      simp only [mem_product, mem_singleton] at h
      obtain ⟨ha, rfl⟩ := h
      rw [hJ a ha]; simp [cj, ha]

lemma disj_Kw (hr : r ∉ S) {v v' : Fin n} (hv : v ∉ insert r S) (hv' : v' ∉ insert r S)
    (h : v ≠ v') :
    Disjoint (Kw S r v) (Kw S r v') := by
  unfold Kw
  rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
  have hvr : v ≠ r := fun e => hv (e ▸ mem_insert_self _ _)
  have hvr' : v' ≠ r := fun e => hv' (e ▸ mem_insert_self _ _)
  refine ⟨⟨disj_Kv hv hv' h, ?_⟩, ?_, ?_⟩
  · rw [Finset.disjoint_singleton_right]
    intro hk
    rcases Kv_cases hk with ⟨a, -⟩ | ⟨-, b⟩
    · exact hvr' a
    · exact hr b
  · rw [Finset.disjoint_singleton_left]
    intro hk
    rcases Kv_cases hk with ⟨a, -⟩ | ⟨-, b⟩
    · exact hvr a
    · exact hr b
  · rw [Finset.disjoint_singleton]
    intro e; exact h (congrArg Prod.fst e)

lemma disj_Zj_Kw (hr : r ∉ S) {v : Fin n} (hv : v ∉ insert r S) : Disjoint (Zj S r) (Kw S r v) := by
  unfold Zj Kw
  have hvr : v ≠ r := fun e => hv (e ▸ mem_insert_self _ _)
  have hvS : v ∉ S := fun e => hv (mem_insert_of_mem e)
  rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
  refine ⟨⟨disj_Zr_Kv hv, ?_⟩, ?_, ?_⟩
  · rw [Finset.disjoint_singleton_right]
    intro h
    simp only [Zr, mem_union, mem_product, mem_singleton] at h
    rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hvS h1
    · exact hvr h1
  · rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [mem_product, mem_singleton] at h1
    rcases Kv_cases h2 with ⟨a', b'⟩ | ⟨a', -⟩
    · exact hr (a' ▸ h1.1)
    · exact hvS (a' ▸ h1.1)
  · rw [Finset.disjoint_singleton_right]
    intro h
    simp only [mem_product, mem_singleton] at h
    exact hvS h.1

/-- `Dj`. -/
def Dj (S : Finset (Fin n)) (r : Fin n) (J : Finset (Fin n)) (x : St n) : Prop :=
  Dr S r x ∧ Jm S r J x

/-- `P(Dj ∧ ∀ v ∈ X, A v) = 2^{-(k²+2k+1)} ∏ P(A v) β^{N - |X|}`. -/
theorem pr_DjX (hr : r ∉ S) (X : Finset (Fin n)) (hX : X ⊆ (insert r S)ᶜ)
    (A : Fin n → St n → Prop) (hA : ∀ v, Modal.Random.DependsOn (A v) ↑(Kw S r v))
    (hAc : ∀ v ∈ X, ∀ x, A v x → cond S r v x) :
    pr (1 / 2) (fun x => Dj S r J x ∧ ∀ v ∈ X, A v x) =
      (1 / 2) ^ (S.card ^ 2 + (S.card + 1) + S.card) * (∏ v ∈ X, pr (1 / 2) (A v)) *
        beta S.card ^ ((insert r S)ᶜ.card - X.card) := by
  classical
  set e : Fin n → St n → Prop := fun v x => if v ∈ X then A v x else cond S r v x
  have hcong : ∀ x, (Dj S r J x ∧ ∀ v ∈ X, A v x) ↔
      ((∀ i ∈ Zj S r, x i = cj S J r i) ∧ ∀ v ∈ (insert r S)ᶜ, e v x) := by
    intro x
    rw [Zj_iff hr]
    simp only [Dj, Dr, e]
    constructor
    · rintro ⟨⟨⟨hA', hN, hB⟩, hJ⟩, hU⟩
      refine ⟨⟨hA', hN, hJ⟩, fun v hv => ?_⟩
      split_ifs with h
      · exact hU v h
      · exact hB v hv
    · rintro ⟨⟨hA', hN, hJ⟩, h⟩
      refine ⟨⟨⟨hA', hN, fun v hv => ?_⟩, hJ⟩, fun v hv => ?_⟩
      · have := h v hv
        split_ifs at this with h'
        · exact hAc v h' x this
        · exact this
      · have := h v (hX hv)
        simp only [hv, ↓reduceIte] at this
        exact this
  have hdep : ∀ v ∈ (insert r S)ᶜ, Modal.Random.DependsOn (e v) ↑(Kw S r v) := by
    intro v _
    simp only [e]
    by_cases h : v ∈ X
    · simp only [h, ↓reduceIte]; exact hA v
    · simp only [h, ↓reduceIte]
      exact (dep_cond' v).mono (by unfold Kw; rw [coe_union]; exact Set.subset_union_left)
  rw [pr_congr hcong, pr_eq_prod (Zj S r) (cj S J r) _ e (Kw S r) hdep
    (fun v hv v' hv' h => disj_Kw hr (mem_compl.1 hv) (mem_compl.1 hv') h)
    (fun v hv => disj_Zj_Kw hr (mem_compl.1 hv)), card_Zj hr, mul_assoc]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not (insert r S)ᶜ (fun v => v ∈ X)]
  have h1 : (insert r S)ᶜ.filter (fun v => v ∈ X) = X := by
    ext v; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hX h, h⟩⟩
  have h2 : ((insert r S)ᶜ.filter (fun v => v ∉ X)).card = (insert r S)ᶜ.card - X.card := by
    rw [Finset.filter_not, Finset.card_sdiff, h1, Finset.inter_eq_left.2 hX]
  have e1 : ∏ v ∈ (insert r S)ᶜ.filter (fun v => v ∈ X), pr (1 / 2) (e v) =
      ∏ v ∈ X, pr (1 / 2) (A v) := by
    rw [h1]
    refine Finset.prod_congr rfl fun v hv => ?_
    simp only [e, hv, ↓reduceIte]
  have e2 : ∏ v ∈ (insert r S)ᶜ.filter (fun v => v ∉ X), pr (1 / 2) (e v) =
      beta S.card ^ ((insert r S)ᶜ.card - X.card) := by
    rw [Finset.prod_congr rfl (g := fun _ => beta S.card), Finset.prod_const, h2]
    intro v hv
    have hvX : v ∉ X := (mem_filter.1 hv).2
    simp only [e, hvX, ↓reduceIte]
    exact pr_cond' (mem_compl.1 (mem_filter.1 hv).1)
  rw [e1, e2]

/-- `P(Dj) = 2^{-k} P(D)`. -/
theorem pr_Dj (hr : r ∉ S) :
    pr (1 / 2) (Dj S r J) = (1 / 2) ^ S.card * pr (1 / 2) (Dr S r) := by
  have := pr_DjX (J := J) hr ∅ (empty_subset _) (fun _ _ => True)
    (fun _ _ _ _ => Iff.rfl) (fun _ h => absurd h (Finset.notMem_empty _))
  simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true, prod_empty,
    mul_one, card_empty, Nat.sub_zero] at this
  rw [this, pr_Dr hr, pow_add]
  ring

lemma pr_Dj_one (hr : r ∉ S) (A : Fin n → St n → Prop)
    (hA : ∀ v, Modal.Random.DependsOn (A v) ↑(Kw S r v)) (hAc : ∀ v x, A v x → cond S r v x)
    {v : Fin n} (hv : v ∈ (insert r S)ᶜ) :
    pr (1 / 2) (fun x => Dj S r J x ∧ A v x) =
      pr (1 / 2) (A v) / beta S.card * pr (1 / 2) (Dj S r J) := by
  have h := pr_DjX (J := J) hr {v} (by simpa using hv) A hA (fun u _ => hAc u)
  have h0 := pr_DjX (J := J) hr ∅ (empty_subset _) A hA (fun _ h => absurd h (notMem_empty _))
  rw [pr_congr (B := fun x => Dj S r J x ∧ ∀ u ∈ ({v} : Finset _), A u x)
    (fun x => by simp), h]
  simp only [notMem_empty, IsEmpty.forall_iff, implies_true, and_true, prod_empty,
    mul_one, card_empty, Nat.sub_zero] at h0
  rw [h0]
  have hN : 1 ≤ (insert r S)ᶜ.card := Finset.card_pos.2 ⟨v, hv⟩
  have hb := (beta_pos S.card).ne'
  obtain ⟨N', hN'⟩ : ∃ N', (insert r S)ᶜ.card = N' + 1 := ⟨(insert r S)ᶜ.card - 1, by omega⟩
  rw [card_singleton, hN', Nat.add_sub_cancel, pow_succ, prod_singleton]
  field_simp
  ring

lemma pr_Dj_two (hr : r ∉ S) (A : Fin n → St n → Prop)
    (hA : ∀ v, Modal.Random.DependsOn (A v) ↑(Kw S r v)) (hAc : ∀ v x, A v x → cond S r v x)
    {v v' : Fin n} (hv : v ∈ (insert r S)ᶜ) (hv' : v' ∈ (insert r S)ᶜ) (h : v ≠ v') :
    pr (1 / 2) (fun x => Dj S r J x ∧ A v x ∧ A v' x) =
      pr (1 / 2) (A v) / beta S.card * (pr (1 / 2) (A v') / beta S.card) *
        pr (1 / 2) (Dj S r J) := by
  have hsub : ({v, v'} : Finset (Fin n)) ⊆ (insert r S)ᶜ := by
    intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
  have h2 := pr_DjX (J := J) hr {v, v'} hsub A hA (fun u _ => hAc u)
  have h0 := pr_DjX (J := J) hr ∅ (empty_subset _) A hA (fun _ h => absurd h (notMem_empty _))
  rw [pr_congr (B := fun x => Dj S r J x ∧ ∀ u ∈ ({v, v'} : Finset _), A u x)
    (fun x => by simp), h2]
  simp only [notMem_empty, IsEmpty.forall_iff, implies_true, and_true, prod_empty,
    mul_one, card_empty, Nat.sub_zero] at h0
  rw [h0]
  have hN : 2 ≤ (insert r S)ᶜ.card := by
    have := Finset.card_le_card hsub; rwa [card_pair h] at this
  have hb := (beta_pos S.card).ne'
  obtain ⟨N', hN'⟩ : ∃ N', (insert r S)ᶜ.card = N' + 2 := ⟨(insert r S)ᶜ.card - 2, by omega⟩
  rw [card_pair h, hN', Nat.add_sub_cancel, pow_add, prod_pair h]
  field_simp
  ring

/-! ## Signatures -/

open Classical in
/-- The signature as a quadruple. -/
noncomputable def sig4 (S : Finset (Fin n)) (r : Fin n) (J : Finset (Fin n)) (v : Fin n)
    (x : St n) : Bool × Bool × Bool × Bool :=
  (x (r, v), x (v, r), decide (∃ s ∈ J, x (v, s) = true), decide (∃ s ∈ S \ J, x (v, s) = true))

/-- The quadruple as a label. -/
def toQ (σ : Bool × Bool × Bool × Bool) : Q := .v σ.1 σ.2.1 σ.2.2.1 σ.2.2.2

lemma sigv_eq (v : Fin n) (x : St n) : sigv S r J v x = toQ (sig4 S r J v x) := by
  simp [sigv, sig4, toQ]

/-- `p(j, b)`. -/
noncomputable def pbJ (j : ℕ) (b : Bool) : ℝ := if b then 1 - (1 / 2) ^ j else (1 / 2) ^ j

/-- The probability of a signature. -/
noncomputable def ps (j j' : ℕ) (σ : Bool × Bool × Bool × Bool) : ℝ :=
  1 / 4 * pbJ j σ.2.2.1 * pbJ j' σ.2.2.2

lemma dep_sig4 (hJ : J ⊆ S) (v : Fin n) (σ : Bool × Bool × Bool × Bool) :
    Modal.Random.DependsOn (fun x => sig4 S r J v x = σ) ↑(Kw S r v) := by
  intro x y h
  have hS : ∀ s ∈ S, x (v, s) = y (v, s) := fun s hs => h _ (by simp [Kw, Kv, hs])
  have e1 : (∃ s ∈ J, x (v, s) = true) ↔ (∃ s ∈ J, y (v, s) = true) :=
    exists_congr fun s => and_congr_right fun hs => by rw [hS s (hJ hs)]
  have e2 : (∃ s ∈ S \ J, x (v, s) = true) ↔ (∃ s ∈ S \ J, y (v, s) = true) :=
    exists_congr fun s => and_congr_right fun hs => by rw [hS s (mem_sdiff.1 hs).1]
  have hs : sig4 S r J v x = sig4 S r J v y := by
    simp only [sig4, Prod.mk.injEq]
    exact ⟨h (r, v) (by simp [Kw, Kv]), h (v, r) (by simp [Kw]), decide_eq_decide.2 e1,
      decide_eq_decide.2 e2⟩
  show sig4 S r J v x = σ ↔ sig4 S r J v y = σ
  rw [hs]

theorem pr_sig4 (hr : r ∉ S) (hJ : J ⊆ S) {v : Fin n} (hv : v ∉ insert r S)
    (σ : Bool × Bool × Bool × Bool) :
    pr (1 / 2) (fun x => sig4 S r J v x = σ) = ps J.card (S \ J).card σ := by
  obtain ⟨c, a, b, e⟩ := σ
  have hvr : v ≠ r := fun h => hv (h ▸ mem_insert_self _ _)
  have hvS : v ∉ S := fun h => hv (mem_insert_of_mem h)
  set J0 := S \ J
  set K0 : Finset (Fin n × Fin n) := {(r, v), (v, r)}
  set c0 : Fin n × Fin n → Bool := fun i => if i = (r, v) then c else a
  have hcong : ∀ x : St n, sig4 S r J v x = (c, a, b, e) ↔
      (∀ i ∈ K0, x i = c0 i) ∧ (decide (∃ i ∈ {v} ×ˢ J, x i = true) = b ∧
        decide (∃ i ∈ {v} ×ˢ J0, x i = true) = e) := by
    intro x
    have e1 : (∃ i ∈ {v} ×ˢ J, x i = true) ↔ ∃ s ∈ J, x (v, s) = true := by
      simp only [mem_product, mem_singleton, Prod.exists]
      exact ⟨fun ⟨a, b, ⟨h1, h2⟩, h3⟩ => ⟨b, h2, h1 ▸ h3⟩, fun ⟨s, hs, h⟩ => ⟨v, s, ⟨rfl, hs⟩, h⟩⟩
    have e2 : (∃ i ∈ {v} ×ˢ J0, x i = true) ↔ ∃ s ∈ J0, x (v, s) = true := by
      simp only [mem_product, mem_singleton, Prod.exists]
      exact ⟨fun ⟨a, b, ⟨h1, h2⟩, h3⟩ => ⟨b, h2, h1 ▸ h3⟩, fun ⟨s, hs, h⟩ => ⟨v, s, ⟨rfl, hs⟩, h⟩⟩
    have hne : (v, r) ≠ (r, v) := by simp [Prod.ext_iff, hvr]
    simp only [sig4, Prod.mk.injEq, K0, c0, mem_insert, mem_singleton, forall_eq_or_imp,
      forall_eq, ↓reduceIte, hne, e1, e2, J0]
    tauto
  have d0 : Modal.Random.DependsOn (fun x : St n => ∀ i ∈ K0, x i = c0 i) ↑K0 := fun x y h => by
    exact forall₂_congr fun i hi => by rw [h i hi]
  have dB : ∀ (T : Finset (Fin n)) (b : Bool),
      Modal.Random.DependsOn (fun x : St n => decide (∃ i ∈ {v} ×ˢ T, x i = true) = b)
      ↑({v} ×ˢ T) :=
    fun T b x y h => by
      have : (∃ i ∈ {v} ×ˢ T, x i = true) ↔ (∃ i ∈ {v} ×ˢ T, y i = true) :=
        exists_congr fun i => and_congr_right fun hi => by rw [h i hi]
      exact Iff.of_eq (congrArg (· = b) (decide_eq_decide.2 this))
  have disj1 : Disjoint (↑K0 : Set (Fin n × Fin n)) (↑({v} ×ˢ J) ∪ ↑({v} ×ˢ J0)) := by
    rw [Set.disjoint_union_right, Finset.disjoint_coe, Finset.disjoint_coe]
    constructor <;> rw [Finset.disjoint_left] <;> rintro ⟨p, q⟩ h1 h2 <;>
      simp only [K0, mem_insert, mem_singleton, Prod.mk.injEq, mem_product] at h1 h2 <;>
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hvr h2.1.symm
    · exact hr (hJ h2.2)
    · exact hvr h2.1.symm
    · exact hr (mem_sdiff.1 h2.2).1
  have disj2 : Disjoint (↑({v} ×ˢ J) : Set (Fin n × Fin n)) ↑({v} ×ˢ J0) := by
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨p, q⟩ h1 h2
    simp only [mem_product, mem_singleton] at h1 h2
    exact (mem_sdiff.1 h2.2).2 h1.2
  rw [pr_congr hcong, pr_and d0 ((dB J b).and (dB J0 e)) disj1, pr_and (dB J b) (dB J0 e) disj2,
    pr_allEq_half, pr_decide_some, pr_decide_some]
  have hK0 : K0.card = 2 := by
    rw [card_pair]; simp [Prod.ext_iff, hvr]
  simp only [card_product, card_singleton, one_mul, hK0, ps, pbJ]
  cases b <;> cases e <;> norm_num <;> ring

lemma pbJ_ge {j : ℕ} (hj : 1 ≤ j) (b : Bool) : (1 / 2 : ℝ) ^ j ≤ pbJ j b := by
  cases b
  · simp [pbJ]
  · simp only [pbJ, ↓reduceIte]
    have : (1 / 2 : ℝ) ^ j ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ j ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
        _ = 1 / 2 := by norm_num
    linarith

lemma ps_ge {j j' : ℕ} (hj : 1 ≤ j) (hj' : 1 ≤ j') (σ : Bool × Bool × Bool × Bool) :
    (1 / 2 : ℝ) ^ (j + j' + 2) ≤ ps j j' σ := by
  unfold ps
  have h1 := pbJ_ge hj σ.2.2.1
  have h2 := pbJ_ge hj' σ.2.2.2
  have e : (1 / 2 : ℝ) ^ (j + j' + 2) = 1 / 4 * (1 / 2) ^ j * (1 / 2) ^ j' := by
    rw [pow_add, pow_add]; norm_num; ring
  rw [e]
  have : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
  have : (0 : ℝ) ≤ (1 / 2) ^ j' := by positivity
  have : (0 : ℝ) ≤ 1 / 4 * (1 / 2) ^ j := by positivity
  calc 1 / 4 * (1 / 2 : ℝ) ^ j * (1 / 2) ^ j' ≤ 1 / 4 * pbJ j σ.2.2.1 * (1 / 2) ^ j' := by
        gcongr
    _ ≤ 1 / 4 * pbJ j σ.2.2.1 * pbJ j' σ.2.2.2 := by
        gcongr
        have := pbJ_ge hj σ.2.2.1; linarith

/-- An admissible signature implies the condition of `B_{S,r}`. -/
lemma cond_of_sig4 (hJ : J ⊆ S) {σ : Bool × Bool × Bool × Bool}
    (hσ : ok (toQ σ) = true) {v : Fin n} {x : St n} (h : sig4 S r J v x = σ) : cond S r v x := by
  classical
  intro ⟨hc, hno⟩
  obtain ⟨c, a, b1, b0⟩ := σ
  simp only [sig4, Prod.mk.injEq] at h
  obtain ⟨h1, -, h3, h4⟩ := h
  have hb1 : b1 = false := by
    rw [← h3]; simp only [decide_eq_false_iff_not, not_exists, not_and]
    intro s hs hx; rw [hno s (hJ hs)] at hx; exact Bool.noConfusion hx
  have hb0 : b0 = false := by
    rw [← h4]; simp only [decide_eq_false_iff_not, not_exists, not_and]
    intro s hs hx; rw [hno s (mem_sdiff.1 hs).1] at hx; exact Bool.noConfusion hx
  rw [← h1, hc, hb1, hb0] at hσ
  simp [toQ, ok] at hσ

end Modal.S222
