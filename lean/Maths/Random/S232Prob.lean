import Maths.Random.S228Prob

/-!
# S232(a), (b): the structure lemma and the union bound for `υ₁, υ₂, υ₃`

Types as in `Maths/Random/S236Types.lean` and `Maths/Random/S228Prob.lean` (`g₀`, `d₁`, `e₀`,
`A = (0,{g₀,d₁,e₀})`, `B₀ = (0,{g₀})`, `B₁ = (1,{g₀})`), and `B₀ᵉ = (0,{g₀,e₀})`,
`B₁ᵉ = (1,{g₀,e₀})`:

  `υ₁ = (0,{A,B₀,B₁})`, `υ₂ = (0,{A,B₀ᵉ,B₀,B₁})`, `υ₃ = (0,{A,B₀,B₁ᵉ,B₁})`.

* `s232_structure`: the structure lemma, for every 3-type `(0,T)` with `B₀, B₁ ∈ T ⊆
  {A,B₀,B₁,B₀ᵉ,B₁ᵉ}`; the two extra conditions under `B₁ᵉ ∉ T` and `B₀ᵉ ∉ T`.
* `s232_pr_Ev`: the exact probability of the event for fixed `(D, y_C, r, y_B)` and
  `S = E \ {y_B}`; the flags `fD`, `fE` switch on the condition on the successors of `r` in `D`
  and in `E`.
* `s232_union`: `P(𝒢_n realises τ) ≤ n² (3/4)^{n-2} + ∑_{k=1}^n ∑_j e(n,k,j)` with the book's
  `e^{υ}_{k,m}` at `m = j + 1` (`s232e fD fE`).
-/

namespace Modal.S232

open Modal.S236 Modal.S228 Modal.Random Finset

/-! ## The types -/

/-- `B₀ᵉ = (0,{g₀,e₀})`. -/
def tB0e : T2 := (false, {g0, e0})
/-- `B₁ᵉ = (1,{g₀,e₀})`. -/
def tB1e : T2 := (true, {g0, e0})
/-- `υ₁ = (0,{A,(0,{g₀}),(1,{g₀})})`. -/
def ups1 : T3 := (false, {tA, tB0, tB1})
/-- `υ₂ = (0,{A,(0,{g₀,e₀}),(0,{g₀}),(1,{g₀})})`. -/
def ups2 : T3 := (false, {tA, tB0e, tB0, tB1})
/-- `υ₃ = (0,{A,(0,{g₀}),(1,{g₀,e₀}),(1,{g₀})})`. -/
def ups3 : T3 := (false, {tA, tB0, tB1e, tB1})

/-- The 2-types that occur in the three types. -/
def s232_five : Finset T2 := {tA, tB0, tB1, tB0e, tB1e}

/-! ## (a) The structure lemma -/

section structure232

variable {W : Type*} {R : W → W → Prop} {V : ℕ → Set W}

/-- `B₁` gives colour 1 and no arrow into `E`. -/
lemma s232_of_tB1 {v : W} (hv : tp2 R V v = tB1) :
    col V v = true ∧ ∀ w, R v w → ¬ InE R V w := by
  refine ⟨col_of_tp2 hv, fun w hvw hw => not_g0_of_inE hw ?_⟩
  have := succ_tp1_mem (V := V) hvw
  rw [hv] at this
  simpa [tB1] using this

/-- `B₀ᵉ` gives a point of `E`. -/
lemma s232_of_tB0e {v : W} (hv : tp2 R V v = tB0e) : InE R V v := by
  refine ⟨col_of_tp2 hv, fun w hvw => ?_⟩
  have := succ_tp1_mem (V := V) hvw
  rw [hv] at this
  simp only [tB0e, Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with h | h <;> rw [col_of_tp1 h] <;> rfl

/-- The 1-types seen by a point whose 2-type is one of the five are among `g₀, d₁, e₀`. -/
lemma s232_seen {w : W} (hw : tp2 R V w ∈ s232_five) {t : T1} (ht : t ∈ (tp2 R V w).2) :
    t = g0 ∨ t = d1 ∨ t = e0 := by
  simp only [s232_five, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with h | h | h | h | h <;> rw [h] at ht <;>
    simp only [tA, tB0, tB1, tB0e, tB1e, Finset.mem_insert, Finset.mem_singleton] at ht <;> tauto

/-- **S232(a)**, the structure lemma, for a type `τ = (0,T)` with `B₀, B₁ ∈ T ⊆
`{A,B₀,B₁,B₀ᵉ,B₁ᵉ}`. With `D` the points of colour 1 and `E` the points of colour 0 with no arrow
into `D`: no arrow inside `D`; `r` has colour 0; some `y_C ∈ D` and some `y_B ∈ E` are
successors of `r` without an arrow into `E`; every successor of `r` outside `D ∪ E` has an arrow
into `E`; if `B₁ᵉ ∉ T`, every successor of `r` in `D` has no arrow into `E`; if `B₀ᵉ ∉ T`, every
successor of `r` in `E` has no arrow into `E`. -/
theorem s232_structure (hH : HH R) {r : W} {τ : T3} (hc : τ.1 = false) (h0 : tB0 ∈ τ.2)
    (h1 : tB1 ∈ τ.2) (hsub : τ.2 ⊆ s232_five) (hr : tp3 R V r = τ) :
    (∀ u v, col V u = true → col V v = true → ¬ R u v) ∧
    col V r = false ∧
    (∃ c, R r c ∧ col V c = true ∧ ∀ w, R c w → ¬ InE R V w) ∧
    (∃ b, R r b ∧ InE R V b ∧ ∀ w, R b w → ¬ InE R V w) ∧
    (∀ v, R r v → col V v = false → ¬ InE R V v → ∃ w, R v w ∧ InE R V w) ∧
    (tB1e ∉ τ.2 → ∀ v, R r v → col V v = true → ∀ w, R v w → ¬ InE R V w) ∧
    (tB0e ∉ τ.2 → ∀ v, R r v → InE R V v → ∀ w, R v w → ¬ InE R V w) := by
  have hmem : ∀ v, R r v → tp2 R V v ∈ τ.2 := fun v hv => by
    have := succ_tp2_mem (V := V) hv
    rwa [hr] at this
  have hcases : ∀ v, R r v → tp2 R V v = tA ∨ tp2 R V v = tB0 ∨ tp2 R V v = tB1 ∨
      tp2 R V v = tB0e ∨ tp2 R V v = tB1e := fun v hv => by
    have := hsub (hmem v hv)
    simpa [s232_five] using this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v hu hv huv
    obtain ⟨w, hrw, hwu⟩ := hH r u
    have hud : tp1 R V u = d1 := by
      rcases s232_seen (hsub (hmem w hrw)) (succ_tp1_mem (V := V) hwu) with h | h | h
      · rw [col_of_tp1 h] at hu; exact absurd hu (by simp [g0])
      · exact h
      · rw [col_of_tp1 h] at hu; exact absurd hu (by simp [e0])
    have := succ_col_mem (V := V) huv
    rw [hud, hv] at this
    simp [d1] at this
  · have : (tp3 R V r).1 = col V r := rfl
    rw [← this, hr, hc]
  · rw [← hr] at h1
    obtain ⟨c, hrc, hcc⟩ := (mem_tp3 r tB1).1 h1
    exact ⟨c, hrc, s232_of_tB1 hcc⟩
  · rw [← hr] at h0
    obtain ⟨b, hrb, hb⟩ := (mem_tp3 r tB0).1 h0
    exact ⟨b, hrb, of_tB0 hb⟩
  · intro v hrv hcv hvE
    rcases hcases v hrv with h | h | h | h | h
    · exact (of_tA h).2
    · exact absurd (of_tB0 h).1 hvE
    · rw [(s232_of_tB1 h).1] at hcv; exact absurd hcv (by simp)
    · exact absurd (s232_of_tB0e h) hvE
    · rw [col_of_tp2 h] at hcv; exact absurd hcv (by simp [tB1e])
  · intro hno v hrv hcv
    rcases hcases v hrv with h | h | h | h | h
    · rw [col_of_tp2 h] at hcv; exact absurd hcv (by simp [tA])
    · rw [col_of_tp2 h] at hcv; exact absurd hcv (by simp [tB0])
    · exact (s232_of_tB1 h).2
    · rw [col_of_tp2 h] at hcv; exact absurd hcv (by simp [tB0e])
    · exact absurd (h ▸ hmem v hrv) hno
  · intro hno v hrv hvE
    rcases hcases v hrv with h | h | h | h | h
    · obtain ⟨⟨w, hvw, hw⟩, -⟩ := of_tA h
      rw [hvE.2 w hvw] at hw; exact absurd hw (by simp)
    · exact (of_tB0 h).2
    · have := (s232_of_tB1 h).1
      rw [hvE.1] at this; exact absurd this (by simp)
    · exact absurd (h ▸ hmem v hrv) hno
    · have := col_of_tp2 h
      rw [hvE.1] at this; exact absurd this (by simp [tB1e])

end structure232

/-! ## (b) The event for one quadruple and its probability -/

variable {n : ℕ}

/-- The set `E = S ∪ {y_B}`. -/
def Ex (S : Finset (Fin n)) (b : Fin n) : Finset (Fin n) := insert b S

/-- The arrows of the conditions at `v`: `r → v` and the arrows from `v` into `D ∪ E`. -/
def blk (D S : Finset (Fin n)) (r b v : Fin n) : Finset (Fin n × Fin n) :=
  insert (r, v) (({v} : Finset (Fin n)) ×ˢ (D ∪ Ex S b))

/-- The conditions at `y_C` and at `y_B`: `r → v`, no arrow from `v` into `D`, none into `E`. -/
def Cy (D S : Finset (Fin n)) (r b v : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ ({(r, v)} : Finset (Fin n × Fin n)), x i = true) ∧
    (∀ i ∈ ({v} : Finset (Fin n)) ×ˢ D, x i = false) ∧
    ∀ i ∈ ({v} : Finset (Fin n)) ×ˢ Ex S b, x i = false

/-- The conditions at the other points of `D` and of `E`: no arrow from `v` into `D`, and (if the
flag is set) `r ↛ v` or `v` has no arrow into `E`. -/
def CZ (f : Bool) (D S : Finset (Fin n)) (r b v : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ ({v} : Finset (Fin n)) ×ˢ D, x i = false) ∧
    (f = true → ((∀ i ∈ ({(r, v)} : Finset (Fin n × Fin n)), x i = false) ∨
      ∀ i ∈ ({v} : Finset (Fin n)) ×ˢ Ex S b, x i = false))

/-- The conditions at the points outside `D ∪ E ∪ {r}`: an arrow from `v` into `D`, and `r ↛ v`
or `v` has an arrow into `E`. -/
def CT (D S : Finset (Fin n)) (r b v : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  (∃ i ∈ ({v} : Finset (Fin n)) ×ˢ D, x i = true) ∧
    ((∀ i ∈ ({(r, v)} : Finset (Fin n × Fin n)), x i = false) ∨
      ∃ i ∈ ({v} : Finset (Fin n)) ×ˢ Ex S b, x i = true)

/-- The event for `(D, y_C, r, y_B)` and `E = S ∪ {y_B}`. -/
def Ev (fD fE : Bool) (D S : Finset (Fin n)) (c r b : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  Cy D S r b c x ∧ Cy D S r b b x ∧ (∀ d ∈ D.erase c, CZ fD D S r b d x) ∧
    (∀ v ∈ S, CZ fE D S r b v x) ∧ ∀ v ∈ Rest D r b \ S, CT D S r b v x

/-- `h = (1 + 2^{-m})/2` at `m = j + 1`. -/
noncomputable def hh (j : ℕ) : ℝ := (1 + (1 / 2 : ℝ) ^ (j + 1)) / 2

/-- The probability of the event, as a function of `k = |D|` and `j = |E| - 1`. -/
noncomputable def s232f (fD fE : Bool) (n k j : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (k ^ 2 + k + 2) * (1 / 4 : ℝ) ^ (j + 1) * (1 / 2 : ℝ) ^ (k * j) *
    (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - 2 - j) * (1 - (1 / 2 : ℝ) ^ (j + 2)) ^ (n - k - 2 - j) *
    (if fD then hh j ^ (k - 1) else 1) * (if fE then hh j ^ j else 1)

section probs

variable {D S : Finset (Fin n)} {c r b : Fin n}

lemma mem_Ex {v : Fin n} : v ∈ Ex S b ↔ v = b ∨ v ∈ S := by simp [Ex]

lemma blk_disj {v v' : Fin n} (h : v ≠ v') (hv : v ≠ r) (hv' : v' ≠ r) :
    Disjoint (↑(blk D S r b v) : Set (Fin n × Fin n)) ↑(blk D S r b v') := by
  rw [Finset.disjoint_coe, Finset.disjoint_left]
  rintro ⟨u, w⟩ h1 h2
  simp only [blk, Finset.mem_insert, Finset.mem_product, Finset.mem_singleton,
    Prod.mk.injEq] at h1 h2
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, -⟩ <;> rcases h2 with ⟨h3, h4⟩ | ⟨h3, -⟩
  · exact h h4
  · exact hv' h3.symm
  · exact hv h3
  · exact h h3

lemma sub_blk1 (v : Fin n) : (↑({(r, v)} : Finset (Fin n × Fin n)) : Set (Fin n × Fin n)) ⊆
    ↑(blk D S r b v) := by
  intro i hi
  simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hi
  simp [blk, hi]

lemma sub_blk2 (v : Fin n) : (↑(({v} : Finset (Fin n)) ×ˢ D) : Set (Fin n × Fin n)) ⊆
    ↑(blk D S r b v) := by
  rintro ⟨u, w⟩ hi
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_singleton] at hi
  simp only [blk, Finset.mem_coe, Finset.mem_insert, Finset.mem_product, Finset.mem_singleton,
    Finset.mem_union]
  exact Or.inr ⟨hi.1, Or.inl hi.2⟩

lemma sub_blk3 (v : Fin n) : (↑(({v} : Finset (Fin n)) ×ˢ Ex S b) : Set (Fin n × Fin n)) ⊆
    ↑(blk D S r b v) := by
  rintro ⟨u, w⟩ hi
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_singleton] at hi
  simp only [blk, Finset.mem_coe, Finset.mem_insert, Finset.mem_product, Finset.mem_singleton,
    Finset.mem_union]
  exact Or.inr ⟨hi.1, Or.inr hi.2⟩

lemma d12 {v : Fin n} (hv : v ≠ r) :
    Disjoint (↑({(r, v)} : Finset (Fin n × Fin n)) : Set (Fin n × Fin n))
      ↑(({v} : Finset (Fin n)) ×ˢ D) := by
  rw [Finset.disjoint_coe, Finset.disjoint_left]
  rintro ⟨u, w⟩ h1 h2
  simp only [Finset.mem_singleton, Finset.mem_product, Prod.mk.injEq] at h1 h2
  exact hv (h2.1.symm.trans h1.1)

lemma d23 (v : Fin n) (hDE : ∀ w ∈ Ex S b, w ∉ D) :
    Disjoint (↑(({v} : Finset (Fin n)) ×ˢ D) : Set (Fin n × Fin n))
      ↑(({v} : Finset (Fin n)) ×ˢ Ex S b) := by
  rw [Finset.disjoint_coe, Finset.disjoint_left]
  rintro ⟨u, w⟩ h1 h2
  simp only [Finset.mem_product] at h1 h2
  exact hDE w h2.2 h1.2

lemma dep_Cy (v : Fin n) : Modal.Random.DependsOn (Cy D S r b v) ↑(blk D S r b v) :=
  ((Modal.S217.dep_allEq _ _).and ((Modal.S217.dep_allEq _ _).and
    (Modal.S217.dep_allEq _ _))).mono
    (Set.union_subset (sub_blk1 v) (Set.union_subset (sub_blk2 v) (sub_blk3 v)))

lemma CZ_false (v : Fin n) : CZ false D S r b v =
    fun x => ∀ i ∈ ({v} : Finset (Fin n)) ×ˢ D, x i = false := by
  funext x; simp [CZ]

lemma CZ_true (v : Fin n) : CZ true D S r b v =
    fun x => (∀ i ∈ ({v} : Finset (Fin n)) ×ˢ D, x i = false) ∧
      ((∀ i ∈ ({(r, v)} : Finset (Fin n × Fin n)), x i = false) ∨
        ∀ i ∈ ({v} : Finset (Fin n)) ×ˢ Ex S b, x i = false) := by
  funext x; simp [CZ]

lemma dep_CZ (f : Bool) (v : Fin n) :
    Modal.Random.DependsOn (CZ f D S r b v) ↑(blk D S r b v) := by
  cases f
  · rw [CZ_false]
    exact (Modal.S217.dep_allEq (({v} : Finset (Fin n)) ×ˢ D) false).mono (sub_blk2 v)
  · rw [CZ_true]
    exact ((Modal.S217.dep_allEq _ _).and (s228_dep_or (Modal.S217.dep_allEq _ _)
      (Modal.S217.dep_allEq _ _))).mono (Set.union_subset (sub_blk2 v)
        (Set.union_subset (sub_blk1 v) (sub_blk3 v)))

lemma dep_CT (v : Fin n) : Modal.Random.DependsOn (CT D S r b v) ↑(blk D S r b v) :=
  ((Modal.S217.dep_someTrue _).and (s228_dep_or (Modal.S217.dep_allEq _ _)
    (Modal.S217.dep_someTrue _))).mono
    (Set.union_subset (sub_blk2 v) (Set.union_subset (sub_blk1 v) (sub_blk3 v)))

lemma d13 {v : Fin n} (hv : v ≠ r) :
    Disjoint (↑({(r, v)} : Finset (Fin n × Fin n)) : Set (Fin n × Fin n))
      ↑(({v} : Finset (Fin n)) ×ˢ Ex S b) := by
  rw [Finset.disjoint_coe, Finset.disjoint_left]
  rintro ⟨u, w⟩ h1 h2
  simp only [Finset.mem_singleton, Finset.mem_product, Prod.mk.injEq] at h1 h2
  exact hv (h2.1.symm.trans h1.1)

lemma card_Ex (hb : b ∉ S) : (Ex S b).card = S.card + 1 := by
  unfold Ex; rw [Finset.card_insert_of_notMem hb]

lemma pr_Cy {v : Fin n} (hv : v ≠ r) (hb : b ∉ S) (hDE : ∀ w ∈ Ex S b, w ∉ D) :
    pr (1 / 2) (Cy D S r b v) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ D.card *
      (1 / 2 : ℝ) ^ (S.card + 1) := by
  unfold Cy
  rw [pr_and (Modal.S217.dep_allEq _ _) ((Modal.S217.dep_allEq _ _).and
    (Modal.S217.dep_allEq _ _)) (by
      rw [Set.disjoint_union_right]; exact ⟨d12 hv, d13 hv⟩)]
  rw [pr_and (Modal.S217.dep_allEq _ _) (Modal.S217.dep_allEq _ _) (d23 v hDE)]
  rw [pr_allTrue, pr_allFalse, pr_allFalse]
  simp only [Finset.card_singleton, Finset.card_product, one_mul, card_Ex hb, half_sub, pow_one]
  ring

lemma pr_CZ (f : Bool) {v : Fin n} (hv : v ≠ r) (hb : b ∉ S) (hDE : ∀ w ∈ Ex S b, w ∉ D) :
    pr (1 / 2) (CZ f D S r b v) = (1 / 2 : ℝ) ^ D.card * (if f then hh S.card else 1) := by
  cases f
  · rw [CZ_false, pr_allFalse]
    simp only [Finset.card_singleton, Finset.card_product, one_mul, half_sub]
    simp
  · rw [CZ_true]
    rw [pr_and (Modal.S217.dep_allEq _ _) (s228_dep_or (Modal.S217.dep_allEq _ _)
      (Modal.S217.dep_allEq _ _)) (by
        rw [Set.disjoint_union_right]; exact ⟨(d12 hv).symm, d23 v hDE⟩)]
    rw [s228_pr_or (Modal.S217.dep_allEq _ _) (Modal.S217.dep_allEq _ _) (d13 hv)]
    rw [pr_allFalse, pr_allFalse, pr_allFalse]
    simp only [Finset.card_singleton, Finset.card_product, one_mul, card_Ex hb, half_sub, pow_one,
      hh, ite_true]
    ring

lemma pr_CT {v : Fin n} (hv : v ≠ r) (hb : b ∉ S) (hDE : ∀ w ∈ Ex S b, w ∉ D) :
    pr (1 / 2) (CT D S r b v) = (1 - (1 / 2 : ℝ) ^ D.card) *
      (1 - (1 / 2 : ℝ) ^ (S.card + 2)) := by
  unfold CT
  rw [pr_and (Modal.S217.dep_someTrue _) (s228_dep_or (Modal.S217.dep_allEq _ _)
    (Modal.S217.dep_someTrue _)) (by
      rw [Set.disjoint_union_right]; exact ⟨(d12 hv).symm, d23 v hDE⟩)]
  rw [s228_pr_or (Modal.S217.dep_allEq _ _) (Modal.S217.dep_someTrue _) (d13 hv)]
  rw [pr_someTrue, pr_allFalse, pr_someTrue]
  simp only [Finset.card_singleton, Finset.card_product, one_mul, card_Ex hb, half_sub, pow_one]
  ring

/-- **The probability of the event.** -/
lemma s232_pr_Ev (fD fE : Bool) (hc : c ∈ D) (hr : r ∉ D) (hbD : b ∉ D) (hrb : r ≠ b)
    (hS : S ⊆ Rest D r b) :
    pr (1 / 2) (Ev fD fE D S c r b) = s232f fD fE n D.card S.card := by
  classical
  have hbS : b ∉ S := fun h => (mem_Rest.1 (hS h)).2.1 rfl
  have hSD : ∀ v ∈ S, v ∉ D := fun v hv => (mem_Rest.1 (hS hv)).2.2
  have hDE : ∀ w ∈ Ex S b, w ∉ D := fun w hw => by
    rcases mem_Ex.1 hw with rfl | hw
    · exact hbD
    · exact hSD w hw
  have hcr : c ≠ r := fun h => hr (h ▸ hc)
  have hcb : c ≠ b := fun h => hbD (h ▸ hc)
  have hbr : b ≠ r := fun h => hrb h.symm
  -- the points of the four groups
  have hDc : ∀ d ∈ D.erase c, d ≠ r ∧ d ≠ c ∧ d ≠ b ∧ d ∈ D := fun d hd => by
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hd
    exact ⟨fun h => hr (h ▸ h2), h1, fun h => hbD (h ▸ h2), h2⟩
  have hSp : ∀ v ∈ S, v ≠ r ∧ v ≠ c ∧ v ≠ b ∧ v ∉ D := fun v hv =>
    ⟨(mem_Rest.1 (hS hv)).1, fun h => hSD v hv (h ▸ hc), (mem_Rest.1 (hS hv)).2.1, hSD v hv⟩
  have hTp : ∀ v ∈ Rest D r b \ S, v ≠ r ∧ v ≠ c ∧ v ≠ b ∧ v ∉ D ∧ v ∉ S := fun v hv => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hv
    obtain ⟨h3, h4, h5⟩ := mem_Rest.1 h1
    exact ⟨h3, fun h => h5 (h ▸ hc), h4, h5, h2⟩
  have hdZ : ∀ d ∈ D.erase c, Modal.Random.DependsOn (CZ fD D S r b d) ↑(blk D S r b d) :=
    fun d _ => dep_CZ fD d
  have hdS : ∀ v ∈ S, Modal.Random.DependsOn (CZ fE D S r b v) ↑(blk D S r b v) :=
    fun v _ => dep_CZ fE v
  have hdT : ∀ v ∈ Rest D r b \ S, Modal.Random.DependsOn (CT D S r b v) ↑(blk D S r b v) :=
    fun v _ => dep_CT v
  have hFZ := DependsOn.forall_finset (D.erase c) _ _ hdZ
  have hFS := DependsOn.forall_finset S _ _ hdS
  have hFT := DependsOn.forall_finset (Rest D r b \ S) _ _ hdT
  unfold Ev
  rw [pr_and (dep_Cy c) ((dep_Cy b).and (hFZ.and (hFS.and hFT))) (by
    simp only [Set.disjoint_union_right, Set.disjoint_iUnion₂_right]
    exact ⟨blk_disj hcb hcr hbr, fun d hd => blk_disj (hDc d hd).2.1.symm hcr (hDc d hd).1,
      fun v hv => blk_disj (hSp v hv).2.1.symm hcr (hSp v hv).1,
      fun v hv => blk_disj (hTp v hv).2.1.symm hcr (hTp v hv).1⟩)]
  rw [pr_and (dep_Cy b) (hFZ.and (hFS.and hFT)) (by
    simp only [Set.disjoint_union_right, Set.disjoint_iUnion₂_right]
    exact ⟨fun d hd => blk_disj (hDc d hd).2.2.1.symm hbr (hDc d hd).1,
      fun v hv => blk_disj (hSp v hv).2.2.1.symm hbr (hSp v hv).1,
      fun v hv => blk_disj (hTp v hv).2.2.1.symm hbr (hTp v hv).1⟩)]
  rw [pr_and hFZ (hFS.and hFT) (by
    simp only [Set.disjoint_union_right, Set.disjoint_iUnion₂_right, Set.disjoint_iUnion₂_left]
    exact ⟨fun v hv d hd => blk_disj (fun h => (hSp v hv).2.2.2 (h ▸ (hDc d hd).2.2.2))
        (hDc d hd).1 (hSp v hv).1,
      fun v hv d hd => blk_disj (fun h => (hTp v hv).2.2.2.1 (h ▸ (hDc d hd).2.2.2))
        (hDc d hd).1 (hTp v hv).1⟩)]
  rw [pr_and hFS hFT (by
    simp only [Set.disjoint_iUnion₂_right, Set.disjoint_iUnion₂_left]
    exact fun v' hv' v hv => blk_disj (fun h => (hTp v' hv').2.2.2.2 (h ▸ hv))
        (hSp v hv).1 (hTp v' hv').1)]
  rw [pr_forall_finset _ _ _ hdZ (fun d hd d' hd' h => blk_disj h (hDc d hd).1 (hDc d' hd').1),
    pr_forall_finset _ _ _ hdS (fun v hv v' hv' h => blk_disj h (hSp v hv).1 (hSp v' hv').1),
    pr_forall_finset _ _ _ hdT (fun v hv v' hv' h => blk_disj h (hTp v hv).1 (hTp v' hv').1)]
  rw [pr_Cy hcr hbS hDE, pr_Cy hbr hbS hDE,
    Finset.prod_congr rfl (fun d hd => pr_CZ fD (hDc d hd).1 hbS hDE),
    Finset.prod_congr rfl (fun v hv => pr_CZ fE (hSp v hv).1 hbS hDE),
    Finset.prod_congr rfl (fun v hv => pr_CT (hTp v hv).1 hbS hDE)]
  simp only [Finset.prod_const, Finset.card_erase_of_mem hc, Finset.card_sdiff_of_subset hS,
    card_Rest hr hbD hrb, s232f]
  obtain ⟨k, hk⟩ : ∃ k, D.card = k + 1 := ⟨D.card - 1, by
    have := Finset.card_pos.2 ⟨c, hc⟩; omega⟩
  have h4 : ∀ m : ℕ, (1 / 4 : ℝ) ^ m = (1 / 2) ^ m * (1 / 2) ^ m := fun m => by
    rw [← mul_pow]; norm_num
  rw [hk, show k + 1 - 1 = k by omega, h4]
  simp only [mul_pow]
  cases fD <;> cases fE <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> ring

end probs

/-! ### The union bound -/

/-- The summand `e^{υ}_{k,m}` of S232(b), written with `j = m - 1 = |E \ {y_B}|`: with both flags
it is `e^{υ₁}`, with `fD` alone `e^{υ₂}`, with `fE` alone `e^{υ₃}`. -/
noncomputable def s232e (fD fE : Bool) (n k j : ℕ) : ℝ :=
  (n.choose k : ℝ) * k * ((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ) *
    (1 / 2 : ℝ) ^ (k ^ 2 + k + 2) * (1 / 4 : ℝ) ^ (j + 1) * ((n - k - 2).choose j : ℝ) *
    (1 / 2 : ℝ) ^ (k * j) * (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - 2 - j) *
    (1 - (1 / 2 : ℝ) ^ (j + 2)) ^ (n - k - 2 - j) *
    (if fD then hh j ^ (k - 1) else 1) * (if fE then hh j ^ j else 1)

/-- The sum for one quadruple. -/
noncomputable def s232g (fD fE : Bool) (n k : ℕ) : ℝ :=
  ∑ j ∈ range (n - k - 2 + 1), ((n - k - 2).choose j : ℝ) * s232f fD fE n k j

lemma s232e_sum (fD fE : Bool) (n k : ℕ) : ∑ j ∈ range (n - k - 2 + 1), s232e fD fE n k j =
    (n.choose k : ℝ) * k * ((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ) * s232g fD fE n k := by
  unfold s232g s232e s232f
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma s232_sum_S (fD fE : Bool) {D : Finset (Fin n)} {c r b : Fin n} (hc : c ∈ D) (hr : r ∉ D)
    (hb : b ∉ D) (hrb : r ≠ b) :
    ∑ S ∈ (Rest D r b).powerset, pr (1 / 2) (Ev fD fE D S c r b) = s232g fD fE n D.card := by
  rw [Finset.sum_congr rfl fun S hS =>
    s232_pr_Ev fD fE hc hr hb hrb (Finset.mem_powerset.1 hS)]
  rw [Finset.sum_powerset_apply_card (s232f fD fE n D.card), card_Rest hr hb hrb]
  unfold s232g
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [nsmul_eq_mul]

/-- The admissible quadruples `(D, y_C, r, y_B)`. -/
noncomputable def Quad (n : ℕ) : Finset (Finset (Fin n) × Fin n × Fin n × Fin n) :=
  univ.filter fun t => t.2.1 ∈ t.1 ∧ t.2.2.1 ∉ t.1 ∧ t.2.2.2 ∉ t.1 ∧ t.2.2.1 ≠ t.2.2.2

/-- **(a) gives the events**: realising `τ` on a frame in `H` gives a quadruple and a set `S`. -/
theorem s232_realises_ev (fD fE : Bool) {τ : T3} (hc : τ.1 = false) (h0 : tB0 ∈ τ.2)
    (h1 : tB1 ∈ τ.2) (hsub : τ.2 ⊆ s232_five) (hfD : fD = true → tB1e ∉ τ.2)
    (hfE : fE = true → tB0e ∉ τ.2) (E : Config n) (hH : HH (rel E)) (h : Realises τ E) :
    ∃ t ∈ Quad n, ∃ S ∈ (Rest t.1 t.2.2.1 t.2.2.2).powerset,
      Ev fD fE t.1 S t.2.1 t.2.2.1 t.2.2.2 (xs E) := by
  classical
  obtain ⟨V, r, hr⟩ := h
  obtain ⟨hind, hcr, ⟨c, hrc, hcc, hcno⟩, ⟨b, hrb, hbE, hbno⟩, h5, h6, h7⟩ :=
    s232_structure (R := rel E) hH hc h0 h1 hsub hr
  set D : Finset (Fin n) := univ.filter fun u => col V u = true with hD
  have hmem : ∀ u, u ∈ D ↔ col V u = true := fun u => by simp [hD]
  have hf : ∀ {u v : Fin n}, ¬ rel E u v → E u v = false := fun h => by simpa [rel] using h
  have hcD : c ∈ D := (hmem c).2 hcc
  have hrD : r ∉ D := fun h => by rw [hmem, hcr] at h; exact Bool.false_ne_true h
  have hbD : b ∉ D := fun h => by rw [hmem, hbE.1] at h; exact Bool.false_ne_true h
  have hrnE : ¬ InE (rel E) V r := fun h => by
    have := h.2 c hrc
    rw [hcc] at this; exact Bool.false_ne_true this.symm
  have hrb' : r ≠ b := fun h => hrnE (h ▸ hbE)
  have hInE : ∀ w, w ∉ D → (InE (rel E) V w ↔ ∀ d ∈ D, E w d = false) := by
    intro w hw
    have hcw : col V w = false := by
      rw [hmem] at hw; simpa using hw
    constructor
    · intro hE d hd
      refine hf fun hwd => ?_
      have h1 := hE.2 d hwd
      rw [(hmem d).1 hd] at h1
      exact absurd h1 (by simp)
    · intro hE
      refine ⟨hcw, fun d hwd => ?_⟩
      by_contra hc
      have hd : d ∈ D := (hmem d).2 (by simpa using hc)
      rw [rel, hE d hd] at hwd; exact Bool.false_ne_true hwd
  set S : Finset (Fin n) := (Rest D r b).filter fun v => ∀ d ∈ D, E v d = false with hSdef
  have hSR : S ⊆ Rest D r b := Finset.filter_subset _ _
  have hExE : ∀ w ∈ Ex S b, InE (rel E) V w := by
    intro w hw
    rcases mem_Ex.1 hw with rfl | hw
    · exact hbE
    · have := Finset.mem_filter.1 hw
      exact (hInE w (mem_Rest.1 this.1).2.2).2 this.2
  have hEin : ∀ w, InE (rel E) V w → w ∈ Ex S b := by
    intro w hw
    by_cases hwb : w = b
    · exact mem_Ex.2 (Or.inl hwb)
    have hwr : w ≠ r := fun h => hrnE (h ▸ hw)
    have hwD : w ∉ D := fun h => by rw [hmem, hw.1] at h; exact Bool.false_ne_true h
    exact mem_Ex.2 (Or.inr (Finset.mem_filter.2 ⟨mem_Rest.2 ⟨hwr, hwb, hwD⟩, (hInE w hwD).1 hw⟩))
  -- the three kinds of conditions
  have hrowD : ∀ v ∈ D, ∀ i ∈ ({v} : Finset (Fin n)) ×ˢ D, xs E i = false := by
    rintro v hv ⟨u, w⟩ hi
    obtain ⟨hu, hw⟩ := Finset.mem_product.1 hi
    rw [Finset.mem_singleton] at hu; subst hu
    exact hf (hind u w ((hmem u).1 hv) ((hmem w).1 hw))
  have hrowE : ∀ v, InE (rel E) V v → ∀ i ∈ ({v} : Finset (Fin n)) ×ˢ D, xs E i = false := by
    rintro v hv ⟨u, w⟩ hi
    obtain ⟨hu, hw⟩ := Finset.mem_product.1 hi
    rw [Finset.mem_singleton] at hu; subst hu
    have huD : u ∉ D := fun h => by rw [hmem, hv.1] at h; exact Bool.false_ne_true h
    exact (hInE u huD).1 hv w hw
  have hnoE : ∀ v, (∀ w, rel E v w → ¬ InE (rel E) V w) →
      ∀ i ∈ ({v} : Finset (Fin n)) ×ˢ Ex S b, xs E i = false := by
    rintro v hv ⟨u, w⟩ hi
    obtain ⟨hu, hw⟩ := Finset.mem_product.1 hi
    rw [Finset.mem_singleton] at hu; subst hu
    exact hf fun h => hv w h (hExE w hw)
  have hsing : ∀ v, rel E r v → ∀ i ∈ ({(r, v)} : Finset (Fin n × Fin n)), xs E i = true := by
    intro v hv i hi
    rw [Finset.mem_singleton] at hi; subst hi
    exact hv
  have hsing' : ∀ v, ¬ rel E r v →
      ∀ i ∈ ({(r, v)} : Finset (Fin n × Fin n)), xs E i = false := by
    intro v hv i hi
    rw [Finset.mem_singleton] at hi; subst hi
    exact hf hv
  refine ⟨(D, c, r, b), ?_, S, Finset.mem_powerset.2 hSR, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Quad, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hcD, hrD, hbD, hrb'⟩
  · exact ⟨hsing c hrc, hrowD c hcD, hnoE c hcno⟩
  · exact ⟨hsing b hrb, hrowE b hbE, hnoE b hbno⟩
  · intro d hd
    have hdD := (Finset.mem_erase.1 hd).2
    refine ⟨hrowD d hdD, fun hfl => ?_⟩
    by_cases hrd : rel E r d
    · exact Or.inr (hnoE d (h6 (hfD hfl) d hrd ((hmem d).1 hdD)))
    · exact Or.inl (hsing' d hrd)
  · intro v hv
    have hvE := hExE v (mem_Ex.2 (Or.inr hv))
    refine ⟨hrowE v hvE, fun hfl => ?_⟩
    by_cases hrv : rel E r v
    · exact Or.inr (hnoE v (h7 (hfE hfl) v hrv hvE))
    · exact Or.inl (hsing' v hrv)
  · intro v hv
    obtain ⟨hv1, hv2⟩ := Finset.mem_sdiff.1 hv
    have hvD : v ∉ D := (mem_Rest.1 hv1).2.2
    have hvnE : ¬ InE (rel E) V v := fun h =>
      hv2 (Finset.mem_filter.2 ⟨hv1, (hInE v hvD).1 h⟩)
    refine ⟨?_, ?_⟩
    · have : ¬ ∀ d ∈ D, E v d = false := fun h => hv2 (Finset.mem_filter.2 ⟨hv1, h⟩)
      push Not at this
      obtain ⟨d, hd, hvd⟩ := this
      exact ⟨(v, d), Finset.mem_product.2 ⟨Finset.mem_singleton_self v, hd⟩,
        by simpa [xs] using hvd⟩
    · by_cases hrv : rel E r v
      · right
        have hcv : col V v = false := by rw [hmem] at hvD; simpa using hvD
        obtain ⟨w, hvw, hwE⟩ := h5 v hrv hcv hvnE
        exact ⟨(v, w), Finset.mem_product.2 ⟨Finset.mem_singleton_self v, hEin w hwE⟩, hvw⟩
      · exact Or.inl (hsing' v hrv)

/-- Counting the quadruples. -/
lemma s232_count (n : ℕ) (g : ℕ → ℝ) : ∑ t ∈ Quad n, g t.1.card =
    ∑ k ∈ Icc 1 n, (n.choose k : ℝ) * k * ((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ) * g k := by
  classical
  have htrip : ∀ D : Finset (Fin n),
      (univ.filter fun p : Fin n × Fin n × Fin n => p.1 ∈ D ∧ p.2.1 ∉ D ∧ p.2.2 ∉ D ∧
        p.2.1 ≠ p.2.2).card = D.card * ((n - D.card) * (n - D.card - 1)) := by
    intro D
    have : (univ.filter fun p : Fin n × Fin n × Fin n => p.1 ∈ D ∧ p.2.1 ∉ D ∧ p.2.2 ∉ D ∧
        p.2.1 ≠ p.2.2) = D ×ˢ Dᶜ.offDiag := by
      ext p; simp [Finset.mem_offDiag]
    rw [this, Finset.card_product, Finset.offDiag_card, Finset.card_compl, Fintype.card_fin]
    rw [Nat.mul_sub (n - D.card) (n - D.card) 1, mul_one]
  unfold Quad
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hinner : ∀ D : Finset (Fin n), ∑ p : Fin n × Fin n × Fin n,
      (if p.1 ∈ D ∧ p.2.1 ∉ D ∧ p.2.2 ∉ D ∧ p.2.1 ≠ p.2.2 then g D.card else 0) =
      ((D.card * ((n - D.card) * (n - D.card - 1)) : ℕ) : ℝ) * g D.card := by
    intro D
    rw [← Finset.sum_filter, Finset.sum_const, htrip D, nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun D _ => hinner D]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun D : Finset (Fin n) => D.card)
    (t := range (n + 1)) (fun D _ => by
      simp only [Finset.mem_range]
      have := Finset.card_le_univ D
      simp only [Fintype.card_fin] at this
      omega)]
  have hfib : ∀ k ∈ range (n + 1), ∑ D ∈ univ.filter (fun D : Finset (Fin n) => D.card = k),
      ((D.card * ((n - D.card) * (n - D.card - 1)) : ℕ) : ℝ) * g D.card =
      (n.choose k : ℝ) * k * ((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ) * g k := by
    intro k _
    have hterm : ∀ D ∈ univ.filter (fun D : Finset (Fin n) => D.card = k),
        ((D.card * ((n - D.card) * (n - D.card - 1)) : ℕ) : ℝ) * g D.card =
          ((k * ((n - k) * (n - k - 1)) : ℕ) : ℝ) * g k := by
      intro D hD
      rw [(Finset.mem_filter.1 hD).2]
    have hcard : (univ.filter (fun D : Finset (Fin n) => D.card = k)).card = n.choose k := by
      have : univ.filter (fun D : Finset (Fin n) => D.card = k) = powersetCard k univ := by
        ext D; simp [Finset.mem_powersetCard]
      rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]
    push_cast
    ring
  rw [Finset.sum_congr rfl hfib]
  symm
  refine Finset.sum_subset (fun k hk => by
    rw [Finset.mem_Icc] at hk; exact Finset.mem_range.2 (by omega)) fun k hk hnk => ?_
  have : k = 0 := by
    rw [Finset.mem_range] at hk; rw [Finset.mem_Icc] at hnk; omega
  subst this
  simp

/-- **S232(b)**, the union bound, for a type `τ = (0,T)` with `B₀, B₁ ∈ T ⊆ {A,B₀,B₁,B₀ᵉ,B₁ᵉ}`;
the flag `fD` may be set if `B₁ᵉ ∉ T`, the flag `fE` if `B₀ᵉ ∉ T`. -/
theorem s232_union (fD fE : Bool) {τ : T3} (hc : τ.1 = false) (h0 : tB0 ∈ τ.2)
    (h1 : tB1 ∈ τ.2) (hsub : τ.2 ⊆ s232_five) (hfD : fD = true → tB1e ∉ τ.2)
    (hfE : fE = true → tB0e ∉ τ.2) (n : ℕ) :
    prob (1 / 2) (fun E : Config n => Realises τ E) ≤
      (n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (n - 2) +
        ∑ k ∈ Icc 1 n, ∑ j ∈ range (n - k - 2 + 1), s232e fD fE n k j := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set B : (Finset (Fin n) × Fin n × Fin n × Fin n) → Config n → Prop := fun t E =>
    ∃ S ∈ (Rest t.1 t.2.2.1 t.2.2.2).powerset, Ev fD fE t.1 S t.2.1 t.2.2.1 t.2.2.2 (xs E)
  have hB : ∀ t ∈ Quad n, prob (1 / 2) (B t) ≤ s232g fD fE n t.1.card := by
    intro t ht
    obtain ⟨D, c, r, b⟩ := t
    simp only [Quad, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨hcD, hr, hb, hrb⟩ := ht
    refine (prob_exists_le hp hp1 _ _).trans (le_of_eq ?_)
    rw [← s232_sum_S fD fE hcD hr hb hrb]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [prob_eq_pr]
    exact pr_congr fun x => Iff.rfl
  calc prob (1 / 2) (fun E : Config n => Realises τ E)
      ≤ prob (1 / 2) (fun E : Config n => ¬ HH (rel E) ∨ ∃ t ∈ Quad n, B t E) := by
        refine prob_mono hp hp1 fun E h => ?_
        by_cases hH : HH (rel E)
        · exact Or.inr (s232_realises_ev fD fE hc h0 h1 hsub hfD hfE E hH h)
        · exact Or.inl hH
    _ ≤ prob (1 / 2) (fun E : Config n => ¬ HH (rel E)) +
          prob (1 / 2) (fun E : Config n => ∃ t ∈ Quad n, B t E) := prob_or_le hp hp1 _ _
    _ ≤ (n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (n - 2) + ∑ t ∈ Quad n, s232g fD fE n t.1.card := by
        refine add_le_add (s228_prob_notH n) ?_
        exact (prob_exists_le hp hp1 _ _).trans (Finset.sum_le_sum hB)
    _ = _ := by
        congr 1
        rw [Finset.sum_congr rfl fun k _ => s232e_sum fD fE n k]
        exact s232_count n _


end Modal.S232
