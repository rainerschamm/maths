import Maths.Random.S184Prob

/-!
# S187C, part 1: the configurations with the tiny cluster `P_t` (a tiny-hosted point with a source)

Theorem 187 (monograph chapter 6, `\stno{187}`) when the tiny-hosted point `t` has a source `Y`.
Let `RF` be `ℱ` without `t` and its hosts, on `Option (Fin k)`, with a scheme `sc` of Theorem 184,
and `RP` the frame `ℱ` without the hosts on `Option (Fin (k+1))`, `t` being `Fin.last k`
(`S187cExt`: `RP` agrees with `RF` on the old points, every old point sees `t`, and `t` sees
every old point but `Y`; the loop of `t` is arbitrary).

The configurations are those of the scheme together with a cluster `P_t = ω (last)` of `j`
points. The event `G⁺_ω` (`s187cGood`): no arrow where `RP` has none (so `P_t` sends no arrow into
`P_Y`, and `P_t` is independent if `t` has no loop); every requirement of the scheme ((R2) for
every old point, (R3) for every point with a D-child) where it applies (for `RP`; so (R2) for `Y`
does not apply to the points of `P_t`); and the book's (R2) for `t` *only for the points of the
clusters*: every point of a cluster of a point that sees `t` sends an arrow into `P_t`. There is
no requirement of the outside points concerning `P_t` (the book: "The outside points have no
requirement concerning `P_t`").

Here: the data (`s187cD`), the characterisation of `Z(P_c)` and `D(P_Y)` (`s187c_Z_iff`,
`s187c_D_iff`), Lemma A(a) (`s187c_uniq`: `P_t` is `Z(P_Y)` minus the clusters of `N_Y`, which
needs that `Y` has no Z-child), the validity (`s187c_valid`), and the forbidden arrows
(`s187c_A_eq`, `s187c_card_A`).
-/

namespace Modal.Random

open Finset

variable {n k : ℕ}

/-- `ℱ` without the hosts, compared with `ℱ` without `t` and its hosts. -/
structure S187cExt (RF : Option (Fin k) → Option (Fin k) → Prop)
    (RP : Option (Fin (k + 1)) → Option (Fin (k + 1)) → Prop) (Y : Fin k) : Prop where
  cc : ∀ a b : Fin k, RP (some a.castSucc) (some b.castSucc) ↔ RF (some a) (some b)
  cl : ∀ a : Fin k, RP (some a.castSucc) (some (Fin.last k))
  lc : ∀ b : Fin k, RP (some (Fin.last k)) (some b.castSucc) ↔ b ≠ Y

/-- The sizes: the old sizes and `j` for `P_t`. -/
def s187cS (j : ℕ) (kk : Fin k → ℕ) : Fin (k + 1) → ℕ := Fin.lastCases j kk

@[simp] lemma s187cS_last (j : ℕ) (kk : Fin k → ℕ) : s187cS j kk (Fin.last k) = j := by
  simp [s187cS]

@[simp] lemma s187cS_cs (j : ℕ) (kk : Fin k → ℕ) (c : Fin k) : s187cS j kk c.castSucc = kk c := by
  simp [s187cS]

/-- The requirements: those of the scheme, on the old points. -/
noncomputable def s187cRq (sc : S184Scheme k) (r : Fin (s184R sc)) : Fin (k + 1) × Bool :=
  ((s184rq sc r).1.castSucc, (s184rq sc r).2)

lemma s187c_rq_inj (sc : S184Scheme k) : Function.Injective (s187cRq sc) := by
  intro r r' h
  simp only [s187cRq, Prod.mk.injEq, Fin.castSucc_inj] at h
  exact s184_rq_inj sc (Prod.ext h.1 h.2)

lemma s187c_rq_surj (sc : S184Scheme k) {tb : Fin k × Bool} (h : tb.2 = true ∨ sc.HasD tb.1) :
    ∃ r, s187cRq sc r = (tb.1.castSucc, tb.2) := by
  obtain ⟨r, hr⟩ := s184_rq_surj sc h
  exact ⟨r, by simp [s187cRq, hr]⟩

/-- The old clusters. -/
def s187cRes (ω : Fin (k + 1) → Finset (Fin n)) : Fin k → Finset (Fin n) := fun c => ω c.castSucc

/-- **The event `G⁺_ω`.** -/
def s187cGood (RP : Option (Fin (k + 1)) → Option (Fin (k + 1)) → Prop) [DecidableRel RP]
    (sc : S184Scheme k) (ω : Fin (k + 1) → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ s184A RP ω, x i = false) ∧
  (∀ u r, s184App RP ω u (s187cRq sc r) → ∃ i ∈ s062H (s187cRq sc) ω u r, x i = true) ∧
  (∀ c, RP (some c) (some (Fin.last k)) → ∀ u ∈ ω c, ∃ w ∈ ω (Fin.last k), x (u, w) = true)

/-- **The data** with sizes `s`. -/
noncomputable def s187cD (RP : Option (Fin (k + 1)) → Option (Fin (k + 1)) → Prop)
    [DecidableRel RP] (sc : S184Scheme k) (n : ℕ) (s : Fin (k + 1) → ℕ) :
    S062Data n (k + 1) (s184R sc) where
  s := s
  a0 := sc.s.castSucc
  rq := s187cRq sc
  A := s184A RP
  Good := s187cGood RP sc

section facts

variable {RF : Option (Fin k) → Option (Fin k) → Prop} [DecidableRel RF]
variable {RP : Option (Fin (k + 1)) → Option (Fin (k + 1)) → Prop} [DecidableRel RP]
variable {sc : S184Scheme k} {Y : Fin k}

lemma s187c_res_mem {s : Fin (k + 1) → ℕ} {ω : Fin (k + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n s) : s187cRes ω ∈ s062Cfg n (fun c => s c.castSucc) := by
  obtain ⟨h1, h2⟩ := s062_mem_cfg.1 hω
  refine s062_mem_cfg.2 ⟨fun a => h1 _, fun a b hab => h2 _ _ ?_⟩
  exact fun h => hab (Fin.castSucc_injective _ h)

/-- `Z(P_c)` for an old point `c`: the clusters of the points that miss `c`. -/
lemma s187c_Z_iff {s : Fin (k + 1) → ℕ} {ω : Fin (k + 1) → Finset (Fin n)}
    (_hω : ω ∈ s062Cfg n s) {x : Fin n × Fin n → Bool} (hG : s187cGood RP sc ω x) (c : Fin k)
    (u : Fin n) :
    (∀ v ∈ ω c.castSucc, x (u, v) = false) ↔ ∃ d, ¬ RP (some d) (some c.castSucc) ∧ u ∈ ω d := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨r, hr⟩ := s187c_rq_surj sc (tb := (c, true)) (Or.inl rfl)
    have happ : s184App RP ω u (s187cRq sc r) := by
      intro d hd; rw [hr]; simp only [↓reduceIte]
      by_contra hn; exact hc d hn hd
    obtain ⟨i, hi, hx⟩ := hG.2.1 u r happ
    simp only [s062H, hr, ↓reduceIte, mem_product, mem_singleton] at hi
    have := h i.2 hi.2
    rw [show i = (u, i.2) from Prod.ext hi.1 rfl, this] at hx
    exact Bool.false_ne_true hx
  · rintro ⟨d, hd, hu⟩ v hv
    exact hG.1 _ (s184_mem_A.2 ⟨d, c.castSucc, hd, hu, hv⟩)

/-- `D(P_Y')` for an old point `Y'` with a D-child. -/
lemma s187c_D_iff {s : Fin (k + 1) → ℕ} {ω : Fin (k + 1) → Finset (Fin n)}
    (_hω : ω ∈ s062Cfg n s) {x : Fin n × Fin n → Bool} (hG : s187cGood RP sc ω x) {Y' : Fin k}
    (hY : sc.HasD Y') (u : Fin n) :
    (∀ v ∈ ω Y'.castSucc, x (v, u) = false) ↔
      ∃ d, ¬ RP (some Y'.castSucc) (some d) ∧ u ∈ ω d := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨r, hr⟩ := s187c_rq_surj sc (tb := (Y', false)) (Or.inr hY)
    have happ : s184App RP ω u (s187cRq sc r) := by
      intro d hd; rw [hr]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_contra hn; exact hc d hn hd
    obtain ⟨i, hi, hx⟩ := hG.2.1 u r happ
    simp only [s062H, hr, Bool.false_eq_true, ↓reduceIte, mem_product, mem_singleton] at hi
    have := h i.1 hi.1
    rw [show i = (i.1, u) from Prod.ext rfl hi.2, this] at hx
    exact Bool.false_ne_true hx
  · rintro ⟨d, hd, hu⟩ v hv
    exact hG.1 _ (s184_mem_A.2 ⟨Y'.castSucc, d, hd, hv, hu⟩)

/-- A cluster `c` that is the only cluster outside `O` missing `Y'` is `Z(P_Y')` minus the
clusters in `O`. -/
lemma s187c_key_Z {s : Fin (k + 1) → ℕ} {ω : Fin (k + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n s) {x : Fin n × Fin n → Bool} (hG : s187cGood RP sc ω x) (Y' : Fin k)
    (c : Fin (k + 1)) (hc : ¬ RP (some c) (some Y'.castSucc)) :
    ω c = univ.filter fun u => (∀ v ∈ ω Y'.castSucc, x (u, v) = false) ∧
      ∀ d, d ≠ c → ¬ RP (some d) (some Y'.castSucc) → u ∉ ω d := by
  ext u
  simp only [mem_filter, mem_univ, true_and]
  rw [s187c_Z_iff hω hG Y']
  constructor
  · intro hu
    exact ⟨⟨c, hc, hu⟩, fun d hdc _ hd => hdc (s184_eq_of_mem hω hd hu)⟩
  · rintro ⟨⟨d, hd, hu⟩, hno⟩
    by_cases hdc : d = c
    · exact hdc ▸ hu
    · exact absurd hu (hno d hdc hd)

lemma s187c_key_D {s : Fin (k + 1) → ℕ} {ω : Fin (k + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n s) {x : Fin n × Fin n → Bool} (hG : s187cGood RP sc ω x) {Y' : Fin k}
    (hY : sc.HasD Y') (c : Fin (k + 1)) (hc : ¬ RP (some Y'.castSucc) (some c)) :
    ω c = univ.filter fun u => (∀ v ∈ ω Y'.castSucc, x (v, u) = false) ∧
      ∀ d, d ≠ c → ¬ RP (some Y'.castSucc) (some d) → u ∉ ω d := by
  ext u
  simp only [mem_filter, mem_univ, true_and]
  rw [s187c_D_iff hω hG hY]
  constructor
  · intro hu
    exact ⟨⟨c, hc, hu⟩, fun d hdc _ hd => hdc (s184_eq_of_mem hω hd hu)⟩
  · rintro ⟨⟨d, hd, hu⟩, hno⟩
    by_cases hdc : d = c
    · exact hdc ▸ hu
    · exact absurd hu (hno d hdc hd)

omit [DecidableRel RF] in
/-- **Lemma A(a)**: a good configuration is determined by its seed set (`Y` without a Z-child). -/
theorem s187c_uniq (hsc : S184IsScheme RF sc) (hX : S187cExt RF RP Y) (hYZ : ¬ sc.HasZ Y)
    {s : Fin (k + 1) → ℕ} {ω ω' : Fin (k + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n s) (hω' : ω' ∈ s062Cfg n s) {x : Fin n × Fin n → Bool}
    (hG : s187cGood RP sc ω x) (hG' : s187cGood RP sc ω' x)
    (hs : ω sc.s.castSucc = ω' sc.s.castSucc) : ω = ω' := by
  classical
  -- the old clusters
  have hold : ∀ t : Fin k, ω t.castSucc = ω' t.castSucc := by
    intro t
    induction h : sc.dep t using Nat.strong_induction_on generalizing t with
    | _ d ih =>
    by_cases ht : t = sc.s
    · rw [ht]; exact hs
    have IH : ∀ c, (c = sc.s ∨ sc.dep c < sc.dep t) → ω c.castSucc = ω' c.castSucc := by
      rintro c (rfl | hc)
      · exact hs
      · exact ih _ (h ▸ hc) c rfl
    set Y' := sc.par t with hYdef
    have hY : ω Y'.castSucc = ω' Y'.castSucc := IH Y' (Or.inr (hsc.dep_lt ht))
    cases hz : sc.zk t
    · -- `t` is the D-child of `Y'`
      have hD : sc.HasD Y' := ⟨t, ht, rfl, hz⟩
      have hoth : ∀ c, c ≠ t.castSucc → ¬ RP (some Y'.castSucc) (some c) → ω c = ω' c := by
        intro c hct hc
        induction c using Fin.lastCases with
        | last => exact absurd (hX.cl Y') hc
        | cast c =>
          rw [hX.cc] at hc
          have hct' : c ≠ t := fun e => hct (by rw [e])
          rcases hsc.absent hc with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · exact IH c (Or.inl h2)
          · exact absurd (hsc.uniq h1 ht (h3.trans hYdef) (h2.trans hz.symm)) hct'
          · refine IH c (Or.inr ((hsc.dep_lt h1).trans_eq' ?_ |>.trans (hsc.dep_lt ht)))
            rw [h3]
      have hc : ¬ RP (some Y'.castSucc) (some t.castSucc) := by
        rw [hX.cc]; exact hsc.ownD ht hz
      rw [s187c_key_D hω hG hD _ hc, s187c_key_D hω' hG' hD _ hc, hY]
      congr 1; ext u
      refine and_congr_right fun _ => forall_congr' fun c => ?_
      refine forall_congr' fun hct => forall_congr' fun hc => ?_
      rw [hoth c hct hc]
    · -- `t` is the Z-child of `Y'`
      have hYY : Y' ≠ Y := fun e => hYZ ⟨t, ht, e ▸ rfl, hz⟩
      have hoth : ∀ c, c ≠ t.castSucc → ¬ RP (some c) (some Y'.castSucc) → ω c = ω' c := by
        intro c hct hc
        induction c using Fin.lastCases with
        | last => exact absurd ((hX.lc Y').2 hYY) hc
        | cast c =>
          rw [hX.cc] at hc
          have hct' : c ≠ t := fun e => hct (by rw [e])
          rcases hsc.absent hc with ⟨h1, -⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · exact IH c (Or.inl h1)
          · refine IH c (Or.inr ((hsc.dep_lt h1).trans_eq' ?_ |>.trans (hsc.dep_lt ht)))
            rw [h3]
          · exact absurd (hsc.uniq h1 ht (h3.trans hYdef) (h2.trans hz.symm)) hct'
      have hc : ¬ RP (some t.castSucc) (some Y'.castSucc) := by
        rw [hX.cc]; exact hsc.ownZ ht hz
      rw [s187c_key_Z hω hG Y' _ hc, s187c_key_Z hω' hG' Y' _ hc, hY]
      congr 1; ext u
      refine and_congr_right fun _ => forall_congr' fun c => ?_
      refine forall_congr' fun hct => forall_congr' fun hc => ?_
      rw [hoth c hct hc]
  funext c
  induction c using Fin.lastCases with
  | cast c => exact hold c
  | last =>
    have hc : ¬ RP (some (Fin.last k)) (some Y.castSucc) := by
      rw [hX.lc]; exact fun h => h rfl
    rw [s187c_key_Z hω hG Y _ hc, s187c_key_Z hω' hG' Y _ hc, hold Y]
    congr 1; ext u
    refine and_congr_right fun _ => forall_congr' fun c => ?_
    refine forall_congr' fun hct => forall_congr' fun _ => ?_
    induction c using Fin.lastCases with
    | last => exact absurd rfl hct
    | cast c => rw [hold c]

omit [DecidableRel RF] in
/-- **The data are valid** (in the sense of `S062Data.Valid`). -/
theorem s187c_valid (hsc : S184IsScheme RF sc) (hX : S187cExt RF RP Y) (hYZ : ¬ sc.HasZ Y)
    (n : ℕ) (s : Fin (k + 1) → ℕ) : (s187cD RP sc n s).Valid where
  rq_inj := s187c_rq_inj sc
  A_sub := by
    intro ω _ i hi
    obtain ⟨u, v⟩ := i
    obtain ⟨a, b, -, ha, hb⟩ := s184_mem_A.1 hi
    exact mem_product.2 ⟨s062_sub_U ω a ha, s062_sub_U ω b hb⟩
  ind_sub := by
    intro ω _ i hi
    obtain ⟨u, v⟩ := i
    obtain ⟨hu, hv⟩ := mem_product.1 hi
    refine s184_mem_A.2 ⟨sc.s.castSucc, sc.s.castSucc, ?_, hu, hv⟩
    rw [hX.cc]; exact hsc.seed
  good_A := fun ω _ x hG => hG.1
  good_E := by
    intro ω _ x hG v hv r
    exact hG.2.1 v r fun c hc => absurd (s062_sub_U ω c hc) hv
  uniq := fun ω hω ω' hω' x hG hG' hs => s187c_uniq hsc hX hYZ hω hω' hG hG' hs
  close := by
    intro ω hω u hu w hw
    refine ⟨fun hU => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
    · obtain ⟨a, b, -, ha, -⟩ := s184_mem_A.1 h
      exact hU (s062_sub_U ω a ha)
    · obtain ⟨a, b, -, -, hb⟩ := s184_mem_A.1 h
      exact hU (s062_sub_U ω b hb)
    · by_contra hc
      push Not at hc
      obtain ⟨h1, h2⟩ := hc
      obtain ⟨a, b, hab, ha, hb⟩ := s184_mem_A.1 h1
      obtain ⟨a', b', hab', ha', hb'⟩ := s184_mem_A.1 h2
      have eb : b = sc.s.castSucc := s184_eq_of_mem hω hb hw
      have ea' : a' = sc.s.castSucc := s184_eq_of_mem hω ha' hw
      have eab : b' = a := s184_eq_of_mem hω hb' ha
      subst eb ea' eab
      induction b' using Fin.lastCases with
      | last => exact hab' (hX.cl _)
      | cast c =>
        rw [hX.cc] at hab hab'
        have has : c ≠ sc.s := fun h => hu (by rw [h] at ha; exact ha)
        rcases hsc.absent hab with ⟨h3, -⟩ | ⟨h3, -, -⟩ | ⟨-, h4, -⟩
        · exact has h3
        · exact h3 rfl
        rcases hsc.absent hab' with ⟨-, h5⟩ | ⟨-, h6, -⟩ | ⟨h7, -, -⟩
        · exact has h5
        · rw [h4] at h6; exact Bool.noConfusion h6
        · exact h7 rfl

/-! ## The forbidden arrows -/

/-- The forbidden arrows: those of the scheme, `P_t × P_Y`, and `P_t × P_t` if `t` has no loop. -/
theorem s187c_A_eq (hX : S187cExt RF RP Y) (ω : Fin (k + 1) → Finset (Fin n)) :
    s184A RP ω = s184A RF (s187cRes ω) ∪ (ω (Fin.last k) ×ˢ ω Y.castSucc) ∪
      (if RP (some (Fin.last k)) (some (Fin.last k)) then ∅
        else ω (Fin.last k) ×ˢ ω (Fin.last k)) := by
  ext ⟨u, v⟩
  simp only [s184_mem_A, mem_union, mem_product]
  constructor
  · rintro ⟨a, b, hab, ha, hb⟩
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => right; simp only [hab, ↓reduceIte]; exact mem_product.2 ⟨ha, hb⟩
      | cast b =>
        have : b = Y := by by_contra h; exact hab ((hX.lc b).2 h)
        subst this; left; right; exact ⟨ha, hb⟩
    | cast a =>
      induction b using Fin.lastCases with
      | last => exact absurd (hX.cl a) hab
      | cast b =>
        left; left
        rw [hX.cc] at hab
        exact ⟨a, b, hab, ha, hb⟩
  · rintro ((⟨a, b, hab, ha, hb⟩ | ⟨hu, hv⟩) | h)
    · exact ⟨a.castSucc, b.castSucc, by rwa [hX.cc], ha, hb⟩
    · exact ⟨Fin.last k, Y.castSucc, by rw [hX.lc]; exact fun h => h rfl, hu, hv⟩
    · split_ifs at h with hl
      · exact absurd h (Finset.notMem_empty _)
      · obtain ⟨hu, hv⟩ := mem_product.1 h
        exact ⟨Fin.last k, Fin.last k, hl, hu, hv⟩

/-- **The number of forbidden arrows**: `|A| = |A_old| + j k_Y (+ j²)`. -/
theorem s187c_card_A (hX : S187cExt RF RP Y) {s : Fin (k + 1) → ℕ}
    {ω : Fin (k + 1) → Finset (Fin n)} (hω : ω ∈ s062Cfg n s) :
    (s184A RP ω).card = (s184A RF (s187cRes ω)).card + s (Fin.last k) * s Y.castSucc +
      (if RP (some (Fin.last k)) (some (Fin.last k)) then 0
        else s (Fin.last k) * s (Fin.last k)) := by
  obtain ⟨hc, hd⟩ := s062_mem_cfg.1 hω
  have hdl : Disjoint (ω (Fin.last k)) (ω Y.castSucc) :=
    hd _ _ (fun h => Fin.castSucc_ne_last Y h.symm)
  have hOld : ∀ i ∈ s184A RF (s187cRes ω), i.1 ∉ ω (Fin.last k) := by
    intro i hi h
    obtain ⟨a, b, -, ha, -⟩ := s184_mem_A.1 (show (i.1, i.2) ∈ s184A RF (s187cRes ω) from hi)
    exact Finset.disjoint_left.1 (hd _ _ (Fin.castSucc_ne_last a)) ha h
  rw [s187c_A_eq hX ω]
  have h1 : Disjoint (s184A RF (s187cRes ω)) (ω (Fin.last k) ×ˢ ω Y.castSucc) :=
    Finset.disjoint_left.2 fun i hi hi' => hOld i hi (mem_product.1 hi').1
  rw [card_union_of_disjoint, card_union_of_disjoint h1, card_product, hc, hc]
  split_ifs with hl
  · simp
  · rw [card_product, hc]
  · split_ifs with hl
    · exact disjoint_empty_right _
    · refine Finset.disjoint_left.2 fun i hi hi' => ?_
      obtain ⟨-, h2⟩ := mem_product.1 hi'
      rcases mem_union.1 hi with hi | hi
      · exact hOld i hi (mem_product.1 hi').1
      · exact Finset.disjoint_left.1 hdl h2 (mem_product.1 hi).2

end facts

end Modal.Random
