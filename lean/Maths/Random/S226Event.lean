import Maths.Random.S223Book

/-!
# S226: the configuration with a near-dominating block, and the transfer from Theorem 223

Source: `thesis/statements/226-a-realisation-criterion-with-a-near-dominating-set.md`, monograph
chapter 14 (`\stno{226}`).

The configuration of Theorem 226 is that of Theorem 223 with the blocks exchanged: the large block
(here still called `S`, with `k` points; the book's `G` with `h` points) has the colour `1` and
nothing is prescribed inside it; the roles (`ι`) are the book's `D` and the special points. We keep
the abstract data `Dat ι` of Theorem 223 (`Maths/Random/S223Dat.lean`; the book's (Y1)–(Y4) are the
fields `cout`, `A`, `forb`, `seesE`) and add one function:

* `cv j`: the value of the prescribed arrows `S → j` (the book's (Y2): `G → D` present, `G ↛ p`
  for the special points). Every role has such a block (`cin j = true`, `WF6`).

`D6`: the prescribed arrows `S → ρ(ι)` have the values `cv` (`KB`, `fcv`), and the rest `Hr`:
the blocks `j ↛ S` (`cout`), the arrows among the roles, and no outside point is forbidden. It
differs from Theorem 223's `D` only on the arrows from `S` into `Z = S ∪ ρ(ι)`: `D` prescribes all
of them absent (`S` independent), `D6` prescribes `S → ρ(ι)` by `cv` and leaves `S × S` free.

**The transfer** (`pr_D6_and`): for every event `G` that does not look at the arrows from `S` into
`Z`, `P(D6 ∧ G) = 2^{k²} P(D ∧ G)`. Hence the failure bounds of Theorem 223's Lemma 2
(`pr_bad_L`, `pr_bad_S`) hold verbatim for `D6` (`pr_bad6`), with one more good event: every
point of `S` has an arrow into `S` (`SeesS`, the book's (S6); failure `≤ k 2^{-k}`).

The 2-types the proof produces (`Dat6.Tcomp`, the book's `T'(Σ, θ)`): as in Theorem 223 with
`d₁` replaced by `g₁` for the block, and the 2-type of the points of the block
`(1, {g₀, g₁, e₀} ∪ t₁(cv-roles))` (`Dat6.tS`).
-/

set_option linter.unusedSectionVars false

namespace Modal.S226

open Modal.Random Modal.S236 Modal.S209 Modal.S223 Finset

/-- The abstract data of Theorem 226. -/
structure Dat6 (ι : Type*) where
  d : Dat ι
  cv : ι → Bool

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

namespace Dat6

variable (e : Dat6 ι)

/-- The structural conditions: those of Theorem 223 and a prescribed block `S → j` for every
role. -/
structure WF6 : Prop where
  wf : e.d.WF
  cin : ∀ j, e.d.cin j = true

/-- The 2-type of a bulk point (with or without `e₀`). -/
def bT (o : ι → Bool) (b : Bool) : T2 :=
  (false, {g0, g1} ∪ e.d.seen o ∪ (if b then {e0} else ∅))

/-- The 2-type of role `j`. -/
def t2role (j : ι) : T2 :=
  (e.d.col j, {g0} ∪ (univ.filter fun j' => e.d.A j j' = true).image e.d.t1 ∪
    (if e.d.cout j then ∅ else {g1}) ∪ (if e.d.seesE j then {e0} else ∅))

/-- The 2-type of a point of the block. -/
def tS : T2 := (true, {g0, g1, e0} ∪ (univ.filter fun j => e.cv j = true).image e.d.t1)

/-- The set of the 2-types of the successors of `r` (the book's `T'(Σ, θ)`, `small` iff
`θ m_e < 1`). -/
def Tcomp (small : Bool) : Finset T2 :=
  ((univ : Finset ((ι → Bool) × (ι → Bool))).filter
      (fun π => π.2 e.d.r = true ∧ e.d.forb π.1 π.2 = false)).image (fun π => e.d.sT π.1) ∪
    (univ.image fun o => e.bT o true) ∪
    (if small then univ.image fun o => e.bT o false else ∅) ∪
    (if e.d.cout e.d.r then ∅ else {e.tS}) ∪
    (univ.filter fun j => e.d.A e.d.r j = true).image e.t2role

end Dat6

section defs

variable (e : Dat6 ι) (S : Finset (Fin n)) (ρ : ι → Fin n)

/-- The event `D6` without the block `S → ρ(ι)`. -/
def Hr (x : St n) : Prop :=
  (∀ j, e.d.cout j = true → ∀ a ∈ S, x (ρ j, a) = false) ∧
    (∀ j j', x (ρ j, ρ j') = e.d.A j j') ∧ ∀ v ∈ (Zs S ρ)ᶜ, ok e.d S ρ v x

/-- The block `S → ρ(ι)`. -/
def KB : Finset (Fin n × Fin n) := S ×ˢ univ.image ρ

/-- Its prescribed values. -/
def fcv (c : Fin n × Fin n) : Bool := decide (∃ j, ρ j = c.2 ∧ e.cv j = true)

/-- **The event `D_Z` of Theorem 226.** -/
def D6 (x : St n) : Prop := (∀ c ∈ KB S ρ, x c = fcv e ρ c) ∧ Hr e S ρ x

/-- Every point of the block has an arrow into the block (the book's (S6)). -/
def SeesS (x : St n) : Prop := ∀ a ∈ S, ∃ b ∈ S, x (a, b) = true

/-- The good events of Theorem 226. -/
def Good6 (small : Bool) (x : St n) : Prop := Good e.d S ρ small x ∧ SeesS S x

end defs

variable {e : Dat6 ι} {S : Finset (Fin n)} {ρ : ι → Fin n} {k : ℕ}

/-- The arrows from `S` into `Z`. -/
abbrev SZ (S : Finset (Fin n)) (ρ : ι → Fin n) : Finset (Fin n × Fin n) := S ×ˢ Zs S ρ

lemma notMem_SZ {c : Fin n × Fin n} (h : c.1 ∉ S ∨ c.2 ∉ Zs S ρ) :
    c ∈ (↑(SZ S ρ) : Set (Fin n × Fin n))ᶜ := by
  simp only [Set.mem_compl_iff, mem_coe, mem_product, not_and_or]
  exact h

lemma fcv_rho (hv : Valid S ρ k) (a : Fin n) (j : ι) : fcv e ρ (a, ρ j) = e.cv j := by
  unfold fcv
  rcases h : e.cv j
  · simp only [decide_eq_false_iff_not, not_exists, not_and]
    intro j' hj' hc
    rw [hv.2.1 hj'] at hc; rw [h] at hc; exact Bool.false_ne_true hc
  · simp only [decide_eq_true_eq]; exact ⟨j, rfl, h⟩

lemma D6_iff (hv : Valid S ρ k) (x : St n) : D6 e S ρ x ↔
    (∀ j, ∀ a ∈ S, x (a, ρ j) = e.cv j) ∧ Hr e S ρ x := by
  unfold D6 KB
  refine and_congr_left fun _ => ⟨fun h j a ha => ?_, fun h c hc => ?_⟩
  · rw [h (a, ρ j) (mem_product.2 ⟨ha, mem_image_of_mem _ (mem_univ _)⟩), fcv_rho hv]
  · obtain ⟨h1, h2⟩ := mem_product.1 hc
    obtain ⟨j, -, hj⟩ := mem_image.1 h2
    obtain ⟨a, b⟩ := c
    simp only at h1 hj; subst hj
    rw [h j a h1, fcv_rho hv]

/-- `D` of Theorem 223 is `D6` with the arrows `S → Z` all absent. -/
lemma D_iff (hv : Valid S ρ k) (hcin : ∀ j, e.d.cin j = true) (x : St n) :
    D e.d S ρ x ↔ (∀ c ∈ SZ S ρ, x c = false) ∧ Hr e S ρ x := by
  unfold D Hr
  rw [Pre_iff hv]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
    refine ⟨fun c hc => ?_, h3, h4, h5⟩
    obtain ⟨ha, hb⟩ := mem_product.1 hc
    rcases mem_Zs.1 hb with hb | ⟨j, hj⟩
    · exact h1 _ ha _ hb
    · obtain ⟨a, b⟩ := c; simp only at ha hj; subst hj; exact h2 j (hcin j) a ha
  · rintro ⟨h1, h3, h4, h5⟩
    refine ⟨⟨fun a ha b hb => h1 (a, b) (mem_product.2 ⟨ha, S_sub_Zs hb⟩),
      fun j _ a ha => h1 (a, ρ j) (mem_product.2 ⟨ha, rho_mem_Zs j⟩), h3, h4⟩, h5⟩

/-- `Hr` does not look at the arrows from `S` into `Z`. -/
lemma dep_Hr (hv : Valid S ρ k) :
    Modal.Random.DependsOn (Hr e S ρ) (↑(SZ S ρ) : Set (Fin n × Fin n))ᶜ := by
  intro x y h
  have hr : ∀ j c, x (ρ j, c) = y (ρ j, c) := fun j c => h _ (notMem_SZ (Or.inl (hv.2.2 j)))
  unfold Hr
  refine and_congr (forall_congr' fun j => imp_congr_right fun _ => forall₂_congr fun a _ => by
    rw [hr]) (and_congr (forall_congr' fun j => forall_congr' fun j' => by rw [hr])
      (forall₂_congr fun v hv' => ?_))
  refine dep_ok v x y fun c hc => h c (notMem_SZ ?_)
  have hvZ := mem_compl.1 hv'
  rcases Kp_cases (mem_coe.1 hc) with ⟨e1, -⟩ | ⟨e1, -⟩
  · exact Or.inl (e1 ▸ fun h' => hvZ (S_sub_Zs h'))
  · exact Or.inr (e1 ▸ hvZ)

lemma KB_sub : KB S ρ ⊆ SZ S ρ := fun c hc => by
  obtain ⟨h1, h2⟩ := mem_product.1 hc
  exact mem_product.2 ⟨h1, image_sub_Zs h2⟩

lemma card_KB (hv : Valid S ρ k) : (KB S ρ).card = k * Fintype.card ι := by
  unfold KB
  rw [card_product, card_image_of_injective _ hv.2.1, card_univ, hv.1]

lemma card_SZ (hv : Valid S ρ k) : (SZ S ρ).card = k * (k + Fintype.card ι) := by
  rw [card_product, card_Zs hv, hv.1]

lemma dep_block (K : Finset (Fin n × Fin n)) (f : Fin n × Fin n → Bool) :
    Modal.Random.DependsOn (fun x : St n => ∀ c ∈ K, x c = f c) ↑K :=
  fun x y h => forall₂_congr fun c hc => by rw [h c hc]

lemma pr_block (K : Finset (Fin n × Fin n)) (f : Fin n × Fin n → Bool) :
    pr (1 / 2) (fun x : St n => ∀ c ∈ K, x c = f c) = (1 / 2) ^ K.card := by
  rw [pr_allEq, Finset.prod_congr rfl fun a _ => af_half _, prod_const]

/-- A block on `K ⊆ SZ` and an event off `SZ` are independent. -/
lemma pr_block_and {K : Finset (Fin n × Fin n)} (hK : K ⊆ SZ S ρ) (f : Fin n × Fin n → Bool)
    {H : St n → Prop} (hH : Modal.Random.DependsOn H (↑(SZ S ρ) : Set (Fin n × Fin n))ᶜ) :
    pr (1 / 2) (fun x => (∀ c ∈ K, x c = f c) ∧ H x) = (1 / 2) ^ K.card * pr (1 / 2) H := by
  rw [pr_and (dep_block K f) hH, pr_block]
  rw [Set.disjoint_compl_right_iff_subset]
  exact_mod_cast hK

/-- **The transfer.** -/
theorem pr_D6_and (hv : Valid S ρ k) (hcin : ∀ j, e.d.cin j = true) {G : St n → Prop}
    (hG : Modal.Random.DependsOn G (↑(SZ S ρ) : Set (Fin n × Fin n))ᶜ) :
    pr (1 / 2) (fun x => D6 e S ρ x ∧ G x) = 2 ^ (k ^ 2) * pr (1 / 2) (fun x => D e.d S ρ x ∧ G x)
    := by
  have hHG : Modal.Random.DependsOn (fun x => Hr e S ρ x ∧ G x)
      (↑(SZ S ρ) : Set (Fin n × Fin n))ᶜ := by
    have := (dep_Hr (e := e) hv).and hG
    rwa [Set.union_self] at this
  have h1 : pr (1 / 2) (fun x => D6 e S ρ x ∧ G x) =
      (1 / 2) ^ (k * Fintype.card ι) * pr (1 / 2) (fun x => Hr e S ρ x ∧ G x) := by
    rw [← card_KB hv, ← pr_block_and KB_sub (fcv e ρ) hHG]
    exact pr_congr fun x => by unfold D6; tauto
  have h2 : pr (1 / 2) (fun x => D e.d S ρ x ∧ G x) =
      (1 / 2) ^ (k * (k + Fintype.card ι)) * pr (1 / 2) (fun x => Hr e S ρ x ∧ G x) := by
    rw [← card_SZ hv, ← pr_block_and (subset_refl _) (fun _ => false) hHG]
    exact pr_congr fun x => by rw [D_iff hv hcin]; tauto
  rw [h1, h2, ← mul_assoc]
  congr 1
  rw [show k * (k + Fintype.card ι) = k ^ 2 + k * Fintype.card ι by ring, pow_add, ← mul_assoc,
    ← mul_pow]
  norm_num

/-! ## `P(D6)` -/

/-- The number of prescribed arrows of `D6`. -/
def aPre6 (d : Dat ι) (k : ℕ) : ℕ :=
  k * (Fintype.card ι + (univ.filter fun j => d.cout j = true).card) + Fintype.card ι ^ 2

/-- `P(D6)`. -/
noncomputable def PD6 (d : Dat ι) (n k : ℕ) : ℝ :=
  (1 / 2) ^ aPre6 d k * pok d k ^ (n - (k + Fintype.card ι))

lemma aPre_eq (hcin : ∀ j, e.d.cin j = true) (k : ℕ) : aPre e.d k = k ^ 2 + aPre6 e.d k := by
  have : (univ.filter fun j => e.d.cin j = true) = univ := by
    ext j; simp [hcin j]
  unfold aPre aPre6
  rw [this, card_univ]; ring

lemma PD6_eq (hcin : ∀ j, e.d.cin j = true) : PD6 e.d n k = 2 ^ (k ^ 2) * PD e.d n k := by
  unfold PD6 PD
  rw [aPre_eq hcin, pow_add, ← mul_assoc, ← mul_assoc, ← mul_pow]
  norm_num

lemma pr_D6 (hv : Valid S ρ k) (hcin : ∀ j, e.d.cin j = true) :
    pr (1 / 2) (D6 e S ρ) = PD6 e.d n k := by
  have h := pr_D6_and (e := e) hv hcin (G := fun _ => True) (fun _ _ _ => Iff.rfl)
  rw [pr_congr (A := fun x => D6 e S ρ x ∧ True) (B := D6 e S ρ) (fun x => by simp),
    pr_congr (A := fun x => D e.d S ρ x ∧ True) (B := D e.d S ρ) (fun x => by simp),
    pr_D hv] at h
  rw [h, PD6_eq hcin]

lemma PD6_nonneg : 0 ≤ PD6 e.d n k := by
  unfold PD6; have := pok_nonneg (d := e.d) (k := k); positivity

/-! ## The good events of Theorem 223 do not look at `S → Z` -/

section congr

variable (hv : Valid S ρ k) {x y : St n}
  (h : ∀ c : Fin n × Fin n, (c.1 ∉ S ∨ c.2 ∉ Zs S ρ) → x c = y c)
include hv h

lemma bulk_congr {v : Fin n} (hvZ : v ∉ Zs S ρ) : bulk S v x ↔ bulk S v y := by
  unfold bulk
  refine exists_congr fun a => and_congr_right fun _ => by
    rw [h (v, a) (Or.inl fun h' => hvZ (S_sub_Zs h'))]

lemma ob_congr {v : Fin n} (hvZ : v ∉ Zs S ρ) : ob ρ v x = ob ρ v y :=
  funext fun j => h (v, ρ j) (Or.inl fun h' => hvZ (S_sub_Zs h'))

lemma ib_congr (v : Fin n) : ib ρ v x = ib ρ v y :=
  funext fun j => h (ρ j, v) (Or.inl (hv.2.2 j))

lemma inE_congr {v : Fin n} (hvZ : v ∉ Zs S ρ) : inE e.d S ρ v x ↔ inE e.d S ρ v y := by
  unfold inE; rw [bulk_congr hv h hvZ, ob_congr hv h hvZ]

lemma good_imp {small : Bool} (hG : Good e.d S ρ small x) : Good e.d S ρ small y := by
  have hout : ∀ w v, v ∉ Zs S ρ → x (w, v) = y (w, v) := fun w v hv' => h (w, v) (Or.inr hv')
  have hE : ∀ v, v ∉ Zs S ρ → (inE e.d S ρ v x ↔ inE e.d S ρ v y) := fun v hv' =>
    inE_congr hv h hv'
  refine ⟨fun w hw => ?_, fun o i => ?_, fun hs o i => ?_, fun hs v hvZ hb => ?_,
    fun a ha => ?_, fun j hj => ?_, fun v hvZ hb => ?_, fun o i hf => ?_, fun j hj => ?_⟩
  · obtain ⟨v, hvZ, hb, hx⟩ := hG.g1 w hw
    exact ⟨v, hvZ, (bulk_congr hv h hvZ).1 hb, by rw [← hout w v hvZ]; exact hx⟩
  · obtain ⟨v, hvZ, hb, ho, hi, hsm⟩ := hG.g2 o i
    refine ⟨v, hvZ, (bulk_congr hv h hvZ).1 hb, by rw [← ob_congr hv h hvZ]; exact ho,
      by rw [← ib_congr hv h]; exact hi, fun hs => ?_⟩
    obtain ⟨e', he, hE', hx⟩ := hsm hs
    exact ⟨e', he, (hE e' he).1 hE', by rw [← hout v e' he]; exact hx⟩
  · obtain ⟨v, hvZ, hb, ho, hi, hno⟩ := hG.g2' hs o i
    refine ⟨v, hvZ, (bulk_congr hv h hvZ).1 hb, by rw [← ob_congr hv h hvZ]; exact ho,
      by rw [← ib_congr hv h]; exact hi, fun e' he hE' => ?_⟩
    rw [← hout v e' he]; exact hno e' he ((hE e' he).2 hE')
  · obtain ⟨e', he, hE', hx⟩ := hG.g4 hs v hvZ ((bulk_congr hv h hvZ).2 hb)
    exact ⟨e', he, (hE e' he).1 hE', by rw [← hout v e' he]; exact hx⟩
  · obtain ⟨e', he, hE', hx⟩ := hG.g3S a ha
    exact ⟨e', he, (hE e' he).1 hE', by rw [← hout a e' he]; exact hx⟩
  · obtain ⟨e', he, hE', hx⟩ := hG.g3R j hj
    exact ⟨e', he, (hE e' he).1 hE', by rw [← hout _ e' he]; exact hx⟩
  · obtain ⟨e', he, hE', hx⟩ := hG.g3O v hvZ (fun hb' => hb ((bulk_congr hv h hvZ).1 hb'))
    exact ⟨e', he, (hE e' he).1 hE', by rw [← hout v e' he]; exact hx⟩
  · obtain ⟨v, hvZ, hb, ho, hi⟩ := hG.g5 o i hf
    exact ⟨v, hvZ, fun hb' => hb ((bulk_congr hv h hvZ).2 hb'),
      by rw [← ob_congr hv h hvZ]; exact ho, by rw [← ib_congr hv h]; exact hi⟩
  · obtain ⟨a, ha, hx⟩ := hG.g6 j hj
    exact ⟨a, ha, by rw [← h (ρ j, a) (Or.inl (hv.2.2 j))]; exact hx⟩

end congr

lemma dep_good (hv : Valid S ρ k) (small : Bool) :
    Modal.Random.DependsOn (Good e.d S ρ small) (↑(SZ S ρ) : Set (Fin n × Fin n))ᶜ := by
  intro x y hxy
  have h : ∀ c : Fin n × Fin n, (c.1 ∉ S ∨ c.2 ∉ Zs S ρ) → x c = y c := fun c hc =>
    hxy c (notMem_SZ hc)
  exact ⟨good_imp hv h, good_imp hv fun c hc => (h c hc).symm⟩

/-! ## The failure of the good events -/

lemma pr_not_seesS (hv : Valid S ρ k) :
    pr (1 / 2) (fun x : St n => ¬ SeesS S x) ≤ k * (1 / 2) ^ k := by
  have h := pr_exists_le (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) S
    (fun a (x : St n) => ∀ b ∈ S, x (a, b) = false)
  have e : ∀ a ∈ S, pr (1 / 2) (fun x : St n => ∀ b ∈ S, x (a, b) = false) = (1 / 2) ^ k := by
    intro a _
    rw [pr_congr (B := fun x : St n => ∀ c ∈ ({a} ×ˢ S), x c = false) (fun x => by simp),
      pr_allFalse, card_product, card_singleton, one_mul, hv.1]
    norm_num
  rw [Finset.sum_congr rfl e, sum_const, hv.1, nsmul_eq_mul] at h
  refine le_trans (le_of_eq (pr_congr fun x => ?_)) h
  unfold SeesS
  simp only [not_forall, not_exists, not_and, Bool.not_eq_true, exists_prop]

lemma dep_D6 (hv : Valid S ρ k) :
    Modal.Random.DependsOn (D6 e S ρ)
      ((↑(KB S ρ) : Set (Fin n × Fin n)) ∪ (↑(SZ S ρ) : Set (Fin n × Fin n))ᶜ) :=
  (dep_block (KB S ρ) (fcv e ρ)).and (dep_Hr hv)

lemma pr_D6_notSeesS (hv : Valid S ρ k) (hcin : ∀ j, e.d.cin j = true) :
    pr (1 / 2) (fun x => D6 e S ρ x ∧ ¬ SeesS S x) ≤ PD6 e.d n k * (k * (1 / 2) ^ k) := by
  have hdep : Modal.Random.DependsOn (fun x : St n => ¬ SeesS S x) ↑(S ×ˢ S) := by
    intro x y h
    refine not_congr (forall₂_congr fun a ha => exists_congr fun b => and_congr_right fun hb =>
      by rw [h (a, b) (mem_coe.2 (mem_product.2 ⟨ha, hb⟩))])
  rw [pr_and (dep_D6 hv) hdep, pr_D6 hv hcin]
  · exact mul_le_mul_of_nonneg_left (pr_not_seesS hv) PD6_nonneg
  · rw [Set.disjoint_union_left]
    constructor
    · rw [Finset.disjoint_coe, disjoint_left]
      intro c h1 h2
      obtain ⟨-, h3⟩ := mem_product.1 h1
      obtain ⟨j, -, hj⟩ := mem_image.1 h3
      exact hv.2.2 j (hj ▸ (mem_product.1 h2).2)
    · rw [Set.disjoint_compl_left_iff_subset]
      intro c hc
      obtain ⟨h1, h2⟩ := mem_product.1 (mem_coe.1 hc)
      exact mem_coe.2 (mem_product.2 ⟨h1, S_sub_Zs h2⟩)

/-- **Lemma 2 for `D6`**: a failure bound of Theorem 223 for `D` gives one for `D6`, plus the
event (S6). -/
theorem pr_bad6 (hv : Valid S ρ k) (hcin : ∀ j, e.d.cin j = true) {small : Bool} {ε : ℝ}
    (hbad : pr (1 / 2) (fun x => D e.d S ρ x ∧ ¬ Good e.d S ρ small x) ≤ PD e.d n k * ε) :
    pr (1 / 2) (fun x => D6 e S ρ x ∧ ¬ Good6 e S ρ small x) ≤
      PD6 e.d n k * (ε + k * (1 / 2) ^ k) := by
  have h1 := pr_D6_and (e := e) hv hcin (dep_good (e := e) hv small).not
  have h2 := pr_D6_notSeesS (e := e) hv hcin
  have hor := pr_or_le (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (fun x => D6 e S ρ x ∧ ¬ Good e.d S ρ small x) (fun x => D6 e S ρ x ∧ ¬ SeesS S x)
  have hmono := pr_mono (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (A := fun x => D6 e S ρ x ∧ ¬ Good6 e S ρ small x)
    (B := fun x => (D6 e S ρ x ∧ ¬ Good e.d S ρ small x) ∨ (D6 e S ρ x ∧ ¬ SeesS S x))
    (fun x ⟨hD, hG⟩ => by
      unfold Good6 at hG
      by_cases h : Good e.d S ρ small x
      · exact Or.inr ⟨hD, fun h' => hG ⟨h, h'⟩⟩
      · exact Or.inl ⟨hD, h⟩)
  have h3 : pr (1 / 2) (fun x => D6 e S ρ x ∧ ¬ Good e.d S ρ small x) ≤ PD6 e.d n k * ε := by
    rw [h1, PD6_eq hcin]
    have : (0 : ℝ) ≤ 2 ^ (k ^ 2) := by positivity
    calc (2 : ℝ) ^ (k ^ 2) * pr (1 / 2) (fun x => D e.d S ρ x ∧ ¬ Good e.d S ρ small x)
        ≤ 2 ^ (k ^ 2) * (PD e.d n k * ε) := mul_le_mul_of_nonneg_left hbad this
      _ = _ := by ring
  rw [mul_add]
  linarith

end Modal.S226
