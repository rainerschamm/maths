import Maths.Random.S223Cond

/-!
# S223: `P(D_Z ∧ ¬Good) ≤ ε P(D_Z)` (the book's Lemma 2, at a fixed size)

With `N = n - k - s`, `μ = N 2^{-k} m_e/pok` (the conditional mean of `|E|`):

* `epsC`: the failures common to both regimes, (S1) for the points that are not roles, (S5),
  (S3) for `S`, for the roles with `seesE` and for the outside points that are not bulk, (S6);
* `epsL m`: the regime `θ m_e > 1`: in addition every pattern at a bulk point, and (S4): `|E| < m`
  (Chebyshev, `μ/(μ-m)²`) or some bulk point misses `E` (`N 2^{1-m}`);
* `epsS M`: the regime `θ m_e < 1`: `|E| = 0` or `|E| > M` (Chebyshev, `1/μ + μ/(M+1-μ)²`), or
  for some pattern no bulk point sees `E`, or none misses `E`.

`pr_bad_le`: `P(D ∧ ¬Good small) ≤ P(D) ε` (`ε = epsL m` if `small = false`, `epsS M` if
`small = true`).
-/

set_option linter.unusedSectionVars false

namespace Modal.S223

open Modal.Random Modal.S236 Modal.S209 Modal.S207 Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : Dat ι} {n : ℕ}
variable {S : Finset (Fin n)} {ρ : ι → Fin n} {k : ℕ}

/-- The failures common to both regimes. -/
noncomputable def epsC (s n k : ℕ) : ℝ :=
  let N := n - (k + s)
  n * (3 / 4) ^ N + 4 ^ s * (1 - (1 / 2) ^ k * (1 / 4) ^ s) ^ N +
    s * (1 - (1 / 2) ^ k * (1 / 4) ^ s) ^ N + k * (1 - (1 / 2) ^ k * (1 / 4) ^ s / 2) ^ N +
    N * (2 * (1 / 2) ^ k * (1 - (1 / 2) ^ k * (1 / 4) ^ s / 2) ^ (N - 1)) + s * (1 / 2) ^ k

/-- The mean `μ = N 2^{-k} m_e/pok`. -/
noncomputable def muE (d : Dat ι) (n k : ℕ) : ℝ :=
  ((n - (k + Fintype.card ι) : ℕ) : ℝ) * ((1 / 2) ^ k * d.me / pok d k)

/-- The regime `θ m_e > 1`. -/
noncomputable def epsL (d : Dat ι) (n k m : ℕ) : ℝ :=
  let s := Fintype.card ι
  let N := n - (k + s)
  epsC s n k + 4 ^ s * (1 - (1 / 2) * (1 / 4) ^ s) ^ N +
    muE d n k / (muE d n k - m) ^ 2 + N * (2 * (1 / 2) ^ m)

/-- The regime `θ m_e < 1`. -/
noncomputable def epsS (d : Dat ι) (n k M : ℕ) : ℝ :=
  let s := Fintype.card ι
  let N := n - (k + s)
  epsC s n k + 1 / muE d n k + muE d n k / ((M + 1 : ℝ) - muE d n k) ^ 2 +
    4 ^ s * ((1 - (1 / 2) ^ M * (1 / 4) ^ s / 2) ^ (N - M) +
      (1 - (1 / 2) * (1 / 4) ^ s / 2) ^ (N - M))

/-! ## Chebyshev for `|E|` -/

lemma card_Eset_eq (x : St n) : ((Eset d S ρ x).card : ℝ) =
    (((Zs S ρ)ᶜ.filter fun u => inE d S ρ u x).card : ℝ) := by
  classical
  unfold Eset
  congr 2

lemma pr_cheb_E (hv : Valid S ρ k) (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s) :
    pr (1 / 2) (fun x => D d S ρ x ∧ s ≤ |((Eset d S ρ x).card : ℝ) - muE d n k|) ≤
      PD d n k * (muE d n k / s ^ 2) := by
  classical
  have ht0 : 0 ≤ (1 / 2 : ℝ) ^ k * d.me / pok d k := by
    have := me_nonneg (d := d); have := pok_pos (d := d) hk; positivity
  have h := s207_cheb ((Zs S ρ)ᶜ) (D d S ρ) (fun u x => inE d S ρ u x) ht0
    (fun u hu => by
      have := pr_D_inE (d := d) hv hk {u} (by simpa using hu)
      rw [pr_congr (B := fun x => D d S ρ x ∧ ∀ v ∈ ({u} : Finset _), inE d S ρ v x)
        (fun x => by simp), this, pr_D hv, card_singleton, pow_one]; ring)
    (fun u hu w hw huw => by
      have := pr_D_inE (d := d) hv hk {u, w} (by
        intro v hv'; simp only [mem_insert, mem_singleton] at hv'
        rcases hv' with rfl | rfl <;> assumption)
      rw [pr_congr (B := fun x => D d S ρ x ∧ ∀ v ∈ ({u, w} : Finset _), inE d S ρ v x)
        (fun x => by simp), this, pr_D hv, card_pair huw]; ring) hs
  rw [card_O hv, pr_D hv] at h
  have hmono : ∀ x, (D d S ρ x ∧ s ≤ |((Eset d S ρ x).card : ℝ) - muE d n k|) →
      (D d S ρ x ∧ s ≤ |(((Zs S ρ)ᶜ.filter fun u => inE d S ρ u x).card : ℝ) -
        ((n - (k + Fintype.card ι) : ℕ) : ℝ) * ((1 / 2) ^ k * d.me / pok d k)|) := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    have h2 := hx.2
    unfold muE at h2
    rwa [card_Eset_eq x] at h2
  refine le_trans (pr_mono half_pos' half_le_one' hmono) ?_
  convert h using 1
  · congr!
  · unfold muE; ring

lemma pok_nonneg : 0 ≤ pok d k := by
  unfold pok
  have := lam_le_one (d := d); have := lam_nonneg (d := d)
  have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
  nlinarith

lemma PD_nonneg : 0 ≤ PD d n k := by
  unfold PD; have := pok_nonneg (d := d) (k := k); positivity

/-! ## The properties of the patterns used -/

/-- `Qe`: not bulk, `e₀`-like, not forbidden (that is, in `E`, given `ok`). -/
def Qe (d : Dat ι) (S : Finset (Fin n)) (ρ : ι → Fin n) (v : Fin n) (x : St n) : Prop :=
  ¬ bulk S v x ∧ (d.e0like (ob ρ v x) ∧ d.forb (ob ρ v x) (ib ρ v x) = false)

/-- `Qr j`: `Qe` and an arrow from role `j`. -/
def Qr (d : Dat ι) (S : Finset (Fin n)) (ρ : ι → Fin n) (j : ι) (v : Fin n) (x : St n) : Prop :=
  ¬ bulk S v x ∧ (d.e0like (ob ρ v x) ∧ d.forb (ob ρ v x) (ib ρ v x) = false ∧
    ib ρ v x j = true)

lemma Qe_ok {v : Fin n} {x : St n} (h : Qe d S ρ v x) : ok d S ρ v x := Or.inr h.2.2
lemma Qe_inE {v : Fin n} {x : St n} (h : Qe d S ρ v x) : inE d S ρ v x := ⟨h.1, h.2.1⟩
lemma Qr_ok {j : ι} {v : Fin n} {x : St n} (h : Qr d S ρ j v x) : ok d S ρ v x :=
  Or.inr h.2.2.1

lemma dep_Qe (v : Fin n) : Modal.Random.DependsOn (Qe d S ρ v) ↑(Kp S ρ v) :=
  dep_pat v (fun b o i => ¬ b ∧ (d.e0like o ∧ d.forb o i = false))

lemma dep_Qr (j : ι) (v : Fin n) : Modal.Random.DependsOn (Qr d S ρ j v) ↑(Kp S ρ v) :=
  dep_pat v (fun b o i => ¬ b ∧ (d.e0like o ∧ d.forb o i = false ∧ i j = true))

lemma pr_Qe_ge (hv : Valid S ρ k) (hwf : d.WF) {v : Fin n} (hvZ : v ∉ Zs S ρ) :
    (1 / 2) ^ k * (1 / 4) ^ Fintype.card ι ≤ pr (1 / 2) (Qe d S ρ v) := by
  refine le_of_le_of_eq ?_ (pr_pat_nb hv hvZ (fun o i => d.e0like o ∧ d.forb o i = false)).symm
  exact mul_le_mul_of_nonneg_left (shareP_ge _ hwf.me_pos) (by positivity)

lemma pr_Qr_ge (hv : Valid S ρ k) (hwf : d.WF) {j : ι} (hj : d.seesE j = true) {v : Fin n}
    (hvZ : v ∉ Zs S ρ) :
    (1 / 2) ^ k * (1 / 4) ^ Fintype.card ι ≤ pr (1 / 2) (Qr d S ρ j v) := by
  refine le_of_le_of_eq ?_
    (pr_pat_nb hv hvZ (fun o i => d.e0like o ∧ d.forb o i = false ∧ i j = true)).symm
  exact mul_le_mul_of_nonneg_left (shareP_ge _ (hwf.sees j hj)) (by positivity)

lemma half_le_bulk (hk : 1 ≤ k) : (1 / 2 : ℝ) ≤ 1 - (1 / 2) ^ k := by
  have : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith

/-! ## The common failures -/

lemma sum_le_card {α : Type*} (s : Finset α) (f : α → ℝ) (c : ℝ) (h : ∀ a ∈ s, f a ≤ c) :
    ∑ a ∈ s, f a ≤ s.card * c := by
  have := Finset.sum_le_card_nsmul s f c h
  rwa [nsmul_eq_mul] at this

/-- The failure event common to both regimes. -/
def BadC (d : Dat ι) (S : Finset (Fin n)) (ρ : ι → Fin n) (x : St n) : Prop :=
  (∃ w ∈ univ.filter (fun w => w ∉ univ.image ρ), D d S ρ x ∧
      ¬ ∃ v ∉ Zs S ρ, bulk S v x ∧ x (w, v) = true) ∨
  (∃ π ∈ (univ : Finset ((ι → Bool) × (ι → Bool))).filter (fun π => d.forb π.1 π.2 = false),
      D d S ρ x ∧ ¬ ∃ v ∉ Zs S ρ, ¬ bulk S v x ∧ ob ρ v x = π.1 ∧ ib ρ v x = π.2) ∨
  (∃ j ∈ univ.filter (fun j => d.seesE j = true), D d S ρ x ∧ ¬ ∃ v ∉ Zs S ρ, Qr d S ρ j v x) ∨
  (∃ a ∈ S, D d S ρ x ∧ ¬ ∃ v ∉ Zs S ρ, Qe d S ρ v x ∧ x (a, v) = true) ∨
  (∃ w ∈ (Zs S ρ)ᶜ, D d S ρ x ∧ ¬ bulk S w x ∧ ¬ ∃ v ∉ Zs S ρ, Qe d S ρ v x ∧ x (w, v) = true) ∨
  (∃ j ∈ univ.filter (fun j => d.cout j = false), D d S ρ x ∧ ∀ a ∈ S, x (ρ j, a) = false)

lemma pr_BadC (hv : Valid S ρ k) (hk : 1 ≤ k) (hwf : d.WF) :
    pr (1 / 2) (BadC d S ρ) ≤ PD d n k * epsC (Fintype.card ι) n k := by
  classical
  set s := Fintype.card ι
  set N := n - (k + s)
  have hP := (PD_nonneg : 0 ≤ PD d n k)
  have hq1 : 0 ≤ 1 - (1 / 2 : ℝ) ^ k * (1 / 4) ^ s := by
    have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : (1 / 4 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : (0 : ℝ) ≤ (1 / 4) ^ s := by positivity
    nlinarith
  -- the six parts
  have b1 : pr (1 / 2) (fun x => ∃ w ∈ univ.filter (fun w => w ∉ univ.image ρ), D d S ρ x ∧
      ¬ ∃ v ∉ Zs S ρ, bulk S v x ∧ x (w, v) = true) ≤ n * (PD d n k * (3 / 4) ^ N) := by
    refine (pr_exists_le half_pos' half_le_one' _ _).trans ?_
    refine (sum_le_card _ _ (PD d n k * (3 / 4) ^ N) fun w hw => ?_).trans ?_
    · have h := pr_no_arrow (d := d) hv (bulk S) (fun v _ x hb => Or.inl hb)
        (fun v _ => dep_bulk v) (q := 1 / 2)
        (fun v hvZ => by rw [pr_bulk hv hvZ]; exact half_le_bulk hk) (mem_filter.1 hw).2
      convert h using 3 <;> first | rfl | norm_num
    · have : ((univ.filter (fun w => w ∉ univ.image ρ)).card : ℝ) ≤ n := by
        have := card_filter_le (univ : Finset (Fin n)) (fun w => w ∉ univ.image ρ)
        rw [card_univ, Fintype.card_fin] at this; exact_mod_cast this
      exact mul_le_mul_of_nonneg_right this (by positivity)
  have hcardP : ((univ : Finset ((ι → Bool) × (ι → Bool))).card : ℝ) = 4 ^ s := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, ← mul_pow]
    norm_num
    rfl
  have b2 : pr (1 / 2) (fun x => ∃ π ∈ (univ : Finset ((ι → Bool) × (ι → Bool))).filter
      (fun π => d.forb π.1 π.2 = false), D d S ρ x ∧
        ¬ ∃ v ∉ Zs S ρ, ¬ bulk S v x ∧ ob ρ v x = π.1 ∧ ib ρ v x = π.2) ≤
      4 ^ s * (PD d n k * (1 - (1 / 2) ^ k * (1 / 4) ^ s) ^ N) := by
    refine (pr_exists_le half_pos' half_le_one' _ _).trans ?_
    refine (sum_le_card _ _ (PD d n k * (1 - (1 / 2) ^ k * (1 / 4) ^ s) ^ N)
      fun π hπ => ?_).trans ?_
    · refine pr_no_exists (d := d) hv (fun v x => ¬ bulk S v x ∧ ob ρ v x = π.1 ∧
        ib ρ v x = π.2) (fun v _ x h => Or.inr (by rw [h.2.1, h.2.2]; exact (mem_filter.1 hπ).2))
        (fun v _ => dep_pat v (fun b o i => ¬ b ∧ o = π.1 ∧ i = π.2)) (fun v hvZ => ?_)
      rw [← shareP_single π.1 π.2]
      exact (pr_pat_nb hv hvZ (fun o i => o = π.1 ∧ i = π.2)).ge
    · have h1 := card_filter_le (univ : Finset ((ι → Bool) × (ι → Bool)))
        (fun π => d.forb π.1 π.2 = false)
      have h2 : ((univ.filter (fun π : (ι → Bool) × (ι → Bool) => d.forb π.1 π.2 = false)).card
          : ℝ) ≤ 4 ^ s := by rw [← hcardP]; exact_mod_cast h1
      exact mul_le_mul_of_nonneg_right h2 (mul_nonneg hP (pow_nonneg hq1 _))
  have b3 : pr (1 / 2) (fun x => ∃ j ∈ univ.filter (fun j => d.seesE j = true), D d S ρ x ∧
      ¬ ∃ v ∉ Zs S ρ, Qr d S ρ j v x) ≤ s * (PD d n k * (1 - (1 / 2) ^ k * (1 / 4) ^ s) ^ N) := by
    refine (pr_exists_le half_pos' half_le_one' _ _).trans ?_
    refine (sum_le_card _ _ (PD d n k * (1 - (1 / 2) ^ k * (1 / 4) ^ s) ^ N)
      fun j hj => ?_).trans ?_
    · exact pr_no_exists (d := d) hv (Qr d S ρ j) (fun v _ x h => Qr_ok h)
        (fun v _ => dep_Qr j v) (fun v hvZ => pr_Qr_ge hv hwf (mem_filter.1 hj).2 hvZ)
    · have h1 := card_filter_le (univ : Finset ι) (fun j => d.seesE j = true)
      have h2 : ((univ.filter (fun j => d.seesE j = true)).card : ℝ) ≤ s := by
        rw [card_univ] at h1; exact_mod_cast h1
      exact mul_le_mul_of_nonneg_right h2 (mul_nonneg hP (pow_nonneg hq1 _))
  have b4 : pr (1 / 2) (fun x => ∃ a ∈ S, D d S ρ x ∧
      ¬ ∃ v ∉ Zs S ρ, Qe d S ρ v x ∧ x (a, v) = true) ≤
      k * (PD d n k * (1 - (1 / 2) ^ k * (1 / 4) ^ s / 2) ^ N) := by
    refine (pr_exists_le half_pos' half_le_one' _ _).trans ?_
    refine (sum_le_card _ _ (PD d n k * (1 - (1 / 2) ^ k * (1 / 4) ^ s / 2) ^ N)
      fun a ha => ?_).trans ?_
    · exact pr_no_arrow (d := d) hv (Qe d S ρ) (fun v _ x h => Qe_ok h)
        (fun v _ => dep_Qe v) (fun v hvZ => pr_Qe_ge hv hwf hvZ)
        (fun h => by obtain ⟨j, -, rfl⟩ := mem_image.1 h; exact hv.2.2 j ha)
    · rw [hv.1]
  have b5 : pr (1 / 2) (fun x => ∃ w ∈ (Zs S ρ)ᶜ, D d S ρ x ∧ ¬ bulk S w x ∧
      ¬ ∃ v ∉ Zs S ρ, Qe d S ρ v x ∧ x (w, v) = true) ≤
      N * (PD d n k * (2 * (1 / 2) ^ k * (1 - (1 / 2) ^ k * (1 / 4) ^ s / 2) ^ (N - 1))) := by
    refine (pr_exists_le half_pos' half_le_one' _ _).trans ?_
    refine (sum_le_card _ _ (PD d n k * (2 * (1 / 2) ^ k * (1 - (1 / 2) ^ k * (1 / 4) ^ s / 2) ^
      (N - 1))) fun w hw => ?_).trans ?_
    · exact pr_no_arrow_out (d := d) hv hk (Qe d S ρ) (fun v _ x h => Qe_ok h)
        (fun v _ => dep_Qe v) (fun v hvZ => pr_Qe_ge hv hwf hvZ) (mem_compl.1 hw)
    · rw [card_O hv]
  have b6 : pr (1 / 2) (fun x => ∃ j ∈ univ.filter (fun j => d.cout j = false), D d S ρ x ∧
      ∀ a ∈ S, x (ρ j, a) = false) ≤ s * (PD d n k * (1 / 2) ^ k) := by
    refine (pr_exists_le half_pos' half_le_one' _ _).trans ?_
    refine (sum_le_card _ _ _ fun j hj => (pr_noS hv (mem_filter.1 hj).2).le).trans ?_
    have h1 := card_filter_le (univ : Finset ι) (fun j => d.cout j = false)
    have h2 : ((univ.filter (fun j => d.cout j = false)).card : ℝ) ≤ s := by
      rw [card_univ] at h1; exact_mod_cast h1
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hor := fun A B => pr_or_le (p := (1 / 2 : ℝ)) (ι := Fin n × Fin n) half_pos'
    half_le_one' A B
  unfold BadC
  refine (hor _ _).trans ?_
  refine (add_le_add le_rfl (hor _ _)).trans ?_
  refine (add_le_add le_rfl (add_le_add le_rfl (hor _ _))).trans ?_
  refine (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl (hor _ _)))).trans ?_
  refine (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl
    (hor _ _))))).trans ?_
  have heq : PD d n k * epsC s n k = n * (PD d n k * (3 / 4) ^ N) +
      4 ^ s * (PD d n k * (1 - (1 / 2) ^ k * (1 / 4) ^ s) ^ N) +
      s * (PD d n k * (1 - (1 / 2) ^ k * (1 / 4) ^ s) ^ N) +
      k * (PD d n k * (1 - (1 / 2) ^ k * (1 / 4) ^ s / 2) ^ N) +
      N * (PD d n k * (2 * (1 / 2) ^ k * (1 - (1 / 2) ^ k * (1 / 4) ^ s / 2) ^ (N - 1))) +
      s * (PD d n k * (1 / 2) ^ k) := by
    unfold epsC; simp only; ring
  rw [heq]
  linarith

/-! ## From the absence of the failures to `Good` -/

lemma all_of_not {α : Type*} {s : Finset α} {P : α → Prop} {x : St n} (hD : D d S ρ x)
    (h : ¬ ∃ a ∈ s, D d S ρ x ∧ ¬ P a) : ∀ a ∈ s, P a := fun a ha => by
  by_contra hP; exact h ⟨a, ha, hD, hP⟩

/-- The common part of `Good`. -/
lemma common_of_not {x : St n} (hD : D d S ρ x) (h : ¬ BadC d S ρ x) :
    (∀ w, w ∉ univ.image ρ → ∃ v ∉ Zs S ρ, bulk S v x ∧ x (w, v) = true) ∧
    (∀ a ∈ S, ∃ e ∉ Zs S ρ, inE d S ρ e x ∧ x (a, e) = true) ∧
    (∀ j, d.seesE j = true → ∃ e ∉ Zs S ρ, inE d S ρ e x ∧ x (ρ j, e) = true) ∧
    (∀ v ∉ Zs S ρ, ¬ bulk S v x → ∃ e ∉ Zs S ρ, inE d S ρ e x ∧ x (v, e) = true) ∧
    (∀ o i, d.forb o i = false → ∃ v ∉ Zs S ρ, ¬ bulk S v x ∧ ob ρ v x = o ∧ ib ρ v x = i) ∧
    (∀ j, d.cout j = false → ∃ a ∈ S, x (ρ j, a) = true) := by
  unfold BadC at h
  simp only [not_or] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨fun w hw => all_of_not hD h1 w (by simpa using hw), fun a ha => ?_, fun j hj => ?_,
    fun v hvZ hb => ?_, fun o i hf => all_of_not hD h2 (o, i) (by simpa using hf),
    fun j hj => ?_⟩
  · obtain ⟨v, hvZ, hQ, hx⟩ := all_of_not hD h4 a ha
    exact ⟨v, hvZ, Qe_inE hQ, hx⟩
  · obtain ⟨v, hvZ, hQ⟩ := all_of_not hD h3 j (by simpa using hj)
    exact ⟨v, hvZ, ⟨hQ.1, hQ.2.1⟩, hQ.2.2.2⟩
  · have := all_of_not (P := fun w => ¬ (¬ bulk S w x ∧ ¬ ∃ v ∉ Zs S ρ, Qe d S ρ v x ∧
      x (w, v) = true)) hD (by
        rintro ⟨w, hw, hD', hP⟩; exact h5 ⟨w, hw, hD', not_not.1 hP⟩) v (mem_compl.2 hvZ)
    push_neg at this
    obtain ⟨e, heZ, hQ, hx⟩ := this hb
    exact ⟨e, heZ, Qe_inE hQ, hx⟩
  · have := all_of_not (P := fun j => ¬ ∀ a ∈ S, x (ρ j, a) = false) hD (by
      rintro ⟨j, hj, hD', hP⟩; exact h6 ⟨j, hj, hD', not_not.1 hP⟩) j (by simpa using hj)
    push_neg at this
    obtain ⟨a, ha, hx⟩ := this
    exact ⟨a, ha, by simpa using hx⟩

lemma card_univ_pat : ((univ : Finset ((ι → Bool) × (ι → Bool))).card : ℝ) =
    4 ^ Fintype.card ι := by
  rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, ← mul_pow]
  norm_num

/-- **Lemma 2, regime `θ m_e > 1`.** -/
theorem pr_bad_L (hv : Valid S ρ k) (hk : 1 ≤ k) (hwf : d.WF) (m : ℕ)
    (hm : (m : ℝ) < muE d n k) :
    pr (1 / 2) (fun x => D d S ρ x ∧ ¬ Good d S ρ false x) ≤ PD d n k * epsL d n k m := by
  classical
  set s := Fintype.card ι
  set N := n - (k + s)
  have hP := (PD_nonneg : 0 ≤ PD d n k)
  have hsub := pr_mono (p := (1 / 2 : ℝ)) half_pos' half_le_one'
    (A := fun x => D d S ρ x ∧ ¬ Good d S ρ false x)
    (B := fun x => BadC d S ρ x ∨
      (∃ π ∈ (univ : Finset ((ι → Bool) × (ι → Bool))), D d S ρ x ∧
        ¬ ∃ v ∉ Zs S ρ, bulk S v x ∧ ob ρ v x = π.1 ∧ ib ρ v x = π.2) ∨
      (D d S ρ x ∧ muE d n k - m ≤ |((Eset d S ρ x).card : ℝ) - muE d n k|) ∨
      (D d S ρ x ∧ m ≤ (Eset d S ρ x).card ∧
        ∃ w ∉ Zs S ρ, bulk S w x ∧ ∀ e ∈ Eset d S ρ x, x (w, e) = false)) (by
      rintro x ⟨hD, hG⟩
      by_contra hn
      simp only [not_or] at hn
      obtain ⟨hC, h2, h8, h9⟩ := hn
      obtain ⟨c1, c3S, c3R, c3O, c5, c6⟩ := common_of_not hD hC
      have hmE : m ≤ (Eset d S ρ x).card := by
        by_contra hlt
        push_neg at hlt
        refine h8 ⟨hD, ?_⟩
        have : ((Eset d S ρ x).card : ℝ) < m := by exact_mod_cast hlt
        rw [abs_sub_comm, abs_of_pos (by linarith)]
        linarith
      refine hG ⟨c1, fun o i => ?_, fun h => absurd h (by simp), fun _ v hvZ hb => ?_, c3S, c3R,
        c3O, c5, c6⟩
      · obtain ⟨v, hvZ, hb, ho, hi⟩ := all_of_not (P := fun π : (ι → Bool) × (ι → Bool) =>
          ∃ v ∉ Zs S ρ, bulk S v x ∧ ob ρ v x = π.1 ∧ ib ρ v x = π.2) hD h2 (o, i) (mem_univ _)
        exact ⟨v, hvZ, hb, ho, hi, fun h => absurd h (by simp)⟩
      · have : ¬ ∀ e ∈ Eset d S ρ x, x (v, e) = false := fun hall =>
          h9 ⟨hD, hmE, v, hvZ, hb, hall⟩
        push_neg at this
        obtain ⟨e, he, hx⟩ := this
        exact ⟨e, (mem_Eset.1 he).1, (mem_Eset.1 he).2, by simpa using hx⟩)
  refine hsub.trans ?_
  have hor := fun A B => pr_or_le (p := (1 / 2 : ℝ)) (ι := Fin n × Fin n) half_pos'
    half_le_one' A B
  refine (hor _ _).trans ?_
  refine (add_le_add le_rfl (hor _ _)).trans ?_
  refine (add_le_add le_rfl (add_le_add le_rfl (hor _ _))).trans ?_
  have bC := pr_BadC hv hk hwf (d := d)
  have b2 : pr (1 / 2) (fun x => ∃ π ∈ (univ : Finset ((ι → Bool) × (ι → Bool))), D d S ρ x ∧
      ¬ ∃ v ∉ Zs S ρ, bulk S v x ∧ ob ρ v x = π.1 ∧ ib ρ v x = π.2) ≤
      4 ^ s * (PD d n k * (1 - (1 / 2) * (1 / 4) ^ s) ^ N) := by
    refine (pr_exists_le half_pos' half_le_one' _ _).trans ?_
    refine (sum_le_card _ _ (PD d n k * (1 - (1 / 2) * (1 / 4) ^ s) ^ N)
      fun π _ => ?_).trans ?_
    · refine pr_no_exists (d := d) hv (fun v x => bulk S v x ∧ ob ρ v x = π.1 ∧
        ib ρ v x = π.2) (fun v _ x h => Or.inl h.1)
        (fun v _ => dep_pat v (fun b o i => b ∧ o = π.1 ∧ i = π.2)) (fun v hvZ => ?_)
      rw [pr_bulk_pat hv hvZ]
      exact mul_le_mul_of_nonneg_right (half_le_bulk hk) (by positivity)
    · rw [card_univ_pat]
  have hμm : 0 < muE d n k - m := by linarith
  have b8 := pr_cheb_E (d := d) hv hk hμm
  have b9 := pr_bulk_miss (d := d) hv hk m
  have heq : PD d n k * epsL d n k m = PD d n k * epsC s n k +
      4 ^ s * (PD d n k * (1 - (1 / 2) * (1 / 4) ^ s) ^ N) +
      PD d n k * (muE d n k / (muE d n k - m) ^ 2) +
      PD d n k * ((N : ℝ) * (2 * (1 / 2) ^ m)) := by
    unfold epsL; simp only; ring
  rw [heq]
  linarith

/-- **Lemma 2, regime `θ m_e < 1`.** -/
theorem pr_bad_S (hv : Valid S ρ k) (hk : 1 ≤ k) (hwf : d.WF) (M : ℕ)
    (hμ : 0 < muE d n k) (hM : muE d n k < M + 1) :
    pr (1 / 2) (fun x => D d S ρ x ∧ ¬ Good d S ρ true x) ≤ PD d n k * epsS d n k M := by
  classical
  set s := Fintype.card ι
  set N := n - (k + s)
  have hP := (PD_nonneg : 0 ≤ PD d n k)
  have hsub := pr_mono (p := (1 / 2 : ℝ)) half_pos' half_le_one'
    (A := fun x => D d S ρ x ∧ ¬ Good d S ρ true x)
    (B := fun x => BadC d S ρ x ∨
      (D d S ρ x ∧ muE d n k ≤ |((Eset d S ρ x).card : ℝ) - muE d n k|) ∨
      (D d S ρ x ∧ (M + 1 : ℝ) - muE d n k ≤ |((Eset d S ρ x).card : ℝ) - muE d n k|) ∨
      (∃ π ∈ (univ : Finset ((ι → Bool) × (ι → Bool))), D d S ρ x ∧
        1 ≤ (Eset d S ρ x).card ∧ (Eset d S ρ x).card ≤ M ∧
        ¬ ∃ v ∉ Zs S ρ, bulk S v x ∧ ob ρ v x = π.1 ∧ ib ρ v x = π.2 ∧
          (fun E₀ v x => ∃ e ∈ E₀, x (v, e) = true) (Eset d S ρ x) v x) ∨
      (∃ π ∈ (univ : Finset ((ι → Bool) × (ι → Bool))), D d S ρ x ∧
        1 ≤ (Eset d S ρ x).card ∧ (Eset d S ρ x).card ≤ M ∧
        ¬ ∃ v ∉ Zs S ρ, bulk S v x ∧ ob ρ v x = π.1 ∧ ib ρ v x = π.2 ∧
          (fun E₀ v x => ∀ e ∈ E₀, x (v, e) = false) (Eset d S ρ x) v x)) (by
      rintro x ⟨hD, hG⟩
      by_contra hn
      simp only [not_or] at hn
      obtain ⟨hC, ha, hb, h1, h2⟩ := hn
      obtain ⟨c1, c3S, c3R, c3O, c5, c6⟩ := common_of_not hD hC
      have hE1 : 1 ≤ (Eset d S ρ x).card := by
        by_contra hlt
        push_neg at hlt
        have : (Eset d S ρ x).card = 0 := by omega
        refine ha ⟨hD, ?_⟩
        rw [this, Nat.cast_zero, zero_sub, abs_neg, abs_of_pos hμ]
      have hEM : (Eset d S ρ x).card ≤ M := by
        by_contra hlt
        push_neg at hlt
        refine hb ⟨hD, ?_⟩
        have : (M + 1 : ℝ) ≤ (Eset d S ρ x).card := by exact_mod_cast hlt
        rw [abs_of_pos (by linarith)]
        linarith
      refine hG ⟨c1, fun o i => ?_, fun _ o i => ?_, fun h => absurd h (by simp), c3S, c3R,
        c3O, c5, c6⟩
      · have : ∃ v ∉ Zs S ρ, bulk S v x ∧ ob ρ v x = o ∧ ib ρ v x = i ∧
            ∃ e ∈ Eset d S ρ x, x (v, e) = true := by
          by_contra hc; exact h1 ⟨(o, i), mem_univ _, hD, hE1, hEM, hc⟩
        obtain ⟨v, hvZ, hbk, ho, hi, e, he, hx⟩ := this
        exact ⟨v, hvZ, hbk, ho, hi, fun _ => ⟨e, (mem_Eset.1 he).1, (mem_Eset.1 he).2, hx⟩⟩
      · have : ∃ v ∉ Zs S ρ, bulk S v x ∧ ob ρ v x = o ∧ ib ρ v x = i ∧
            ∀ e ∈ Eset d S ρ x, x (v, e) = false := by
          by_contra hc; exact h2 ⟨(o, i), mem_univ _, hD, hE1, hEM, hc⟩
        obtain ⟨v, hvZ, hbk, ho, hi, hall⟩ := this
        exact ⟨v, hvZ, hbk, ho, hi, fun e heZ hE => hall e (mem_Eset.2 ⟨heZ, hE⟩)⟩)
  refine hsub.trans ?_
  have hor := fun A B => pr_or_le (p := (1 / 2 : ℝ)) (ι := Fin n × Fin n) half_pos'
    half_le_one' A B
  refine (hor _ _).trans ?_
  refine (add_le_add le_rfl (hor _ _)).trans ?_
  refine (add_le_add le_rfl (add_le_add le_rfl (hor _ _))).trans ?_
  refine (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl (hor _ _)))).trans ?_
  have bC := pr_BadC hv hk hwf (d := d)
  have ba := pr_cheb_E (d := d) hv hk hμ
  have hMμ : 0 < (M + 1 : ℝ) - muE d n k := by linarith
  have bb := pr_cheb_E (d := d) hv hk hMμ
  have hs4 : (0 : ℝ) ≤ (1 / 4) ^ s := by positivity
  have hs41 : (1 / 4 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have b1 : pr (1 / 2) (fun x => ∃ π ∈ (univ : Finset ((ι → Bool) × (ι → Bool))), D d S ρ x ∧
        1 ≤ (Eset d S ρ x).card ∧ (Eset d S ρ x).card ≤ M ∧
        ¬ ∃ v ∉ Zs S ρ, bulk S v x ∧ ob ρ v x = π.1 ∧ ib ρ v x = π.2 ∧
          (fun E₀ v x => ∃ e ∈ E₀, x (v, e) = true) (Eset d S ρ x) v x) ≤
      4 ^ s * (PD d n k * (1 - (1 / 2) * (1 / 4) ^ s / 2) ^ (N - M)) := by
    refine (pr_exists_le half_pos' half_le_one' _ _).trans ?_
    refine (sum_le_card _ _ (PD d n k * (1 - (1 / 2) * (1 / 4) ^ s / 2) ^ (N - M))
      fun π _ => ?_).trans ?_
    · refine pr_pat_E (d := d) hv hk M π.1 π.2 (fun E₀ v x => ∃ e ∈ E₀, x (v, e) = true)
        (fun E₀ v => dep_sees v E₀) (by norm_num) (fun E₀ v h1 _ => ?_) (by nlinarith)
      rw [pr_sees]
      have : (1 / 2 : ℝ) ^ E₀.card ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num)
        (by omega)
      linarith
    · rw [card_univ_pat]
  have b2 : pr (1 / 2) (fun x => ∃ π ∈ (univ : Finset ((ι → Bool) × (ι → Bool))), D d S ρ x ∧
        1 ≤ (Eset d S ρ x).card ∧ (Eset d S ρ x).card ≤ M ∧
        ¬ ∃ v ∉ Zs S ρ, bulk S v x ∧ ob ρ v x = π.1 ∧ ib ρ v x = π.2 ∧
          (fun E₀ v x => ∀ e ∈ E₀, x (v, e) = false) (Eset d S ρ x) v x) ≤
      4 ^ s * (PD d n k * (1 - (1 / 2) ^ M * (1 / 4) ^ s / 2) ^ (N - M)) := by
    refine (pr_exists_le half_pos' half_le_one' _ _).trans ?_
    refine (sum_le_card _ _ (PD d n k * (1 - (1 / 2) ^ M * (1 / 4) ^ s / 2) ^ (N - M))
      fun π _ => ?_).trans ?_
    · have hM0 : (0 : ℝ) ≤ (1 / 2) ^ M := by positivity
      have hM1 : (1 / 2 : ℝ) ^ M ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      refine pr_pat_E (d := d) hv hk M π.1 π.2 (fun E₀ v x => ∀ e ∈ E₀, x (v, e) = false)
        (fun E₀ v => dep_miss v E₀) hM0 (fun E₀ v _ h2 => ?_) (by nlinarith)
      rw [pr_miss]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h2
    · rw [card_univ_pat]
  have heq : PD d n k * epsS d n k M = PD d n k * epsC s n k +
      PD d n k * (muE d n k / muE d n k ^ 2) +
      PD d n k * (muE d n k / ((M + 1 : ℝ) - muE d n k) ^ 2) +
      4 ^ s * (PD d n k * (1 - (1 / 2) * (1 / 4) ^ s / 2) ^ (N - M)) +
      4 ^ s * (PD d n k * (1 - (1 / 2) ^ M * (1 / 4) ^ s / 2) ^ (N - M)) := by
    unfold epsS; simp only
    rw [show muE d n k / muE d n k ^ 2 = 1 / muE d n k by field_simp]
    ring
  rw [heq]
  linarith

end Modal.S223
