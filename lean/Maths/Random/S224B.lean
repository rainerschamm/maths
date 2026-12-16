import Maths.Random.S224Beta

/-!
# S224: Lemma B at one size

`lemmaB`: with `ε`, `η` as in the book (`η` the genericity margin, `|δ(K, M) - 1| ≥ η`; `ε` small
against `1/q`, `θ 4^{-s}` and `η`), and the means of the classes close to `θ ω'(π) k`,

`P(D_Z ∧ ¬ H_Z) ≤ P(D_Z) (Cheb + Bexpr)`,

with `Cheb` the Chebyshev bounds for the sizes (`SZ`: every `|S_I|` within `εk` of `k/q`, every
`|N_π|` within `εk` of `θ ω'(π) k`), and `Bexpr` the bound of `beta_le` with `c₁ = min(1/2q,
θ 4^{-s}/2)`, `B = |Π|(θ+1)k`, `L₁ = (1 - η/2) k`, `L₂ = (1 + η/2) k`.
-/

set_option linter.unusedSectionVars false

namespace Modal.S224

open Modal.S223 Modal.Random Modal.S236 Finset
open Modal.S207 (Rx)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : Dat ι} {n : ℕ}
variable {S : Finset (Fin n)} {ρ : ι → Fin n} {k : ℕ}

/-! ## Cardinalities -/

lemma card_SA {y : KeyT ι n} (hall : ∀ a ∈ S, y.2 a ∈ parts d) {K : Finset (ι → Bool)} :
    (SA S y K).card = ∑ I ∈ parts d \ K, (S0 S y I).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := y.2) (t := parts d \ K) (fun a ha => by
    obtain ⟨h1, h2⟩ := mem_SA.1 ha; exact mem_sdiff.2 ⟨hall a h1, h2⟩)]
  refine Finset.sum_congr rfl fun I hI => congrArg card ?_
  ext a
  simp only [mem_filter, mem_SA, mem_S0]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ (mem_sdiff.1 hI).2⟩, h2⟩

lemma card_NB {y : KeyT ι n} (M : Finset (ι → Bool)) :
    (NB S ρ y M).card = ∑ π ∈ M, (N0 S ρ y π).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun e => (y.1 e).getD (fun _ => false)) (t := M)
    (fun e he => by
      obtain ⟨-, π, hπ, e'⟩ := mem_NB.1 he; simp [e', hπ])]
  refine Finset.sum_congr rfl fun π hπ => congrArg card ?_
  ext e
  simp only [mem_filter, mem_NB, mem_N0]
  constructor
  · rintro ⟨⟨h1, π', -, h2⟩, h3⟩; rw [h2] at h3 ⊢; simp only [Option.getD_some] at h3
    exact ⟨h1, by rw [h3]⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, π, hπ, h2⟩, by simp [h2]⟩

lemma w_ge {π : ι → Bool} (hπ : π ∈ Pi d) : (1 / 4 : ℝ) ^ Fintype.card ι ≤ w d π := by
  unfold w; obtain ⟨i, hi⟩ := mem_Pi.1 hπ; exact shareP_ge _ ⟨π, i, rfl, hi⟩

lemma w_le (π : ι → Bool) : w d π ≤ 1 := shareP_le_one _

/-! ## The sizes -/

variable (d S ρ) in
/-- The sizes of the parts and classes of a key are close to their means. -/
def SZ (θ ε : ℝ) (k : ℕ) (y : KeyT ι n) : Prop :=
  (∀ I ∈ parts d, |((S0 S y I).card : ℝ) - k / (parts d).card| ≤ ε * k) ∧
  (∀ π ∈ Pi d, |((N0 S ρ y π).card : ℝ) - θ * w d π * k| ≤ ε * k)

/-- The constants of Lemma B. -/
structure Par (d : Dat ι) (θ ε η : ℝ) : Prop where
  θpos : 0 < θ
  εpos : 0 < ε
  ε1 : ε ≤ 1
  εq : ε ≤ 1 / (2 * (parts d).card)
  εN : ε ≤ θ / (2 * 4 ^ Fintype.card ι)
  εη : ((parts d).card + (Pi d).card) * ε ≤ η / 2
  gen : ∀ K M, K.Nonempty → K ⊆ parts d → M ⊆ Pi d → η ≤ |del d θ K M - 1|

/-- `c₁`. -/
noncomputable def c1 (d : Dat ι) (θ : ℝ) : ℝ :=
  min (1 / (2 * (parts d).card)) (θ / (2 * 4 ^ Fintype.card ι))

lemma c1_pos {θ : ℝ} (hθ : 0 < θ) : 0 < c1 d θ := by
  have := parts_card_pos d
  unfold c1; exact lt_min (by positivity) (by positivity)

section sizes

variable {θ ε η : ℝ} (hp : Par d θ ε η) {y : KeyT ι n} (hsz : SZ d S ρ θ ε k y)
include hp hsz

lemma sz_S {I : ι → Bool} (hI : I ∈ parts d) : c1 d θ * k ≤ (S0 S y I).card := by
  have h := hsz.1 I hI
  have hq := parts_card_pos d
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h1 : c1 d θ ≤ 1 / (2 * (parts d).card) := min_le_left _ _
  have h2 : (k : ℝ) / (parts d).card - ε * k ≤ (S0 S y I).card := by
    have := neg_abs_le (((S0 S y I).card : ℝ) - k / (parts d).card); linarith
  have h3 : ε * k ≤ 1 / (2 * (parts d).card) * k := mul_le_mul_of_nonneg_right hp.εq hk
  have h4 : c1 d θ * k ≤ 1 / (2 * (parts d).card) * k := mul_le_mul_of_nonneg_right h1 hk
  have e : (k : ℝ) / (parts d).card = 2 * (1 / (2 * (parts d).card) * k) := by
    field_simp
  linarith

lemma sz_N {π : ι → Bool} (hπ : π ∈ Pi d) : c1 d θ * k ≤ (N0 S ρ y π).card := by
  have h := hsz.2 π hπ
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hw := w_ge (d := d) hπ
  have h1 : c1 d θ ≤ θ / (2 * 4 ^ Fintype.card ι) := min_le_right _ _
  have h2 : θ * w d π * k - ε * k ≤ (N0 S ρ y π).card := by
    have := neg_abs_le (((N0 S ρ y π).card : ℝ) - θ * w d π * k); linarith
  have h3 : ε * k ≤ θ / (2 * 4 ^ Fintype.card ι) * k := mul_le_mul_of_nonneg_right hp.εN hk
  have h4 : c1 d θ * k ≤ θ / (2 * 4 ^ Fintype.card ι) * k := mul_le_mul_of_nonneg_right h1 hk
  have h5 : θ * (1 / 4) ^ Fintype.card ι * k ≤ θ * w d π * k := by
    have := hp.θpos; gcongr
  have e : θ * (1 / 4 : ℝ) ^ Fintype.card ι * k = 2 * (θ / (2 * 4 ^ Fintype.card ι) * k) := by
    rw [one_div_pow]; field_simp
  linarith

lemma sz_N_le {π : ι → Bool} (hπ : π ∈ Pi d) : ((N0 S ρ y π).card : ℝ) ≤ (θ + 1) * k := by
  have h := hsz.2 π hπ
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have := le_abs_self (((N0 S ρ y π).card : ℝ) - θ * w d π * k)
  have h1 : θ * w d π * k ≤ θ * k := by
    have := w_le (d := d) π; have := hp.θpos
    calc θ * w d π * k ≤ θ * 1 * k := by gcongr
      _ = θ * k := by ring
  have h2 : ε * k ≤ k := by have := hp.ε1; nlinarith
  linarith

/-- The sum over the parts outside `K`. -/
lemma sum_S_bounds {K : Finset (ι → Bool)} (hK : K ⊆ parts d) :
    |(∑ I ∈ parts d \ K, ((S0 S y I).card : ℝ)) - (1 - K.card / (parts d).card) * k| ≤
      (parts d).card * ε * k := by
  have hq := parts_card_pos d
  have hc : ((parts d \ K).card : ℝ) = (parts d).card - K.card := by
    rw [card_sdiff_of_subset hK, Nat.cast_sub (card_le_card hK)]
  have e : (1 - K.card / (parts d).card) * (k : ℝ) =
      ∑ _I ∈ parts d \ K, (k : ℝ) / (parts d).card := by
    rw [sum_const, nsmul_eq_mul, hc]; field_simp
  rw [e, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ I ∈ parts d \ K, |((S0 S y I).card : ℝ) - k / (parts d).card|
      ≤ ∑ _I ∈ parts d \ K, ε * k := sum_le_sum fun I hI => hsz.1 I (mem_sdiff.1 hI).1
    _ = (parts d \ K).card * (ε * k) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (parts d).card * (ε * k) := by
        have : (0 : ℝ) ≤ ε * k := by have := hp.εpos; positivity
        have h5 : (parts d \ K).card ≤ (parts d).card := card_le_card sdiff_subset
        gcongr
    _ = _ := by ring

lemma sum_N_bounds {M : Finset (ι → Bool)} (hM : M ⊆ Pi d) :
    |(∑ π ∈ M, ((N0 S ρ y π).card : ℝ)) - θ * wM d M * k| ≤ (Pi d).card * ε * k := by
  have e : θ * wM d M * k = ∑ π ∈ M, θ * w d π * k := by
    unfold wM; rw [Finset.mul_sum, Finset.sum_mul]
  rw [e, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ π ∈ M, |((N0 S ρ y π).card : ℝ) - θ * w d π * k|
      ≤ ∑ _π ∈ M, ε * k := sum_le_sum fun π hπ => hsz.2 π (hM hπ)
    _ = M.card * (ε * k) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (Pi d).card * (ε * k) := by
        have : (0 : ℝ) ≤ ε * k := by have := hp.εpos; positivity
        have h5 : M.card ≤ (Pi d).card := card_le_card hM
        gcongr
    _ = _ := by ring

lemma sum_SN_bounds (hall : ∀ a ∈ S, y.2 a ∈ parts d) {K M : Finset (ι → Bool)}
    (hK : K ⊆ parts d) (hM : M ⊆ Pi d) :
    |(((SA S y K).card + (NB S ρ y M).card : ℕ) : ℝ) - del d θ K M * k| ≤ η / 2 * k := by
  have h1 := sum_S_bounds hp hsz hK
  have h2 := sum_N_bounds hp hsz hM
  have e : (((SA S y K).card + (NB S ρ y M).card : ℕ) : ℝ) - del d θ K M * k =
      ((∑ I ∈ parts d \ K, ((S0 S y I).card : ℝ)) - (1 - K.card / (parts d).card) * k) +
      ((∑ π ∈ M, ((N0 S ρ y π).card : ℝ)) - θ * wM d M * k) := by
    rw [card_SA hall, card_NB]; push_cast; unfold del; ring
  rw [e]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h3 := hp.εη
  have h4 : ((parts d).card + (Pi d).card) * ε * k ≤ η / 2 * k := mul_le_mul_of_nonneg_right h3 hk
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ (parts d).card * ε * k + (Pi d).card * ε * k := add_le_add h1 h2
    _ ≤ _ := by linarith

end sizes

end Modal.S224
