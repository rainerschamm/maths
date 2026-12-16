import Maths.Statements.S017
import Maths.Statements.S001
import Maths.Random.S006Phi
import Maths.Random.S006Asym

/-!
# S6 (monograph Theorem 4.6, `thm:K6`): `K_6` (pattern 6) is absent, with the rate `O(1/log n)`

Monograph, chapter 4, section on kernels; statement file `006-k6-absent.md`. `K_6` is the frame of
`𝒞` with two non-central points whose only arrows among `y₁, y₂` are `y₁ → y₂` and `y₂ → y₁`
(pattern 6; `K6 = s017codeFrame 2 6`, equal to `pattern2 6` of S5, `K6_eq_pattern`).

**Theorem 6.** For every `0 < p < 1` the expected number `E X_n` of `K_6`-partitions of `𝒢_n` is
`O(1/log n)`, so `K_6` is absent. The statement file sharpens this to
`E X_n ≤ (4e/(πL))(1 + o(1))`, `L = log_{1/q} n`.

## Statements

* `s006Count p K6 n` (`Maths/Random/S006Phi.lean`) is the expected number of `K_6`-partitions:
  `∑_f Pr(f : 𝒢_n → K_6 is a surjective p-morphism)`.
* `S006_count_le`: `E X_n ≤ D_n`, the double sum of `Maths/Random/S006Sum.lean` (the book's
  inequalities (2) and (3)); `S006_bound`: the explicit bound for `n ≥ 2`, `8L ≤ √n`:
  `E X_n ≤ (e^{1/2} B₂ + n e^{λL²/4 - √n/2})² + n² e^{-7λL²/4}`, with `B₂` the bound of Lemma 2.
* **S6** (`S006`): for every `ε > 0`, eventually `E X_n ≤ (4e/π + ε)/L`, i.e. the book's
  `E X_n ≤ (4e/(πL))(1 + o(1))`.
* `S006_isBigO`: `E X_n = O(1/log n)`, the monograph's statement.
* `S006_absent`: `K_6` is absent (from the first moment); `S006_chi`: `χ_{K_6} ∈ ML^as \ ML^r`.
* `S006_absent_via_kernel`: the same absence from S3, since `{y₂}` is a kernel of `K_6`
  (`K6_kernel`); this is why the monograph marks S6 "superseded by S3".

## What is and is not verified

The bound with the book's main term `4e/(πL)` is verified, for every `0 < p < 1`. The book's
cases A to C are regrouped (some `kᵢ > 2L`; both `≤ L/2` or one `≤ L/2`), which only changes the
error terms; the main term (case D, the square of Lemma 2's sum, with `e` from `e^{1/2}` twice) is
the book's. Not verified: the remark that the rate cannot be improved (numerics only in the source),
and the remarks on `K₃`, `K₄`, `F₂` and the table.
-/

namespace Modal

open Modal.Random Finset Filter Topology Real

/-- `K_6`: among `y₁, y₂` only the arrows `y₁ → y₂` and `y₂ → y₁` (pattern 6). -/
def K6 : Option (Fin 2) → Option (Fin 2) → Prop := s017codeFrame 2 6

instance : DecidableRel K6 := inferInstanceAs (DecidableRel (s017codeFrame 2 6))

lemma K6_eq_pattern : K6 = pattern2 6 := s017codeFrame_two 6

lemma K6_central : IsCentral K6 none := s017codeFrame_central 2 6

/-- `{y₂}` is a kernel of `K_6`. -/
lemma K6_kernel : IsKernel K6 {some 1} := by
  refine ⟨⟨some 1, rfl⟩, ?_, ?_⟩
  · intro u hu v hv
    rw [Set.mem_singleton_iff] at hu hv
    subst hu hv
    decide
  · intro u hu
    refine ⟨some 1, rfl, ?_⟩
    rcases u with _ | i
    · exact rfl
    · fin_cases i
      · exact rfl
      · exact absurd rfl hu

variable {p : ℝ} {n : ℕ}

/-- `Φ` for `K_6` keeps four factors: no arrows inside the clusters of `y₁`, `y₂`, and every
point of the cluster of `x` sees both (the book's (2), before `1 - z ≤ e^{-z}`). -/
lemma s006_phi_K6_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (f : Fin n → Option (Fin 2)) :
    ∏ c, ∏ t, s006fac p K6 f c t ≤
      (1 - p) ^ (s006cnt f (some 0) ^ 2) * (1 - p) ^ (s006cnt f (some 1) ^ 2) *
        ((1 - (1 - p) ^ s006cnt f (some 0)) * (1 - (1 - p) ^ s006cnt f (some 1))) ^
          (n - s006cnt f (some 0) - s006cnt f (some 1)) := by
  refine (s006_phi_le hp hp1 K6 f
    {(some 0, some 0), (some 1, some 1), (none, some 0), (none, some 1)}).trans (le_of_eq ?_)
  rw [prod_insert (by decide), prod_insert (by decide), prod_insert (by decide),
    prod_singleton]
  have hsum := s006_sum_cnt f
  rw [Fintype.sum_option, Fin.sum_univ_two] at hsum
  have ha : s006cnt f none = n - s006cnt f (some 0) - s006cnt f (some 1) := by omega
  have e1 : K6 (some 0) (some 0) ↔ False := by decide
  have e2 : K6 (some 1) (some 1) ↔ False := by decide
  have e3 : K6 none (some 0) := rfl
  have e4 : K6 none (some 1) := rfl
  simp only [s006fac, e1, e2, e3, e4, ite_true, ite_false, ← ha]
  rw [← pow_mul, ← pow_mul, ← sq, ← sq, mul_pow]
  ring

/-- The clusters of `y₁` and `y₂`. -/
def s006fib (f : Fin n → Option (Fin 2)) : Finset (Fin n) × Finset (Fin n) :=
  (univ.filter fun u => f u = some 0, univ.filter fun u => f u = some 1)

lemma s006fib_injective : Function.Injective (s006fib (n := n)) := by
  intro f f' h
  simp only [s006fib, Prod.mk.injEq] at h
  funext u
  have h0 : f u = some 0 ↔ f' u = some 0 := by
    have := congrArg (fun A => u ∈ A) h.1; simpa using this
  have h1 : f u = some 1 ↔ f' u = some 1 := by
    have := congrArg (fun A => u ∈ A) h.2; simpa using this
  have key : ∀ x y : Option (Fin 2), (x = some 0 ↔ y = some 0) →
      (x = some 1 ↔ y = some 1) → x = y := by decide
  exact key _ _ h0 h1

/-- The sum over surjective maps, by the pair of clusters of `y₁`, `y₂` (both non-empty). -/
lemma s006_sum_surj_le (G : ℕ → ℕ → ℝ) (hG0 : ∀ k₁ k₂, 0 ≤ G k₁ k₂) :
    ∑ f ∈ (univ : Finset (Fin n → Option (Fin 2))).filter (fun f => Function.Surjective f),
        G (s006fib f).1.card (s006fib f).2.card ≤
      ∑ A ∈ (univ : Finset (Finset (Fin n))).filter (fun A => A.Nonempty),
        ∑ B ∈ (univ : Finset (Finset (Fin n))).filter (fun A => A.Nonempty), G A.card B.card := by
  classical
  set N := (univ : Finset (Finset (Fin n))).filter (fun A => A.Nonempty)
  set Sf := (univ : Finset (Fin n → Option (Fin 2))).filter (fun f => Function.Surjective f)
  have himg : Sf.image s006fib ⊆ N ×ˢ N := by
    intro AB hAB
    obtain ⟨f, hf, rfl⟩ := mem_image.1 hAB
    have hs := (mem_filter.1 hf).2
    obtain ⟨u0, hu0⟩ := hs (some 0)
    obtain ⟨u1, hu1⟩ := hs (some 1)
    simp only [N, s006fib, mem_product, mem_filter, mem_univ, true_and]
    exact ⟨⟨u0, by simp [hu0]⟩, ⟨u1, by simp [hu1]⟩⟩
  rw [← sum_product (s := N) (t := N) (f := fun AB => G AB.1.card AB.2.card),
    ← sum_image (s := Sf) (g := s006fib) (f := fun AB => G AB.1.card AB.2.card)
      (fun f _ f' _ h => s006fib_injective h)]
  exact sum_le_sum_of_subset_of_nonneg himg fun AB _ _ => hG0 _ _

/-- **The book's (2) and (3)**: `E X_n ≤ D_n`. -/
theorem S006_count_le (hp : 0 ≤ p) (hp1 : p ≤ 1) : s006Count p K6 n ≤ s006D (1 - p) n := by
  classical
  have hq0 : 0 ≤ 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  have hG0 : ∀ k₁ k₂ : ℕ, 0 ≤ (1 - p) ^ (k₁ ^ 2) * (1 - p) ^ (k₂ ^ 2) *
      ((1 - (1 - p) ^ k₁) * (1 - (1 - p) ^ k₂)) ^ (n - k₁ - k₂) := fun k₁ k₂ => by
    have := pow_le_one₀ (n := k₁) hq0 hq1
    have := pow_le_one₀ (n := k₂) hq0 hq1
    have : 0 ≤ (1 - (1 - p) ^ k₁) * (1 - (1 - p) ^ k₂) := mul_nonneg (by linarith) (by linarith)
    positivity
  rw [s006_count_eq, ← sum_filter]
  refine (sum_le_sum fun f _ => s006_phi_K6_le hp hp1 f).trans ?_
  refine (s006_sum_surj_le (fun k₁ k₂ => (1 - p) ^ (k₁ ^ 2) * (1 - p) ^ (k₂ ^ 2) *
      ((1 - (1 - p) ^ k₁) * (1 - (1 - p) ^ k₂)) ^ (n - k₁ - k₂)) hG0).trans (le_of_eq ?_)
  rw [sum_congr rfl fun A _ => s006_sum_nonempty (fun k₂ => (1 - p) ^ (A.card ^ 2) *
      (1 - p) ^ (k₂ ^ 2) * ((1 - (1 - p) ^ A.card) * (1 - (1 - p) ^ k₂)) ^ (n - A.card - k₂)),
    s006_sum_nonempty (fun k₁ => ∑ k₂ ∈ Icc 1 n, (n.choose k₂ : ℝ) * ((1 - p) ^ (k₁ ^ 2) *
      (1 - p) ^ (k₂ ^ 2) * ((1 - (1 - p) ^ k₁) * (1 - (1 - p) ^ k₂)) ^ (n - k₁ - k₂)))]
  unfold s006D s006c
  refine sum_congr rfl fun k₁ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k₂ _ => ?_
  ring

/-- **The explicit bound**, for `n ≥ 2` with `8L ≤ √n`. -/
theorem S006_bound (hp0 : 0 < p) (hp1 : p < 1) (hn : 2 ≤ n)
    (h8 : 8 * s002L (1 - p) n ≤ √(n : ℝ)) :
    s006Count p K6 n ≤
      (Real.exp (1 / 2) * s006B2 (1 - p) n + n * (Real.exp (Real.log (1 / (1 - p)) *
        s002L (1 - p) n ^ 2 / 4) * Real.exp (-(√(n : ℝ) / 2)))) ^ 2 +
      (n : ℝ) ^ 2 * Real.exp (-(7 / 4 * Real.log (1 / (1 - p)) * s002L (1 - p) n ^ 2)) :=
  (S006_count_le hp0.le hp1.le).trans (s006D_le (by linarith) (by linarith) hn h8)

/-- **S6** (monograph Theorem 4.6) with the book's constant: for every `ε > 0`, eventually
`E X_n ≤ (4e/π + ε) / L`, `L = log_{1/q} n`. -/
theorem S006 (hp0 : 0 < p) (hp1 : p < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, s006Count p K6 n ≤ (4 * Real.exp 1 / π + ε) / s002L (1 - p) n := by
  filter_upwards [s006D_rate (q := 1 - p) (by linarith) (by linarith) hε,
    eventually_ge_atTop 2] with n h hn
  have hL := s006_L_pos (q := 1 - p) (by linarith) (by linarith) hn
  rw [le_div_iff₀ hL, mul_comm]
  exact (mul_le_mul_of_nonneg_left (S006_count_le hp0.le hp1.le) hL.le).trans h

lemma s006_count_nonneg (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) : 0 ≤ s006Count p K6 n :=
  sum_nonneg fun _ _ => prob_nonneg hp hp1 _

/-- **S6**, the monograph's form: `E X_n = O(1/log n)`. -/
theorem S006_isBigO (hp0 : 0 < p) (hp1 : p < 1) :
    (fun n : ℕ => s006Count p K6 n) =O[atTop] (fun n : ℕ => 1 / Real.log n) := by
  have hlam := s006_lam_pos (q := 1 - p) (by linarith) (by linarith)
  refine Asymptotics.IsBigO.of_bound ((4 * Real.exp 1 / π + 1) * Real.log (1 / (1 - p))) ?_
  filter_upwards [S006 hp0 hp1 one_pos, eventually_ge_atTop 2] with n h hn
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  rw [Real.norm_of_nonneg (s006_count_nonneg hp0.le hp1.le n),
    Real.norm_of_nonneg (by positivity)]
  refine h.trans (le_of_eq ?_)
  unfold s002L
  field_simp

/-- `K_6` is absent: `Pr(𝒢_n ↠ K_6) ≤ E X_n → 0`. -/
theorem S006_absent (hp0 : 0 < p) (hp1 : p < 1) : Absent p K6 := by
  have hL := s006_tendsto_L (q := 1 - p) (by linarith) (by linarith)
  have hlim : Tendsto (fun n : ℕ => (4 * Real.exp 1 / π + 1) / s002L (1 - p) n) atTop (𝓝 0) :=
    hL.const_div_atTop _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => prob_nonneg hp0.le hp1.le _) ?_
  filter_upwards [S006 hp0 hp1 one_pos] with n h
  exact (s006_prob_mapsOnto_le hp0.le hp1.le K6).trans h

/-- `χ_{K_6} ∈ ML^as \ ML^r`. -/
theorem S006_chi (hp0 : 0 < p) (hp1 : p < 1) :
    chi K6 ∈ MLas p (Option (Fin 2)) ∧ chi K6 ∉ MLr (Option (Fin 2)) :=
  ⟨(chi_mem_MLas_iff_absent hp0 hp1.le K6).2 (S006_absent hp0 hp1),
    (chi_notMem_MLr_iff K6).2 ⟨none, K6_central⟩⟩

/-- The absence of `K_6` also follows from S3: `{y₂}` is a kernel. -/
theorem S006_absent_via_kernel (hp0 : 0 < p) (hp1 : p < 1) : Absent p K6 :=
  (Modal.Random.S003 hp0 hp1 K6_kernel).1

end Modal
