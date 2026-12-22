import Maths.Random.S200Rows

/-!
# S56 / S55(b), part 2: the first moment of the `221`-partitions at one size

For a set `S` of `k` points, `s055Good x S` (Lemma 31) implies: `S` is independent, and some
point outside `S ∪ C` sends no arrow into `C = Z(S) \ S` (`s056_weak_of_good`). The class `C` is
determined by the arrows that end in `S`, the second event by those that end in `C`, so

  `Pr(S good) ≤ ∑_C Pr(S independent, Z(S) \ S = C) · min(1, n q^{|C|})`   (`s056_pr_good_le_sum`).

If `min(1, n q^c) ≤ A r^c` for all `c`, the sum is a binomial sum (`s056_pr_good_le`):

  `Pr(S good) ≤ q^{k²} · A · (q^k r + 1 - q^k)^{n-k}`,

and so (`s056_first_moment`), with any choice of `A_k`, `r_k` for each size,

  `Pr(𝒢_n ↠ 221) ≤ ∑_{k=1}^{n} C(n,k) q^{k²} A_k (q^k r_k + 1 - q^k)^{n-k}`.

This replaces the book's sum `∑_c b_{k,c} D'_{k,c}` (Theorem 55(b)): only `D' ≤ min(1, n q^c)`
is used (the set `B = Z(C)` is non-empty), and the sum over `c` is done exactly by the
exponential-moment trick `min(1, y) ≤ y^s`.
-/

namespace Modal.Random

open Finset

variable {n : ℕ} {p : ℝ}

/-- Some point outside `S ∪ C` sends no arrow into `C`. -/
def s056Q (S C : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∃ u ∈ (S ∪ C)ᶜ, ¬ s055Sees x u C

lemma s056_weak_of_good {x : Fin n × Fin n → Bool} {S : Finset (Fin n)} (h : s055Good x S) :
    s055Ind S x ∧ s056Q S (s055cls x S) x := by
  obtain ⟨-, hind, -, hsee, ⟨u, hu⟩, -, -⟩ := h
  refine ⟨hind, u, ?_, ?_⟩
  · rw [mem_compl]
    intro huS
    obtain ⟨v, hv, hxv⟩ := hsee u huS
    rw [s055_mem_Z.1 hu v hv] at hxv
    exact Bool.false_ne_true hxv
  · rw [s055_not_sees_iff]
    exact s055_mem_Z.1 hu

lemma s056_dep_Q (S C : Finset (Fin n)) : DependsOn (s056Q S C) {i : Fin n × Fin n | i.2 ∈ C} :=
  fun x y h => by
    unfold s056Q
    exact exists_congr fun u => and_congr_right fun _ => not_congr (s055_dep_sees u C x y h)

lemma s056_pr_Q_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (S C : Finset (Fin n)) :
    pr p (s056Q S C) ≤ min 1 ((n : ℝ) * (1 - p) ^ C.card) := by
  refine le_min ?_ ?_
  · have := pr_mono (p := p) hp hp1 (A := s056Q S C) (B := fun _ => True) (fun _ _ => trivial)
    rwa [pr_true] at this
  · refine (s055_pr_exists_noSee hp hp1 (S ∪ C)ᶜ C).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith) _)
    have : ((S ∪ C)ᶜ).card ≤ n := by
      simpa using Finset.card_le_univ ((S ∪ C)ᶜ)
    exact_mod_cast this

/-- `Pr(S good) ≤ ∑_C Pr(S independent, class C) · w(|C|)` for any `w(c) ≥ min(1, n q^c)`. -/
theorem s056_pr_good_le_sum (hp : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset (Fin n)) (w : ℕ → ℝ)
    (hw : ∀ c, min 1 ((n : ℝ) * (1 - p) ^ c) ≤ w c) :
    pr p (fun x => s055Good x S) ≤
      ∑ C ∈ Sᶜ.powerset, pr p (fun x => s055Ind S x ∧ s055cls x S = C) * w C.card := by
  classical
  have h1 : pr p (fun x => s055Good x S) ≤
      pr p (fun x => s055cls x S ∈ Sᶜ.powerset ∧
        (s055Ind S x ∧ s056Q S (s055cls x S) x)) :=
    pr_mono hp hp1 fun x hx =>
      ⟨mem_powerset.2 (s200_cls_sub x S), s056_weak_of_good hx⟩
  refine h1.trans ?_
  rw [s200_pr_mem_sum]
  refine Finset.sum_le_sum fun C hC => ?_
  have hCS : Disjoint C S :=
    Finset.disjoint_left.2 fun u hu hS => mem_compl.1 (mem_powerset.1 hC hu) hS
  have e : pr p (fun x => s055cls x S = C ∧ (s055Ind S x ∧ s056Q S (s055cls x S) x)) =
      pr p (fun x => (s055Ind S x ∧ s055cls x S = C) ∧ s056Q S C x) :=
    pr_congr fun x => by
      constructor
      · rintro ⟨h, h1, h2⟩
        rw [h] at h2
        exact ⟨⟨h1, h⟩, h2⟩
      · rintro ⟨⟨h1, h⟩, h2⟩
        rw [← h] at h2
        exact ⟨h, h1, h2⟩
  have hdep : DependsOn (fun x => s055Ind S x ∧ s055cls x S = C)
      {i : Fin n × Fin n | i.2 ∈ S} := fun x y h => by
    change (s055Ind S x ∧ s055cls x S = C) ↔ (s055Ind S y ∧ s055cls y S = C)
    rw [s055_dep_cls S h, s055_dep_ind S x y h]
  have hdisj : Disjoint {i : Fin n × Fin n | i.2 ∈ S} {i : Fin n × Fin n | i.2 ∈ C} :=
    Set.disjoint_left.2 fun i h1 h2 => Finset.disjoint_left.1 hCS h2 h1
  rw [e, pr_and hdep (s056_dep_Q S C) hdisj]
  exact mul_le_mul_of_nonneg_left ((s056_pr_Q_le hp hp1 S C).trans (hw _)) (pr_nonneg hp hp1 _)

/-- **One set.** If `min(1, n q^c) ≤ A r^c` for all `c`, then
`Pr(S good) ≤ q^{k²} A (q^k r + 1 - q^k)^{n-k}`. -/
theorem s056_pr_good_le (hp : 0 ≤ p) (hp1 : p ≤ 1) {S : Finset (Fin n)} {k : ℕ}
    (hS : S.card = k) (A r : ℝ) (hA : ∀ c, min 1 ((n : ℝ) * (1 - p) ^ c) ≤ A * r ^ c) :
    pr p (fun x => s055Good x S) ≤
      (1 - p) ^ (k ^ 2) * A * ((1 - p) ^ k * r + (1 - (1 - p) ^ k)) ^ (n - k) := by
  classical
  refine (s056_pr_good_le_sum hp hp1 S (fun c => A * r ^ c) hA).trans (le_of_eq ?_)
  have hcard : Sᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hS]
  have hterm : ∀ C ∈ Sᶜ.powerset,
      pr p (fun x => s055Ind S x ∧ s055cls x S = C) * (A * r ^ C.card) =
        (1 - p) ^ (k ^ 2) * A *
          (((1 - p) ^ k * r) ^ C.card * (1 - (1 - p) ^ k) ^ (Sᶜ.card - C.card)) := by
    intro C hC
    have hCS : Disjoint C S :=
      Finset.disjoint_left.2 fun u hu hS => mem_compl.1 (mem_powerset.1 hC hu) hS
    rw [s200_pr_one hS hCS, hcard, mul_pow]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_pow_mul_eq_add_pow, hcard]

/-- The term for the sets of size `k`: `C(n,k) q^{k²} A_k (q^k r_k + 1 - q^k)^{n-k}`. -/
noncomputable def s056T (p : ℝ) (n : ℕ) (A r : ℕ → ℝ) (k : ℕ) : ℝ :=
  (n.choose k : ℝ) * ((1 - p) ^ (k ^ 2) * A k *
    ((1 - p) ^ k * r k + (1 - (1 - p) ^ k)) ^ (n - k))

/-- **The first moment at one size** (Theorem 55(b), the sum): for any `A_k`, `r_k` with
`min(1, n q^c) ≤ A_k r_k^c` for all `c`,
`Pr(𝒢_n ↠ 221) ≤ ∑_{k=1}^{n} C(n,k) q^{k²} A_k (q^k r_k + 1 - q^k)^{n-k}`. -/
theorem s056_first_moment (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (A r : ℕ → ℝ)
    (hA : ∀ k c, min 1 ((n : ℝ) * (1 - p) ^ c) ≤ A k * r k ^ c) :
    pr p (fun x : Fin n × Fin n → Bool =>
        MapsOnto (fun u v : Fin n => x (u, v) = true) frame221) ≤
      ∑ k ∈ Ico 1 (n + 1), s056T p n A r k := by
  classical
  have h1 : pr p (fun x : Fin n × Fin n → Bool =>
      MapsOnto (fun u v : Fin n => x (u, v) = true) frame221) =
      pr p (fun x => ∃ S ∈ (univ : Finset (Fin n)).powerset, s055Good x S) :=
    pr_congr fun x => by
      rw [s055_lemma31]
      exact ⟨fun ⟨S, h⟩ => ⟨S, mem_powerset.2 (subset_univ _), h⟩, fun ⟨S, _, h⟩ => ⟨S, h⟩⟩
  rw [h1]
  refine (pr_exists_le hp hp1 _ _).trans ?_
  rw [Finset.sum_powerset, Finset.card_univ, Fintype.card_fin, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
  have h0 : ∑ S ∈ powersetCard 0 (univ : Finset (Fin n)), pr p (fun x => s055Good x S) = 0 := by
    rw [Finset.powersetCard_zero, Finset.sum_singleton]
    exact (pr_congr fun x => by simp [s055Good]).trans pr_false
  rw [h0, zero_add]
  refine Finset.sum_le_sum fun k _ => ?_
  have hterm : ∀ S ∈ powersetCard k (univ : Finset (Fin n)),
      pr p (fun x => s055Good x S) ≤ (1 - p) ^ (k ^ 2) * A k *
        ((1 - p) ^ k * r k + (1 - (1 - p) ^ k)) ^ (n - k) :=
    fun S hS => s056_pr_good_le hp hp1 (mem_powersetCard.1 hS).2 _ _ (hA k)
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

end Modal.Random
