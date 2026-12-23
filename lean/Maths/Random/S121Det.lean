import Maths.Random.S121Cost

/-!
# S121, part 5: determination and the close pairs of Theorem 121

For the forbidden pairs `s120P` (`Q → R`, `S → Q`, `R → S`, `T → S`), on `G_ω`:

* `s121_Z`: a point has no arrow into `S` iff it lies in `R ∪ T`; so `T = Z(S) \ R` is determined
  by the core `(R, Q, S)` (`s121_det`).
* `s121_close_k`: for the rotation `k`, the sum of `Pr(G_ω ∧ G_ω')` over the configurations `ω'`
  with `4|C_k ∩ R'| > 3M` is at most `Pr(G_ω) + 2^{-|A|} e₀^{n - t - (3r - 1)} · 24 M² (n β_a +
  u β_u)` with `β_a = 2^{-(2(r-1) - ¾M)}`, `β_u = 2^{-(r - 2 - ¾M)}`.
-/

namespace Modal.Random

open Finset

variable {n : ℕ} {ω : Fin 4 → Finset (Fin n)} {x : Fin n × Fin n → Bool}

/-- The sizes `(r, r, r - 1, t)`. -/
def s121s (r t : ℕ) : Fin 4 → ℕ := ![r, r, r - 1, t]

/-- A point has no arrow into `S` iff it lies in `R ∪ T`. -/
lemma s121_Z (hG : s121Good s120P ω x) (u : Fin n) :
    (∀ v ∈ ω 2, x (u, v) = false) ↔ u ∈ ω 0 ∨ u ∈ ω 3 := by
  constructor
  · intro h
    by_contra hu
    push Not at hu
    have hN : u ∉ s121N s120P ω (2 : Fin 3).castSucc := by
      rw [s121_mem_N]
      rintro ⟨e, he, hue⟩
      fin_cases e <;> simp_all [s120P]
    obtain ⟨v, hv, hx⟩ := s121_hit hG 2 hN
    rw [h v hv] at hx
    exact Bool.false_ne_true hx
  · rintro (h | h) v hv
    · exact s121_forb hG (s121_mem_forb.2 ⟨2, h, hv⟩)
    · exact s121_forb hG (s121_mem_forb.2 ⟨3, h, hv⟩)

lemma s121_Pc_P : ∀ e : Fin 3, ((s121Pc e).1.castSucc, (s121Pc e).2.castSucc) =
    s120P e.castSucc := by decide

/-- The forbidden core pairs of `ω'` are forbidden pairs of `ω'`. -/
lemma s121_K (hG : s121Good s120P ω x) : ∀ i ∈ s120Forb s121Pc (s121core ω), x i = false := by
  rintro ⟨u, v⟩ h
  simp only [s120Forb, mem_biUnion, mem_univ, true_and, mem_product] at h
  obtain ⟨e, h1, h2⟩ := h
  have he := s121_Pc_P e
  simp only [s121core] at h1 h2
  refine s121_forb hG (s121_mem_forb.2 ⟨e.castSucc, ?_, ?_⟩)
  · rw [← he]; exact h1
  · rw [← he]; exact h2

/-- **The core determines the configuration.** -/
theorem s121_det {s : Fin 4 → ℕ} {ω' ω'' : Fin 4 → Finset (Fin n)} (hω' : ω' ∈ s062Cfg n s)
    (hω'' : ω'' ∈ s062Cfg n s) (hG' : s121Good s120P ω' x) (hG'' : s121Good s120P ω'' x)
    (hc : s121core ω' = s121core ω'') : ω' = ω'' := by
  have e : ∀ i : Fin 3, ω' i.castSucc = ω'' i.castSucc := fun i => congrFun hc i
  have e0 : ω' 0 = ω'' 0 := e 0
  have e2 : ω' 2 = ω'' 2 := e 2
  have d' := (s062_mem_cfg.1 hω').2 0 3 (by decide)
  have d'' := (s062_mem_cfg.1 hω'').2 0 3 (by decide)
  have e3 : ω' 3 = ω'' 3 := by
    ext u
    constructor
    · intro hu
      have hZ := (s121_Z hG' u).2 (Or.inr hu)
      rw [e2] at hZ
      rcases (s121_Z hG'' u).1 hZ with h | h
      · rw [← e0] at h; exact absurd hu (Finset.disjoint_left.1 d' h)
      · exact h
    · intro hu
      have hZ := (s121_Z hG'' u).2 (Or.inr hu)
      rw [← e2] at hZ
      rcases (s121_Z hG' u).1 hZ with h | h
      · rw [e0] at h; exact absurd hu (Finset.disjoint_left.1 d'' h)
      · exact h
  funext i
  fin_cases i
  exacts [e 0, e 1, e 2, e3]

/-- The weights: the extra matched size `e = (0, 0, 1)`. -/
def s121e : Fin 3 → ℕ := ![0, 0, 1]

/-- **The close pairs of one rotation.** -/
theorem s121_close_k (k : Fin 3) {r t M : ℕ} (hω : ω ∈ s062Cfg n (s121s r t))
    (hr1 : 1 ≤ r) (hrM : r ≤ M) (hr : 3 * M ≤ 4 * r)
    (hMW : (M : ℝ) * (n * (1 / 2 : ℝ) ^ (2 * ((r : ℝ) - 1) - 3 / 4 * M) +
      (s062U ω).card * (1 / 2 : ℝ) ^ ((r : ℝ) - 2 - 3 / 4 * M)) ≤ 1 / 2) :
    ∑ ω' ∈ (s062Cfg n (s121s r t)).filter
        (fun ω' => 3 * M < 4 * (ω (s121σ k 0) ∩ ω' 0).card),
      pr (1 / 2) (fun x => s121Good s120P ω x ∧ s121Good s120P ω' x) ≤
      pr (1 / 2) (s121Good s120P ω) + (1 - 1 / 2 : ℝ) ^ (s120Forb s120P ω).card *
        s062e0 (1 - 1 / 2) (s121s r t) s121rq ^
          (n - (∑ a, s121s r t a + ∑ i : Fin 3, s121s r t i.castSucc)) *
        (24 * (M : ℝ) ^ (∑ i, s121e i) * ((M : ℝ) * (n * (1 / 2 : ℝ) ^ (2 * ((r : ℝ) - 1) -
          3 / 4 * M) + (s062U ω).card * (1 / 2 : ℝ) ^ ((r : ℝ) - 2 - 3 / 4 * M)))) := by
  have hc := (s062_mem_cfg.1 hω).1
  have hcs : ∀ a, (ω a).card = s121s r t a := hc
  have h0 : (ω 0).card = r := hcs 0
  have h1 : (ω 1).card = r := hcs 1
  have h2 : (ω 2).card = r - 1 := hcs 2
  refine s121_close_sum s120P s121Pc (s121s r t) (by norm_num) (by norm_num) hω (s121σ k) _
    (fun _ _ x hG => s121_K hG)
    (fun ω' hω' ω'' hω'' x hG' hG'' hc => s121_det hω' hω'' hG' hG'' hc) ?_
    (by positivity) (by positivity)
    (fun ω' hω' hcl _ => s121_cost k hω hω' hr1 hrM hr hcl.le) M (by omega) s121e ?_ ?_ hMW
  · -- no new point
    intro ω' hω' hcl hnew x hG hG'
    have hc' : ∀ a, (ω' a).card = s121s r t a := (s062_mem_cfg.1 hω').1
    have hsub : ∀ i : Fin 3, ω' i.castSucc ⊆ ω (s121σ k i) := fun i =>
      Finset.sdiff_eq_empty_iff_subset.1 (hnew i)
    have hle : ∀ i : Fin 3, (ω' i.castSucc).card ≤ (ω (s121σ k i)).card := fun i =>
      Finset.card_le_card (hsub i)
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · -- the identity: the core is that of `ω`
      have heq : ∀ i : Fin 3, ω' i.castSucc = ω i.castSucc := by
        intro i
        have e : s121σ 0 i = i.castSucc := by fin_cases i <;> rfl
        have hs := hsub i
        rw [e] at hs
        refine Finset.eq_of_subset_of_card_le hs ?_
        rw [hc' i.castSucc, hc i.castSucc]
      exact s121_det hω' hω hG' hG (funext heq)
    · have h' : (ω' (Fin.castSucc (1 : Fin 3))).card = r := hc' 1
      have := hle 1
      rw [h'] at this
      have e2 : s121σ 1 1 = 2 := rfl
      rw [e2, h2] at this
      omega
    · have h' : (ω' (Fin.castSucc (0 : Fin 3))).card = r := hc' 0
      have := hle 0
      rw [h'] at this
      have e2 : s121σ 2 0 = 2 := rfl
      rw [e2, h2] at this
      omega
  · intro i
    fin_cases k <;> fin_cases i <;>
      simp [s121σ, s121e, s121s, hcs] <;> omega
  · intro i
    fin_cases k <;> fin_cases i <;> simp [s121σ, s121s, hcs] <;> omega

end Modal.Random
