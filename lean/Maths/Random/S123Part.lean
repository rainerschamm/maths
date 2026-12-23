import Maths.Random.S123Cost
import Maths.Random.S123SM
import Maths.Random.S121Part

/-!
# S123, part 2: the partition, the far pairs and the close pairs (at one size)

Theorem 123 (book: appendix A1), at a fixed `n`, for the forbidden pairs `s123P j`:

* `s123_map`: the clusters `V, T, X, Y, W` (`s121X`: `V` the points outside the configuration
  without an arrow into `T`) and the rest form a partition onto a six-point frame whose absent
  arrows are `y₁ → y₂` and the images of the forbidden pairs under `X, Y, W, T ↦ y₃, y₄, y₅, y₂`
  (`s123f`), on `G_ω` and the event `s121Ev` (Lemma 38, as in `s121_map`).
* `s123_Lam`: far pairs (some `|C_i ∩ C'_i| ≤ ⅞M`): by Lemma 122 (`s122_lemma122`) and
  `|U ∩ U'| ≤ 4M`, `|A ∩ A'| ≤ (63/64) M |U ∩ U'|`, so `2^{|A ∩ A'|} ≤ θ^{|U ∩ U'|}` with
  `θ = 2^{(63/64)(L+1)}` when `M ≤ L + 1`.
* `s123_close`: the close pairs of one configuration contribute at most `2 Pr(G_ω)`.
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-! ## The partition -/

/-- The frame point of each set: `X, Y, W, T ↦ y₃, y₄, y₅, y₂`. -/
def s123f : Fin 4 → Fin 5 := ![2, 3, 4, 1]

lemma s123_Xf (ω : Fin 4 → Finset (Fin n)) (x : Fin n × Fin n → Bool) (k : Fin 4) :
    s121X ω x (s123f k) = ω k := by
  fin_cases k <;> rfl

/-- **A good configuration and `Ev` give a partition.** -/
theorem s123_map (j : Fin 3) {c : ℕ}
    (hF : ∀ a b, ¬ s017codeFrame 5 c a b ↔ (a = some 0 ∧ b = some 1) ∨
      ∃ e, a = some (s123f (s123P j e).1) ∧ b = some (s123f (s123P j e).2))
    {s : Fin 4 → ℕ} {b : ℕ} {ω : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n s)
    (hs : ∀ i, 1 ≤ s i) (hb : (s062U ω).card ≤ b) (hbn : b ≤ n)
    {x : Fin n × Fin n → Bool} (hG : s121Good (s123P j) ω x) (hE : s121Ev (s 3) b x) :
    Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) (s017codeFrame 5 c) := by
  classical
  obtain ⟨c0, c1, c2, c3, -⟩ := s062_cfg4 hω
  set X := s121X ω x with hXdef
  have mX0 : ∀ u, u ∈ X 0 ↔ u ∉ s062U ω ∧ ∀ w ∈ ω 3, x (u, w) = false := fun u => by
    simp [X, s121X]
  have hXf : ∀ k, X (s123f k) = ω k := s123_Xf ω x
  have hX : ∀ i j, i ≠ j → Disjoint (X i) (X j) := by
    have hV : ∀ k : Fin 4, Disjoint (X 0) (ω k) := fun k => Finset.disjoint_left.2
      fun u hu hk => ((mX0 u).1 hu).1 (s062_mem_U.2 ⟨k, hk⟩)
    have hd := (s062_mem_cfg.1 hω).2
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      first
        | exact hV _ | exact (hV _).symm | exact hd _ _ (by decide)
  obtain ⟨B, hUB, hB⟩ := Finset.exists_superset_card_eq hb (by simpa using hbn)
  have hT : ω 3 ∈ powersetCard (s 3) (univ : Finset (Fin n)) :=
    mem_powersetCard.2 ⟨subset_univ _, c3⟩
  have hBm : B ∈ powersetCard b (univ : Finset (Fin n)) := mem_powersetCard.2 ⟨subset_univ _, hB⟩
  have hne3 : ∀ k : Fin 4, (ω k).Nonempty := fun k =>
    Finset.card_pos.1 (by rw [(s062_mem_cfg.1 hω).1 k]; exact hs k)
  have hR : (ω 0).Nonempty := hne3 0
  have hne : ∀ i, (X i).Nonempty := by
    intro i
    fin_cases i
    · obtain ⟨⟨v, hvB, -, hv⟩, -⟩ := hE _ hT _ hBm hR.choose
      exact ⟨v, (mX0 v).2 ⟨fun h => hvB (hUB h), hv⟩⟩
    · exact hne3 3
    · exact hne3 0
    · exact hne3 1
    · exact hne3 2
  have hout : ∀ v, v ∉ s062U ω → (∃ w ∈ ω 3, x (v, w) = true) → ∀ i, v ∉ X i := by
    intro v hvU ⟨w, hw, hx⟩ i hi
    fin_cases i
    · rw [((mX0 v).1 hi).2 w hw] at hx; exact Bool.false_ne_true hx
    · exact hvU (s062_mem_U.2 ⟨3, hi⟩)
    · exact hvU (s062_mem_U.2 ⟨0, hi⟩)
    · exact hvU (s062_mem_U.2 ⟨1, hi⟩)
    · exact hvU (s062_mem_U.2 ⟨2, hi⟩)
  have hA : ∃ v, ∀ i, v ∉ X i := by
    obtain ⟨-, ⟨v, hvB, -, w, hw, hx⟩⟩ := hE _ hT _ hBm hR.choose
    exact ⟨v, hout v (fun h => hvB (hUB h)) ⟨w, hw, hx⟩⟩
  have e : ∀ v i, s059toF X v = some i ↔ v ∈ X i := s059toF_eq_some hX
  have en : ∀ v, s059toF X v = none ↔ ∀ i, v ∉ X i := s059toF_eq_none hX
  refine s059_mapsOnto_toF _ x X hX hne hA ?_ ?_
  · intro u v h
    rcases (hF _ _).1 h with ⟨h1, h2⟩ | ⟨e', h1, h2⟩
    · rw [e] at h1 h2
      exact ((mX0 u).1 h1).2 v h2
    · rw [e, hXf] at h1 h2
      exact s121_forb hG (s121_mem_forb.2 ⟨e', h1, h2⟩)
  · intro u z hz
    -- the core sets
    have hcore : ∀ k : Fin 3, s017codeFrame 5 c (s059toF X u) (some (s123f k.castSucc)) →
        ∃ v ∈ ω k.castSucc, x (u, v) = true := by
      intro k hk
      refine s121_hit hG k fun hN => ?_
      obtain ⟨e', he, hue⟩ := s121_mem_N.1 hN
      have hu : s059toF X u = some (s123f (s123P j e').1) := (e u _).2 (by rw [hXf]; exact hue)
      rw [hu] at hk
      exact (hF _ _).2 (Or.inr ⟨e', rfl, by rw [he]⟩) hk
    rcases z with _ | i
    · obtain ⟨-, ⟨v, hvB, hxuv, w, hw, hvw⟩⟩ := hE _ hT _ hBm u
      exact ⟨v, (en v).2 (hout v (fun h => hvB (hUB h)) ⟨w, hw, hvw⟩), hxuv⟩
    fin_cases i
    · obtain ⟨⟨v, hvB, hxuv, hv⟩, -⟩ := hE _ hT _ hBm u
      exact ⟨v, (e v 0).2 ((mX0 v).2 ⟨fun h => hvB (hUB h), hv⟩), hxuv⟩
    · have hu0 : u ∉ X 0 := fun hu => by
        rw [(e u 0).2 hu] at hz
        exact (hF _ _).2 (Or.inl ⟨rfl, rfl⟩) hz
      by_cases hU' : u ∈ s062U ω
      · obtain ⟨v, hv, hx⟩ := hG.2 u hU'
        exact ⟨v, (e v 1).2 hv, hx⟩
      · have : ¬ ∀ w ∈ ω 3, x (u, w) = false := fun h => hu0 ((mX0 u).2 ⟨hU', h⟩)
        push Not at this
        obtain ⟨v, hv, hx⟩ := this
        exact ⟨v, (e v 1).2 hv, by simpa using hx⟩
    · obtain ⟨v, hv, hx⟩ := hcore 0 hz
      exact ⟨v, (e v 2).2 hv, hx⟩
    · obtain ⟨v, hv, hx⟩ := hcore 1 hz
      exact ⟨v, (e v 3).2 hv, hx⟩
    · obtain ⟨v, hv, hx⟩ := hcore 2 hz
      exact ⟨v, (e v 4).2 hv, hx⟩

/-! ## The far pairs -/

/-- **The far pairs**: `2^{|A ∩ A'|} ≤ θ^{|U ∩ U'|}` with `θ = 2^{(63/64)(L+1)}`. -/
theorem s123_Lam (j : Fin 3) {s : Fin 4 → ℕ} {M : ℕ} (hsM : ∀ i, s i ≤ M)
    (hsum : ∑ a, s a ≤ 4 * M) (hML : (M : ℝ) ≤ s059L n + 1)
    {ω ω' : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n s) (hω' : ω' ∈ s062Cfg n s)
    (hfar : s123far M ω ω') :
    (2 : ℝ) ^ (s120Forb (s123P j) ω ∩ s120Forb (s123P j) ω').card ≤
      s123θ (63 / 64) n ^ (s062U ω ∩ s062U ω').card := by
  have hc := (s062_mem_cfg.1 hω).1
  have hc' := (s062_mem_cfg.1 hω').1
  have hd := (s062_mem_cfg.1 hω).2
  have hd' := (s062_mem_cfg.1 hω').2
  have hM : ∀ i, (ω i).card ≤ M := fun i => by rw [hc i]; exact hsM i
  have hM' : ∀ i, (ω' i).card ≤ M := fun i => by rw [hc' i]; exact hsM i
  have hj : j.castSucc = (0 : Fin 4) ∨ j.castSucc = 1 ∨ j.castSucc = 2 := by
    fin_cases j <;> simp
  have h := s122_lemma122 hd hd' hj hM hM' hfar
  rw [s120_tot_eq hd hd'] at h
  set Λ := (s120Forb (s122P j.castSucc) ω ∩ s120Forb (s122P j.castSucc) ω').card
  set σ := (s062U ω ∩ s062U ω').card
  change 4 * Λ ≤ 3 * M * σ ∨ 16 * Λ + M ^ 2 ≤ 16 * M * σ at h
  have hσ : σ ≤ 4 * M := by
    refine (card_le_card inter_subset_left).trans ?_
    rw [s062_card_U hω]; exact hsum
  have hσR : (σ : ℝ) ≤ 4 * M := by exact_mod_cast hσ
  have hσ0 : (0 : ℝ) ≤ σ := by positivity
  have hM0 : (0 : ℝ) ≤ M := by positivity
  have h63 : (Λ : ℝ) ≤ 63 / 64 * M * σ := by
    rcases h with h | h
    · have : (4 * Λ : ℝ) ≤ 3 * M * σ := by exact_mod_cast h
      nlinarith
    · have : (16 * Λ + M ^ 2 : ℝ) ≤ 16 * M * σ := by exact_mod_cast h
      nlinarith
  have hΛ : (Λ : ℝ) ≤ 63 / 64 * (s059L n + 1) * σ := by nlinarith
  unfold s123θ
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hΛ

/-! ## The close pairs -/

/-- **The close pairs** of one configuration: at most `2 Pr(G_ω)`, given
`Pr(G_ω) ≥ 2^{-α} ι e₀^{n-u}`, `ι e₀^c ≥ 1/4` (`c` the size of the core) and
`24 M (n β_a + |U| β_u) ≤ 1/4`. -/
theorem s123_close (j : Fin 3) {s : Fin 4 → ℕ} {M : ℕ} (hM : 1 ≤ M)
    (hsM : ∀ i : Fin 3, s i.castSucc ≤ M) {ω : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n s)
    {α : ℕ} (hα : (s120Forb (s123P j) ω).card = α) {ι : ℝ}
    (hπ : (1 - 1 / 2 : ℝ) ^ α * ι * s062e0 (1 - 1 / 2) s s121rq ^ (n - ∑ a, s a) ≤
      pr (1 / 2) (s121Good (s123P j) ω))
    (hnu : ∑ a, s a + ∑ i : Fin 3, s i.castSucc ≤ n)
    (hιe : 1 / 4 ≤ ι * s062e0 (1 - 1 / 2) s s121rq ^ (∑ i : Fin 3, s i.castSucc))
    (hW : 24 * ((M : ℝ) * (n * (1 / 2 : ℝ) ^ (7 / 4 * (M : ℝ)) +
      (s062U ω).card * (1 / 2 : ℝ) ^ (7 / 8 * (M : ℝ)))) ≤ 1 / 4) :
    ∑ ω' ∈ (s062Cfg n s).filter (fun ω' => ¬ s123far M ω ω'),
      pr (1 / 2) (fun x => s121Good (s123P j) ω x ∧ s121Good (s123P j) ω' x) ≤
        2 * pr (1 / 2) (s121Good (s123P j) ω) := by
  have hc := (s062_mem_cfg.1 hω).1
  set βa : ℝ := (1 / 2 : ℝ) ^ (7 / 4 * (M : ℝ))
  set βu : ℝ := (1 / 2 : ℝ) ^ (7 / 8 * (M : ℝ))
  have hβa : 0 ≤ βa := by positivity
  have hβu : 0 ≤ βu := by positivity
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hW0 : 0 ≤ (M : ℝ) * (n * βa + (s062U ω).card * βu) := by positivity
  have hMW : (M : ℝ) * (n * βa + (s062U ω).card * βu) ≤ 1 / 2 := by nlinarith
  have h := s121_close_sum (s123P j) s123Pc s (by norm_num) (by norm_num) hω s123σ
    (fun ω' => ¬ s123far M ω ω')
    (fun _ _ x hG => s123_K hG)
    (fun ω' hω' ω'' hω'' x hG' hG'' hc => s123_det hω' hω'' hG' hG'' hc) ?_ hβa hβu
    (fun ω' hω' hcl _ => s123_cost j hω hω' hcl) M hM (fun _ => 0)
    (fun i => by simp [s123σ, hc]) (fun i => by simp only [s123σ, hc]; exact hsM i) hMW
  rotate_left
  · -- no new point: the core is that of `ω`
    intro ω' hω' _ hnew x hG hG'
    have hc' := (s062_mem_cfg.1 hω').1
    have heq : ∀ i : Fin 3, ω' i.castSucc = ω i.castSucc := by
      intro i
      have hs := Finset.sdiff_eq_empty_iff_subset.1 (hnew i)
      refine Finset.eq_of_subset_of_card_le hs ?_
      simp only [hc', hc]
      exact le_rfl
    exact s123_det hω' hω hG' hG (funext heq)
  rw [hα] at h
  have hse : (M : ℝ) ^ (∑ _i : Fin 3, 0) = 1 := by simp
  rw [hse, mul_one] at h
  refine h.trans ?_
  set e0 := s062e0 (1 - 1 / 2) s s121rq
  set c := ∑ i : Fin 3, s i.castSucc
  have he00 : 0 ≤ e0 := s062e0_nonneg (by norm_num) (by norm_num) _ _
  have hsplit : e0 ^ (n - ∑ a, s a) = e0 ^ (n - (∑ a, s a + c)) * e0 ^ c := by
    rw [← pow_add]; congr 1; omega
  rw [hsplit] at hπ
  set W := 24 * ((M : ℝ) * (n * βa + (s062U ω).card * βu))
  have hP0 : 0 ≤ (1 - 1 / 2 : ℝ) ^ α * e0 ^ (n - (∑ a, s a + c)) := by positivity
  have : (1 - 1 / 2 : ℝ) ^ α * e0 ^ (n - (∑ a, s a + c)) * W ≤
      (1 - 1 / 2 : ℝ) ^ α * ι * (e0 ^ (n - (∑ a, s a + c)) * e0 ^ c) := by
    have h1 : (1 - 1 / 2 : ℝ) ^ α * e0 ^ (n - (∑ a, s a + c)) * W ≤
        (1 - 1 / 2 : ℝ) ^ α * e0 ^ (n - (∑ a, s a + c)) * (ι * e0 ^ c) :=
      mul_le_mul_of_nonneg_left (by linarith) hP0
    linarith
  change pr (1 / 2) (s121Good (s123P j) ω) + (1 - 1 / 2 : ℝ) ^ α *
    e0 ^ (n - (∑ a, s a + c)) * W ≤ 2 * pr (1 / 2) (s121Good (s123P j) ω)
  linarith

end Modal.Random
