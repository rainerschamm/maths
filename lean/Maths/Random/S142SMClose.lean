import Maths.Random.S142SMUniq

/-!
# S142 with the pattern engine, part 4: the close pairs

Theorem 142 (monograph Theorem A.46), at `p = 1/2`. The close pairs are those with
`|S ∩ S'| ≥ i₀`. A good second configuration `ω'` is determined, up to the multiplicity
`M = s142M P c` (`1` in case (D), `C(2c, c)` in the twin case), by its seed `S'` and its anchor
`v'`, and it implies the event `Dom(S', v')`: `S'` is independent and, if `v' ∉ U ∪ S'`, the `k`
arrows `S' → v'` have the value `[s → y]`. So

  `∑_{ω' close} Pr(H_ω ∧ H_ω') ≤ M ∑_{S'} ∑_{v'} Pr(H_ω ∧ Dom(S', v'))`
  `≤ M Pr(H_ω) (t + k + n 2^{-k}) (1 + (1/ι) ∑_{1 ≤ m ≤ k, k - m ≥ i₀} (ρ_m^m + k ρ_m^{m-1}))`

(`s142sm_close`), with `ρ_m = k (t 2^{-(k-m)} + n 2^{-(2(k-m)+m)}/e₀)` (`s142ρ`). The factor
`t + k + n 2^{-k}` counts the anchors: those in `U ∪ S'` for free, the others at the price
`2^{-k}` of their arrows from `S'` (`s142sm_pr_anchor`); the seeds `S' ≠ S` are charged by
`s142sm_pr_ind`, and the anchor `v` of `ω`, which may lie in `S'`, has weight `1` there, which
gives the terms `k ρ_m^{m-1}` (`s142_esymm`).

The book (Theorem A.46, with the ranges of Theorem A.37) has three ranges of `|S ∩ S'|` and
counts the anchors in each; here there are two (the far pairs are in `S142SMLam`), and the
anchors are paid uniformly as above.

Not reviewed by a person.
-/

namespace Modal.Random

open Finset Modal.S045 Modal.PatSM

variable {n : ℕ} {P : S142Par} {k c : ℕ}

/-! ## Elementary symmetric sums with one point of weight one -/

/-- `e_m(ψ) ≤ X^m + X^{m-1}` with `X = ∑_{T \ {v}} ψ`, when `ψ v = 1`. -/
lemma s142_esymm (ψ : Fin n → ℝ) (hψ0 : ∀ u, 0 ≤ ψ u) (T : Finset (Fin n)) (v : Fin n)
    (hv : ψ v = 1) {m : ℕ} (hm : 1 ≤ m) :
    ∑ B ∈ T.powersetCard m, ∏ u ∈ B, ψ u ≤
      (∑ u ∈ T.erase v, ψ u) ^ m + (∑ u ∈ T.erase v, ψ u) ^ (m - 1) := by
  classical
  have hE : ∀ (T' : Finset (Fin n)) (j : ℕ),
      ∑ B ∈ T'.powersetCard j, ∏ u ∈ B, ψ u ≤ (∑ u ∈ T', ψ u) ^ j := by
    intro T' j
    refine (esymm_le ψ hψ0 T' j).trans ?_
    have h1 : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
    exact div_le_self (pow_nonneg (Finset.sum_nonneg fun u _ => hψ0 u) j) h1
  have hX0 : 0 ≤ ∑ u ∈ T.erase v, ψ u := Finset.sum_nonneg fun u _ => hψ0 u
  by_cases hvT : v ∈ T
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    set T' := T.erase v with hT'
    have hv' : v ∉ T' := notMem_erase v T
    have hT : T = insert v T' := (insert_erase hvT).symm
    rw [hT, powersetCard_succ_insert hv']
    set A := T'.powersetCard (j + 1)
    set B := (T'.powersetCard j).image (insert v)
    have hu := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun B => ∏ u ∈ B, ψ u)
    have hi : 0 ≤ ∑ x ∈ A ∩ B, ∏ u ∈ x, ψ u :=
      Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun u _ => hψ0 u
    have hinj : Set.InjOn (insert v) (↑(T'.powersetCard j) : Set (Finset (Fin n))) := by
      intro a ha b hb hab
      have ha' : v ∉ a := fun h => hv' ((mem_powersetCard.1 ha).1 h)
      have hb' : v ∉ b := fun h => hv' ((mem_powersetCard.1 hb).1 h)
      rw [← erase_insert ha', ← erase_insert hb']
      exact congrArg (fun s => Finset.erase s v) hab
    have hB : ∑ x ∈ B, ∏ u ∈ x, ψ u = ∑ x ∈ T'.powersetCard j, ∏ u ∈ x, ψ u := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' : v ∉ a := fun h => hv' ((mem_powersetCard.1 ha).1 h)
      rw [Finset.prod_insert ha', hv, one_mul]
    have h1 := hE T' (j + 1)
    have h2 := hE T' j
    simp only [Nat.add_sub_cancel]
    linarith
  · rw [erase_eq_of_notMem hvT]
    have h1 := hE T m
    have : 0 ≤ (∑ u ∈ T, ψ u) ^ (m - 1) :=
      pow_nonneg (Finset.sum_nonneg fun u _ => hψ0 u) _
    linarith

/-! ## Summing over the seeds -/

/-- `ρ_m = k (t 2^{-(k-m)} + n 2^{-(2(k-m)+m)}/e₀)`. -/
noncomputable def s142ρ (n k c m : ℕ) : ℝ :=
  k * (((k + 2 * c + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k - m) +
    n * (1 / 2 : ℝ) ^ (2 * (k - m) + m) / s142smE0 k c)

/-- **The seeds with a large overlap**: `∑_{S' ≠ S, |S ∩ S'| ≥ i₀} ∏_{u ∈ S' \ S} ψ(u) ≤
∑_{1 ≤ m ≤ k, k - m ≥ i₀} (ρ_m^m + k ρ_m^{m-1})`. -/
theorem s142sm_sum_cost {S U : Finset (Fin n)} (v : Fin n) (hS : S.card = k)
    (hU : U.card = k + 2 * c + 1) (i₀ : ℕ) (he0 : 0 < s142smE0 k c) :
    ∑ S' ∈ ((univ : Finset (Fin n)).powersetCard k).filter
        (fun S' => S' ≠ S ∧ i₀ ≤ (S ∩ S').card),
        ∏ u ∈ S' \ S, s142ψ v U (S ∩ S').card (S' \ S).card (s142smE0 k c) u ≤
      ∑ m ∈ (Icc 1 k).filter (fun m => i₀ ≤ k - m),
        (s142ρ n k c m ^ m + k * s142ρ n k c m ^ (m - 1)) := by
  classical
  set F := ((univ : Finset (Fin n)).powersetCard k).filter
    (fun S' => S' ≠ S ∧ i₀ ≤ (S ∩ S').card) with hF
  set e0 := s142smE0 k c with he0d
  have hsize : ∀ S' ∈ F, 1 ≤ (S' \ S).card ∧ (S' \ S).card ≤ k ∧
      (S ∩ S').card = k - (S' \ S).card ∧ i₀ ≤ k - (S' \ S).card := by
    intro S' hS'
    obtain ⟨hS'1, hne, hi⟩ := by simpa [hF, mem_filter, mem_powersetCard] using hS'
    have e := card_sdiff_add_card_inter S' S
    rw [inter_comm] at e
    have hpos : 1 ≤ (S' \ S).card := by
      by_contra h0
      have h0' : S' \ S = ∅ := card_eq_zero.1 (by omega)
      have hsub : S' ⊆ S := sdiff_eq_empty_iff_subset.1 h0'
      exact hne (eq_of_subset_of_card_le hsub (by rw [hS, hS'1]))
    refine ⟨hpos, by omega, by omega, by omega⟩
  have hmaps : ∀ S' ∈ F, (S' \ S).card ∈ (Icc 1 k).filter (fun m => i₀ ≤ k - m) := by
    intro S' hS'
    obtain ⟨h1, h2, -, h4⟩ := hsize S' hS'
    exact mem_filter.2 ⟨mem_Icc.2 ⟨h1, h2⟩, h4⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun m hm => ?_
  obtain ⟨hm', -⟩ := mem_filter.1 hm
  obtain ⟨hm1, hmk⟩ := mem_Icc.1 hm'
  set i := k - m with hidef
  set ψ : Fin n → ℝ := fun u => if u ∈ S then 1 else s142ψ v U i m e0 u with hψ
  have hψ0 : ∀ u, 0 ≤ ψ u := fun u => by
    simp only [hψ, s142ψ]; split_ifs <;> positivity
  have hψv : ψ v = 1 := by simp only [hψ, s142ψ]; split_ifs <;> rfl
  have hterm : ∀ S' ∈ F.filter (fun S' => (S' \ S).card = m),
      ∏ u ∈ S' \ S, s142ψ v U (S ∩ S').card (S' \ S).card e0 u = ∏ u ∈ S', ψ u := by
    intro S' hS'
    obtain ⟨hS'F, hm'⟩ := mem_filter.1 hS'
    have hint : (S ∩ S').card = i := by rw [(hsize S' hS'F).2.2.1, hm']
    rw [hint, hm']
    rw [← Finset.prod_subset (sdiff_subset (s := S') (t := S)) (fun u hu hu' => by
      have : u ∈ S := by by_contra h; exact hu' (mem_sdiff.2 ⟨hu, h⟩)
      simp only [hψ, this, ↓reduceIte])]
    refine Finset.prod_congr rfl fun u hu => ?_
    have huS : u ∉ S := (mem_sdiff.1 hu).2
    simp only [hψ, huS, ↓reduceIte]
  rw [Finset.sum_congr rfl hterm]
  set X : ℝ := ((k + 2 * c + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ i + n * (1 / 2 : ℝ) ^ (2 * i + m) / e0
  have hX0 : 0 ≤ X := by positivity
  have hsum : ∑ u ∈ Sᶜ.erase v, ψ u ≤ X := by
    calc ∑ u ∈ Sᶜ.erase v, ψ u ≤ ∑ u : Fin n, ((if u ∈ U then (1 / 2 : ℝ) ^ i else 0) +
          (1 / 2 : ℝ) ^ (2 * i + m) / e0) := by
          refine (Finset.sum_le_sum fun u hu => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ => by
              have : 0 ≤ (1 / 2 : ℝ) ^ (2 * i + m) / e0 := by positivity
              split_ifs <;> positivity)
          obtain ⟨huv, huS⟩ := mem_erase.1 hu
          have huS' : u ∉ S := mem_compl.1 huS
          have h0 : 0 ≤ (1 / 2 : ℝ) ^ (2 * i + m) / e0 := by positivity
          simp only [hψ, huS', ↓reduceIte, s142ψ, huv]
          split_ifs <;> linarith
      _ = U.card * (1 / 2 : ℝ) ^ i + n * ((1 / 2 : ℝ) ^ (2 * i + m) / e0) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_mem, univ_inter, Finset.sum_const,
            Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
      _ = X := by rw [hU]; ring
  calc ∑ S' ∈ F.filter (fun S' => (S' \ S).card = m), ∏ u ∈ S', ψ u
      ≤ ∑ S' ∈ ((univ : Finset (Fin n)).powersetCard k).filter
          (fun S' => (S' \ S).card = m), ∏ u ∈ S', ψ u := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun S' _ _ =>
          Finset.prod_nonneg fun u _ => hψ0 u
        intro S' hS'
        obtain ⟨hS'F, hm'⟩ := mem_filter.1 hS'
        exact mem_filter.2 ⟨(mem_filter.1 hS'F).1, hm'⟩
    _ ≤ (∑ A ∈ S.powersetCard (k - m), ∏ u ∈ A, ψ u) *
          ∑ B ∈ Sᶜ.powersetCard m, ∏ u ∈ B, ψ u := s073_split S k m ψ hψ0
    _ ≤ (k : ℝ) ^ m * (X ^ m + X ^ (m - 1)) := by
        have h1 : ∑ A ∈ S.powersetCard (k - m), ∏ u ∈ A, ψ u ≤ (k : ℝ) ^ m := by
          rw [Finset.sum_congr rfl fun A hA => Finset.prod_eq_one fun u hu => by
            simp only [hψ, (mem_powersetCard.1 hA).1 hu, ↓reduceIte], Finset.sum_const,
            card_powersetCard, hS, nsmul_eq_mul, mul_one, Nat.choose_symm hmk]
          exact_mod_cast Nat.choose_le_pow k m
        have h2 : ∑ B ∈ Sᶜ.powersetCard m, ∏ u ∈ B, ψ u ≤ X ^ m + X ^ (m - 1) := by
          refine (s142_esymm ψ hψ0 Sᶜ v hψv hm1).trans ?_
          have hs0 : 0 ≤ ∑ u ∈ Sᶜ.erase v, ψ u := Finset.sum_nonneg fun u _ => hψ0 u
          gcongr
        have h0 : 0 ≤ ∑ B ∈ Sᶜ.powersetCard m, ∏ u ∈ B, ψ u :=
          Finset.sum_nonneg fun B _ => Finset.prod_nonneg fun u _ => hψ0 u
        calc _ ≤ (k : ℝ) ^ m * ∑ B ∈ Sᶜ.powersetCard m, ∏ u ∈ B, ψ u :=
              mul_le_mul_of_nonneg_right h1 h0
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = s142ρ n k c m ^ m + k * s142ρ n k c m ^ (m - 1) := by
        have hρ : s142ρ n k c m = k * X := rfl
        obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
        rw [hρ, mul_pow, mul_pow, Nat.add_sub_cancel, pow_succ]
        ring

/-! ## The close pairs -/

/-- `Cl = M (t + k + n 2^{-k}) (1 + (1/ι) ∑_{1 ≤ m ≤ k, k - m ≥ i₀} (ρ_m^m + k ρ_m^{m-1}))`. -/
noncomputable def s142Cl (P : S142Par) (n k c i₀ : ℕ) : ℝ :=
  (s142M P c : ℝ) * (((k + 2 * c + 1 + k : ℕ) : ℝ) + n * (1 / 2 : ℝ) ^ k) *
    (1 + 1 / s142smι k c * ∑ m ∈ (Icc 1 k).filter (fun m => i₀ ≤ k - m),
      (s142ρ n k c m ^ m + k * s142ρ n k c m ^ (m - 1)))

/-- The event implied by a good second configuration with seed `S'` and anchor set `V'`. -/
def s142smDom (P : S142Par) (ω : Fin 4 → Finset (Fin n)) (S' V' : Finset (Fin n))
    (x : Fin n × Fin n → Bool) : Prop :=
  Ind S' x ∧ ∀ v' ∈ V', v' ∉ s062U ω ∪ S' → ∀ s ∈ S', x (s, v') = P.sy

/-- **The close pairs**: `∑_{ω', |S ∩ S'| ≥ i₀} Pr(H_ω ∧ H_ω') ≤ Pr(H_ω) Cl`. -/
theorem s142sm_close {ω : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s142smS k c))
    (hι : 0 < s142smι k c) (hk : 1 ≤ k) (hc : 1 ≤ c) (i₀ : ℕ) :
    ∑ ω' ∈ (s062Cfg n (s142smS k c)).filter (fun ω' => ¬ (ω 0 ∩ ω' 0).card < i₀),
        pr (1 / 2 : ℝ) (fun x => s142smGood P ω x ∧ s142smGood P ω' x) ≤
      pr (1 / 2 : ℝ) (s142smGood P ω) * s142Cl P n k c i₀ := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  obtain ⟨h0, -, -, ⟨v, hv⟩, -⟩ := s142sm_cfg hω
  set C := s062Cfg n (s142smS k c) with hC
  set G := s142smGood P (n := n) with hG
  set T := C.filter (fun ω' => ¬ (ω 0 ∩ ω' 0).card < i₀) with hT
  set tS := ((univ : Finset (Fin n)).powersetCard k).filter (fun S' => i₀ ≤ (ω 0 ∩ S').card)
    with htS
  set tV := (univ : Finset (Fin n)).powersetCard 1 with htV
  set π := pr (1 / 2 : ℝ) (G ω) with hπ
  set U := s062U ω with hUdef
  set e0 := s142smE0 k c with he0d
  set ι := s142smι k c with hιd
  set Mc : ℝ := (s142M P c : ℝ) with hMc
  have he0 : 0 < e0 := s142sm_E0_pos hk hc
  have hπ0 : 0 ≤ π := pr_nonneg hp hp1 _
  have hMc0 : 0 ≤ Mc := Nat.cast_nonneg _
  set key : (Fin 4 → Finset (Fin n)) → Finset (Fin n) × Finset (Fin n) :=
    fun ω' => (ω' 0, ω' 3) with hkey
  -- the multiplicity
  have hgsm := Modal.GenSM.gsm_close_le hp hp1 C (fun _ => (1 : ℝ)) G key (tS ×ˢ tV)
    (fun _ => Mc) (fun κ => s142smDom P ω κ.1 κ.2) (G ω) T (filter_subset _ _)
    (fun ω' hω' => by
      obtain ⟨hω'c, hi⟩ := mem_filter.1 hω'
      obtain ⟨h0', -, -, ⟨v', hv'⟩, -⟩ := s142sm_cfg hω'c
      simp only [key, tS, tV, mem_product, mem_filter, mem_powersetCard, subset_univ, true_and]
      exact ⟨⟨h0', by omega⟩, by rw [hv']; simp⟩)
    (fun _ _ => zero_le_one)
    (fun κ _ x => Modal.GenSM.gsm_mult_of_card C G key κ (s142smDom P ω κ.1 κ.2) (s142M P c)
      (fun ω' hω' x hk' hG' => by
        rw [← hk']
        refine ⟨s142sm_ind hω' hG', fun v' hv' _ s hs => ?_⟩
        obtain ⟨-, -, g3, -⟩ := hG' v' hv'
        exact g3 s hs)
      (fun x _ T' hT' hT'k => s142sm_mult T' hT' fun ω' hω' =>
        ⟨(hT'k ω' hω').1.trans Prod.mk.eta.symm, (hT'k ω' hω').2⟩) x)
  simp only [one_mul] at hgsm
  refine hgsm.trans ?_
  -- the weights
  set wS : Finset (Fin n) → ℝ := fun S' => if S' = ω 0 then 1 else
    (∏ u ∈ S' \ ω 0, s142ψ v U (ω 0 ∩ S').card (S' \ ω 0).card e0 u) / ι with hwS
  set cV : Finset (Fin n) → Finset (Fin n) → ℝ := fun S' V' =>
    if V' ⊆ U ∪ S' then 1 else (1 / 2 : ℝ) ^ k with hcV
  have hwS0 : ∀ S', 0 ≤ wS S' := fun S' => by
    simp only [hwS]
    split_ifs
    · exact zero_le_one
    · refine div_nonneg (Finset.prod_nonneg fun u _ => ?_) hι.le
      unfold s142ψ; split_ifs <;> positivity
  have hcV0 : ∀ S' V', 0 ≤ cV S' V' := fun S' V' => by
    simp only [hcV]; split_ifs <;> positivity
  have hκ : ∀ S' ∈ tS, ∀ V' ∈ tV,
      pr (1 / 2 : ℝ) (fun x => G ω x ∧ s142smDom P ω S' V' x) ≤ π * wS S' * cV S' V' := by
    intro S' hS' V' hV'
    have hS'k : S'.card = k := (mem_powersetCard.1 (mem_filter.1 hS').1).2
    have hind : pr (1 / 2 : ℝ) (fun x => G ω x ∧ Ind S' x) ≤ π * wS S' := by
      simp only [hwS]
      split_ifs with hSS
      · rw [mul_one]
        exact pr_mono hp hp1 fun x h => h.1
      · exact s142sm_pr_ind (P := P) hω hv hι hk hc S'
    obtain ⟨v', rfl⟩ := card_eq_one.1 (mem_powersetCard.1 hV').2
    simp only [hcV]
    split_ifs with hsub
    · rw [mul_one]
      exact (pr_mono hp hp1 fun x h => ⟨h.1, h.2.1⟩).trans hind
    · have hv'U : v' ∉ U ∪ S' := fun h => hsub (singleton_subset_iff.2 h)
      have e : pr (1 / 2 : ℝ) (fun x => G ω x ∧ s142smDom P ω S' {v'} x) =
          pr (1 / 2 : ℝ) (fun x => (G ω x ∧ Ind S' x) ∧ ∀ i ∈ S' ×ˢ {v'}, x i = P.sy) := by
        refine pr_congr fun x => ?_
        simp only [s142smDom, mem_singleton, forall_eq, mem_product, Prod.forall]
        constructor
        · rintro ⟨hG', hI, hA⟩
          exact ⟨⟨hG', hI⟩, fun a b ⟨ha, hb⟩ => hb ▸ hA hv'U a ha⟩
        · rintro ⟨⟨hG', hI⟩, hA⟩
          exact ⟨hG', hI, fun _ s hs => hA s v' ⟨hs, rfl⟩⟩
      rw [e, s142sm_pr_anchor (P := P) ω hS'k hv'U]
      exact mul_le_mul_of_nonneg_right hind (by positivity)
  have hUc : U.card = k + 2 * c + 1 := s142sm_card_U hω
  set T0 : ℝ := ((k + 2 * c + 1 + k : ℕ) : ℝ) + n * (1 / 2 : ℝ) ^ k with hT0
  have hV : ∀ S' ∈ tS, ∑ V' ∈ tV, cV S' V' ≤ T0 := by
    intro S' hS'
    have hS'k : S'.card = k := (mem_powersetCard.1 (mem_filter.1 hS').1).2
    have hW : (U ∪ S').card ≤ k + 2 * c + 1 + k := by
      rw [← hUc, ← hS'k]; exact card_union_le _ _
    have hcnt : (tV.filter (· ⊆ U ∪ S')).card ≤ k + 2 * c + 1 + k := by
      refine le_trans ?_ hW
      calc (tV.filter (· ⊆ U ∪ S')).card ≤ ((U ∪ S').powersetCard 1).card := by
            refine card_le_card fun V' hV' => ?_
            obtain ⟨h1, h2⟩ := mem_filter.1 hV'
            exact mem_powersetCard.2 ⟨h2, (mem_powersetCard.1 h1).2⟩
        _ = (U ∪ S').card := by rw [card_powersetCard, Nat.choose_one_right]
    have htVc : tV.card = n := by simp [htV, card_powersetCard]
    calc ∑ V' ∈ tV, cV S' V' ≤ ∑ V' ∈ tV, ((if V' ⊆ U ∪ S' then 1 else 0) + (1 / 2 : ℝ) ^ k) :=
          Finset.sum_le_sum fun V' _ => by
            simp only [hcV]; split_ifs <;> simp
      _ = (tV.filter (· ⊆ U ∪ S')).card + n * (1 / 2 : ℝ) ^ k := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
            htVc, nsmul_eq_mul, nsmul_eq_mul, mul_one]
      _ ≤ T0 := by
          rw [hT0]
          have : ((tV.filter (· ⊆ U ∪ S')).card : ℝ) ≤ ((k + 2 * c + 1 + k : ℕ) : ℝ) := by
            exact_mod_cast hcnt
          linarith
  set Sρ := ∑ m ∈ (Icc 1 k).filter (fun m => i₀ ≤ k - m),
      (s142ρ n k c m ^ m + k * s142ρ n k c m ^ (m - 1)) with hSρ
  have hSsum : ∑ S' ∈ tS, wS S' ≤ 1 + 1 / ι * Sρ := by
    rw [← Finset.sum_filter_add_sum_filter_not tS (· = ω 0)]
    have h1 : ∑ S' ∈ tS.filter (· = ω 0), wS S' ≤ 1 := by
      have hsub : tS.filter (· = ω 0) ⊆ {ω 0} := fun S' hS' =>
        mem_singleton.2 (mem_filter.1 hS').2
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun S' _ _ => hwS0 S').trans ?_
      rw [Finset.sum_singleton]
      simp [hwS]
    have h2 : ∑ S' ∈ tS.filter (fun S' => ¬ S' = ω 0), wS S' ≤ 1 / ι * Sρ := by
      have hF : tS.filter (fun S' => ¬ S' = ω 0) =
          ((univ : Finset (Fin n)).powersetCard k).filter
          (fun S' => S' ≠ ω 0 ∧ i₀ ≤ (ω 0 ∩ S').card) := by
        rw [htS, Finset.filter_filter]; congr 1; ext S'; tauto
      rw [hF]
      have hc := s142sm_sum_cost (n := n) (c := c) v h0 hUc i₀ he0
      rw [Finset.sum_congr rfl fun S' hS' => (show wS S' =
          (∏ u ∈ S' \ ω 0, s142ψ v U (ω 0 ∩ S').card (S' \ ω 0).card e0 u) / ι by
        simp only [hwS, (mem_filter.1 hS').2.1, ↓reduceIte])]
      rw [← Finset.sum_div, div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_left hc (by positivity)
    linarith
  rw [Finset.sum_product]
  calc ∑ S' ∈ tS, ∑ V' ∈ tV, Mc * pr (1 / 2 : ℝ) (fun x => G ω x ∧ s142smDom P ω S' V' x)
      ≤ ∑ S' ∈ tS, ∑ V' ∈ tV, Mc * (π * wS S' * cV S' V') :=
        Finset.sum_le_sum fun S' hS' => Finset.sum_le_sum fun V' hV' =>
          mul_le_mul_of_nonneg_left (hκ S' hS' V' hV') hMc0
    _ = ∑ S' ∈ tS, Mc * π * wS S' * ∑ V' ∈ tV, cV S' V' := by
        refine Finset.sum_congr rfl fun S' _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun V' _ => by ring
    _ ≤ ∑ S' ∈ tS, Mc * π * wS S' * T0 :=
        Finset.sum_le_sum fun S' hS' => mul_le_mul_of_nonneg_left (hV S' hS')
          (mul_nonneg (mul_nonneg hMc0 hπ0) (hwS0 S'))
    _ = Mc * π * T0 * ∑ S' ∈ tS, wS S' := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S' _ => by ring
    _ ≤ Mc * π * T0 * (1 + 1 / ι * Sρ) := by
        have : 0 ≤ T0 := by positivity
        exact mul_le_mul_of_nonneg_left hSsum (by positivity)
    _ = π * s142Cl P n k c i₀ := by
        simp only [s142Cl, hMc, hT0, hSρ, hιd]; ring

end Modal.Random
