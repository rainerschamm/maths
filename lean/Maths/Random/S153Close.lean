import Maths.Random.S153Pair
import Maths.Random.S150Close

/-!
# S153, part 3: `S` determines the configuration, and the close pairs

Theorem 153 (monograph Theorem A.31), at `p = 1/2`. For a configuration `ω`, the second
configurations `ω'` with `|S ∩ S'| ≥ i₀` contribute at most `Pr(Good ω) Cl` with
`Cl = ι⁻¹ (1 + ∑_{1 ≤ m ≤ k, k - m ≥ i₀} ρ_m^m)` (`s153_close`; `ρ_m` as for Theorem 149,
`s149tρ'`).

* **`S` determines the configuration** (`s153_eq_of`, the book's "S determines the
  configuration"): on `Good ω`, `C₁ ∪ C₂ = {u ∉ S : no arrow into S}` (forbidden arrows, and
  the requirements (d0)), `C₁` = its points with a loop (the prescribed loops: this replaces
  the book's order condition (o)), and `Vᵢ = {w ∉ S ∪ C₁ ∪ C₂ : no arrow from Cᵢ to w}` (the
  forbidden arrows `Cᵢ → Vᵢ`, and the requirements (m1), (m2)).
* `S' ≠ S` (`s153_pr_ind`): on `Good ω ∧ S' independent` the **cost arrows**
  `(S ∩ S') × W`, `(W \ (C₁ ∪ C₂)) × (S ∩ S')` and the arrows among `W = S' \ S` with an end
  outside `U` are absent; they are not prescribed by `ω`. Keeping only the prescribed arrows
  and the requirements of the points outside `U ∪ S'` (independent, the book's `G⁻_ω`),
  `Pr(Good ω ∧ Ind S') ≤ 2^{-α} 2^{-#cost} e₀^{n - |U ∪ S'|} ≤ Pr(Good ω) ι⁻¹ ∏_{w ∈ W} ψ(w)`
  (each new point outside `U` costs a factor `e₀⁻¹ ≤ 64/49`); the book's bound (kinds a and u
  are the points of `W` outside and inside `U`, a slightly different split with the same
  effect). Summed over `S'` by `s149t_sum_cost`.

Not reviewed by a person.
-/

namespace Modal.Random

open Finset Modal.S045 Modal.PatSM

variable {n : ℕ} {k a m : ℕ} {ω : Fin 5 → Finset (Fin n)} {x : Fin n × Fin n → Bool}

/-! ## Reading the good event -/

section Read

lemma s153_good_val (hG : s153Good ω x) {i : Fin n × Fin n} (hi : i ∈ s153A ω) :
    x i = s153Val ω i := hG.1.1 i hi

lemma s153_forb (hω : ω ∈ s062Cfg n (s153S k a m)) (hG : s153Good ω x) (e : Fin 5) {p q : Fin n}
    (hp : p ∈ ω (s152P e).1) (hq : q ∈ ω (s152P e).2) : x (p, q) = false := by
  rw [s153_good_val hG (s153_mem_A.2 (Or.inl ⟨e, hp, hq⟩))]
  simp only [s153Val, decide_eq_false_iff_not, not_and]
  rintro rfl hp1
  have e1 := s153_key hω hp hp1
  have e2 := s153_key hω hq hp1
  rcases s153_f2 e with h | h
  · exact h (e1.trans e2.symm)
  · rw [h] at e1; exact absurd e1 (by decide)

lemma s153_loop1 (hG : s153Good ω x) {u : Fin n} (hu : u ∈ ω 1) : x (u, u) = true := by
  rw [s153_good_val hG (s153_mem_A.2 (Or.inr (Or.inl ⟨hu, rfl⟩)))]
  simp [s153Val, hu]

lemma s153_loop2 (hω : ω ∈ s062Cfg n (s153S k a m)) (hG : s153Good ω x) {u : Fin n}
    (hu : u ∈ ω 2) : x (u, u) = false := by
  rw [s153_good_val hG (s153_mem_A.2 (Or.inr (Or.inr ⟨hu, rfl⟩)))]
  simp only [s153Val, true_and, decide_eq_false_iff_not]
  intro h; exact absurd (s153_key hω hu h) (by decide)

lemma s153_req_in (hG : s153Good ω x) {u : Fin n} {b : Fin 5} {r : Fin 7} (hu : u ∈ ω b)
    (hr : r ∈ s153ReqIn b) : ∃ i ∈ s153H ω u r, x i = true :=
  hG.1.2 (u, r) (s153_mem_J.2 ⟨b, hu, hr⟩)

lemma s153_req_out (hG : s153Good ω x) {u : Fin n} (hu : u ∉ s062U ω) (r : Fin 7) :
    ∃ i ∈ s062H s153Rq ω u r, x i = true := by
  have h := hG.2 u (mem_sdiff.2 ⟨mem_univ _, hu⟩) r (mem_univ _)
  simp only [s153Pat, Pat.Cyl, not_forall] at h
  obtain ⟨i, hi, hx⟩ := h
  exact ⟨i, hi, by simpa using hx⟩

/-- An arrow from `u` into part `b` (`rq r = (b, true)`) other than the loop. -/
lemma s153_to (hG : s153Good ω x) {u : Fin n} {r : Fin 7} {b : Fin 5}
    (hrb : s153Rq r = (b, true))
    (hu : (∃ c, u ∈ ω c ∧ r ∈ s153ReqIn c) ∨ u ∉ s062U ω) :
    ∃ w ∈ ω b, w ≠ u ∧ x (u, w) = true := by
  rcases hu with ⟨c, huc, hr⟩ | hu
  · obtain ⟨⟨p, q⟩, hi, hx⟩ := s153_req_in hG huc hr
    rcases s153_mem_H.1 hi with ⟨-, rfl, hq, hqu⟩ | ⟨hd, -, -⟩
    · rw [hrb] at hq; exact ⟨q, hq, hqu, hx⟩
    · rw [hrb] at hd; simp at hd
  · obtain ⟨⟨p, q⟩, hi, hx⟩ := s153_req_out hG hu r
    simp only [s062H, hrb, ↓reduceIte, mem_product, mem_singleton] at hi
    obtain ⟨rfl, hq⟩ := hi
    exact ⟨q, hq, fun h => hu (h ▸ s062_sub_U ω b hq), hx⟩

/-- An arrow from part `b` to `u` (`rq r = (b, false)`). -/
lemma s153_from (hG : s153Good ω x) {u : Fin n} {r : Fin 7} {b : Fin 5}
    (hrb : s153Rq r = (b, false))
    (hu : (∃ c, u ∈ ω c ∧ r ∈ s153ReqIn c) ∨ u ∉ s062U ω) :
    ∃ w ∈ ω b, x (w, u) = true := by
  rcases hu with ⟨c, huc, hr⟩ | hu
  · obtain ⟨⟨p, q⟩, hi, hx⟩ := s153_req_in hG huc hr
    rcases s153_mem_H.1 hi with ⟨hd, -, -⟩ | ⟨-, hp, rfl⟩
    · rw [hrb] at hd; simp at hd
    · rw [hrb] at hp; exact ⟨p, hp, hx⟩
  · obtain ⟨⟨p, q⟩, hi, hx⟩ := s153_req_out hG hu r
    simp only [s062H, hrb, Bool.false_eq_true, ↓reduceIte, mem_product, mem_singleton] at hi
    obtain ⟨hp, rfl⟩ := hi
    exact ⟨p, hp, hx⟩

lemma s153_parts (_hω : ω ∈ s062Cfg n (s153S k a m)) (u : Fin n) :
    u ∈ ω 0 ∨ u ∈ ω 1 ∨ u ∈ ω 2 ∨ u ∈ ω 3 ∨ u ∈ ω 4 ∨ u ∉ s062U ω := by
  by_cases hu : u ∈ s062U ω
  · obtain ⟨b, hb⟩ := s062_mem_U.1 hu
    fin_cases b <;> simp_all
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hu))))

end Read

/-! ## `S` determines the configuration -/

section Uniq

/-- The points outside `S` with no arrow into `S`. -/
def s153Cls (x : Fin n × Fin n → Bool) (S : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun u => u ∉ S ∧ ∀ w ∈ S, x (u, w) = false

/-- The points outside `T` with no arrow from `C`. -/
def s153Reg (x : Fin n × Fin n → Bool) (T C : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun w => w ∉ T ∧ ∀ c ∈ C, x (c, w) = false

lemma s153_cls (hω : ω ∈ s062Cfg n (s153S k a m)) (hG : s153Good ω x) :
    s153Cls x (ω 0) = ω 1 ∪ ω 2 := by
  have key := fun {b c : Fin 5} {w : Fin n} (h1 : w ∈ ω b) (h2 : w ∈ ω c) => s153_key hω h1 h2
  ext u
  simp only [s153Cls, mem_filter, mem_univ, true_and, mem_union]
  constructor
  · rintro ⟨hu0, hno⟩
    rcases s153_parts hω u with h | h | h | h | h | h
    · exact absurd h hu0
    · exact Or.inl h
    · exact Or.inr h
    all_goals exfalso
    · obtain ⟨w, hw, -, hx⟩ := s153_to (r := 0) hG rfl (Or.inl ⟨3, h, by decide⟩)
      rw [hno w hw] at hx; exact Bool.false_ne_true hx
    · obtain ⟨w, hw, -, hx⟩ := s153_to (r := 0) hG rfl (Or.inl ⟨4, h, by decide⟩)
      rw [hno w hw] at hx; exact Bool.false_ne_true hx
    · obtain ⟨w, hw, -, hx⟩ := s153_to (r := 0) hG rfl (Or.inr h)
      rw [hno w hw] at hx; exact Bool.false_ne_true hx
  · rintro (h | h)
    · exact ⟨fun h0 => absurd (key h0 h) (by decide), fun w hw => s153_forb hω hG 1 h hw⟩
    · exact ⟨fun h0 => absurd (key h0 h) (by decide), fun w hw => s153_forb hω hG 2 h hw⟩

lemma s153_C1 (hω : ω ∈ s062Cfg n (s153S k a m)) (hG : s153Good ω x) :
    ω 1 = (s153Cls x (ω 0)).filter fun u => x (u, u) = true := by
  rw [s153_cls hω hG]
  ext u
  simp only [mem_filter, mem_union]
  constructor
  · intro h; exact ⟨Or.inl h, s153_loop1 hG h⟩
  · rintro ⟨h | h, hx⟩
    · exact h
    · rw [s153_loop2 hω hG h] at hx; exact absurd hx (by decide)

lemma s153_C2 (hω : ω ∈ s062Cfg n (s153S k a m)) (hG : s153Good ω x) :
    ω 2 = (s153Cls x (ω 0)).filter fun u => x (u, u) = false := by
  rw [s153_cls hω hG]
  ext u
  simp only [mem_filter, mem_union]
  constructor
  · intro h; exact ⟨Or.inr h, s153_loop2 hω hG h⟩
  · rintro ⟨h | h, hx⟩
    · rw [s153_loop1 hG h] at hx; exact absurd hx (by decide)
    · exact h

lemma s153_V (hω : ω ∈ s062Cfg n (s153S k a m)) (hG : s153Good ω x) :
    ω 3 = s153Reg x (ω 0 ∪ ω 1 ∪ ω 2) (ω 1) ∧ ω 4 = s153Reg x (ω 0 ∪ ω 1 ∪ ω 2) (ω 2) := by
  have key := fun {b c : Fin 5} {w : Fin n} (h1 : w ∈ ω b) (h2 : w ∈ ω c) => s153_key hω h1 h2
  constructor
  · ext w
    simp only [s153Reg, mem_filter, mem_univ, true_and, mem_union, not_or]
    constructor
    · intro h
      exact ⟨⟨⟨fun h' => absurd (key h' h) (by decide), fun h' => absurd (key h' h) (by decide)⟩,
        fun h' => absurd (key h' h) (by decide)⟩, fun c hc => s153_forb hω hG 3 hc h⟩
    · rintro ⟨⟨⟨h0, h1⟩, h2⟩, hno⟩
      rcases s153_parts hω w with h | h | h | h | h | h
      · exact absurd h h0
      · exact absurd h h1
      · exact absurd h h2
      · exact h
      all_goals exfalso
      · obtain ⟨c, hc, hx⟩ := s153_from (r := 5) hG rfl (Or.inl ⟨4, h, by decide⟩)
        rw [hno c hc] at hx; exact Bool.false_ne_true hx
      · obtain ⟨c, hc, hx⟩ := s153_from (r := 5) hG rfl (Or.inr h)
        rw [hno c hc] at hx; exact Bool.false_ne_true hx
  · ext w
    simp only [s153Reg, mem_filter, mem_univ, true_and, mem_union, not_or]
    constructor
    · intro h
      exact ⟨⟨⟨fun h' => absurd (key h' h) (by decide), fun h' => absurd (key h' h) (by decide)⟩,
        fun h' => absurd (key h' h) (by decide)⟩, fun c hc => s153_forb hω hG 4 hc h⟩
    · rintro ⟨⟨⟨h0, h1⟩, h2⟩, hno⟩
      rcases s153_parts hω w with h | h | h | h | h | h
      · exact absurd h h0
      · exact absurd h h1
      · exact absurd h h2
      · exfalso
        obtain ⟨c, hc, hx⟩ := s153_from (r := 6) hG rfl (Or.inl ⟨3, h, by decide⟩)
        rw [hno c hc] at hx; exact Bool.false_ne_true hx
      · exact h
      · exfalso
        obtain ⟨c, hc, hx⟩ := s153_from (r := 6) hG rfl (Or.inr h)
        rw [hno c hc] at hx; exact Bool.false_ne_true hx

/-- **A good configuration is determined by `S`.** -/
theorem s153_eq_of {ω₁ ω₂ : Fin 5 → Finset (Fin n)} (h₁ : ω₁ ∈ s062Cfg n (s153S k a m))
    (h₂ : ω₂ ∈ s062Cfg n (s153S k a m)) (hG₁ : s153Good ω₁ x) (hG₂ : s153Good ω₂ x)
    (e0 : ω₁ 0 = ω₂ 0) : ω₁ = ω₂ := by
  have e1 : ω₁ 1 = ω₂ 1 := by rw [s153_C1 h₁ hG₁, s153_C1 h₂ hG₂, e0]
  have e2 : ω₁ 2 = ω₂ 2 := by rw [s153_C2 h₁ hG₁, s153_C2 h₂ hG₂, e0]
  obtain ⟨v1, v2⟩ := s153_V h₁ hG₁
  obtain ⟨w1, w2⟩ := s153_V h₂ hG₂
  funext b
  fin_cases b
  · exact e0
  · exact e1
  · exact e2
  · show ω₁ 3 = ω₂ 3; rw [v1, w1, e0, e1, e2]
  · show ω₁ 4 = ω₂ 4; rw [v2, w2, e0, e1, e2]

lemma s153_ind (hω : ω ∈ s062Cfg n (s153S k a m)) (hG : s153Good ω x) : Ind (ω 0) x := by
  rintro ⟨p, q⟩ hi
  rw [mem_product] at hi
  exact s153_forb hω hG 0 hi.1 hi.2

open Classical in
lemma s153_count (T : Finset (Fin 5 → Finset (Fin n))) (hT : T ⊆ s062Cfg n (s153S k a m))
    (S' : Finset (Fin n)) :
    (T.filter fun ω' => s153Good ω' x ∧ ω' 0 = S').card ≤ 1 := by
  rw [card_le_one]
  intro ω₁ h₁ ω₂ h₂
  obtain ⟨h₁T, hG₁, hS₁⟩ := mem_filter.1 h₁
  obtain ⟨h₂T, hG₂, hS₂⟩ := mem_filter.1 h₂
  exact s153_eq_of (hT h₁T) (hT h₂T) hG₁ hG₂ (hS₁.trans hS₂.symm)

end Uniq

/-! ## Another `S'` -/

section Ind

lemma s153_f3 : ∀ e : Fin 5, (s152P e).1 = 0 → s152P e = (0, 0) := by decide

lemma s153_f4 : ∀ e : Fin 5, (s152P e).2 = 0 →
    (s152P e).1 = 0 ∨ (s152P e).1 = 1 ∨ (s152P e).1 = 2 := by decide

/-- **Another `S'`**: `Pr(Good ω ∧ Ind S') ≤ Pr(Good ω) ι⁻¹ ∏_{w ∈ S' \ S} ψ(w)`. -/
theorem s153_pr_ind (hω : ω ∈ s062Cfg n (s153S k a m)) (hka : k ≤ a) (hkm : k ≤ m)
    (hι : 0 < s153ι k a m) (he0 : 49 / 64 ≤ s153E0 k a m)
    (htn : k + 2 * a + 2 * m + k ≤ n) {S' : Finset (Fin n)} (hS' : S'.card = k)
    (hne : S' ≠ ω 0) :
    pr (1 / 2) (fun x => s153Good ω x ∧ Ind S' x) ≤
      pr (1 / 2) (s153Good ω) * ((s153ι k a m)⁻¹ *
        ∏ w ∈ S' \ ω 0, s149tψ (s062U ω) k (ω 0 ∩ S').card w) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set U := s062U ω with hUdef
  set t := k + 2 * a + 2 * m with ht
  set e0 := s153E0 k a m with he0def
  set W := S' \ ω 0 with hW
  set I := ω 0 ∩ S' with hI
  set G1 := I ×ˢ W with hG1
  set G2 := (W \ (ω 1 ∪ ω 2)) ×ˢ I with hG2
  set G3 := (W ×ˢ W) \ ((W ∩ U) ×ˢ (W ∩ U)) with hG3
  set Gn := G1 ∪ G2 ∪ G3 with hGn
  set A := s153A ω with hA
  set U₀ := U ∪ S' with hU₀
  have hWS : ∀ w ∈ W, w ∉ ω 0 := fun w hw => (mem_sdiff.1 hw).2
  have hWS' : W ⊆ S' := sdiff_subset
  have hIS : I ⊆ ω 0 := inter_subset_left
  have hIS' : I ⊆ S' := inter_subset_right
  have key := fun {b c : Fin 5} {w : Fin n} (h1 : w ∈ ω b) (h2 : w ∈ ω c) => s153_key hω h1 h2
  have hGnS : Gn ⊆ S' ×ˢ S' := by
    refine union_subset (union_subset ?_ ?_) ?_
    · exact product_subset_product hIS' hWS'
    · exact product_subset_product (sdiff_subset.trans hWS') hIS'
    · exact sdiff_subset.trans (product_subset_product hWS' hWS')
  -- the cost arrows are not prescribed
  have hGnA : Disjoint Gn A := by
    rw [Finset.disjoint_left]
    rintro ⟨p, q⟩ hpq hA'
    rcases mem_union.1 hpq with h | h
    · rcases mem_union.1 h with h | h
      · obtain ⟨h1, h2⟩ := mem_product.1 h
        have hp0 := hIS h1
        rcases s153_mem_A.1 hA' with ⟨e, hp', hq'⟩ | ⟨hp', rfl⟩ | ⟨hp', rfl⟩
        · have e1 := key hp' hp0
          have : s152P e = (0, 0) := s153_f3 e e1
          rw [this] at hq'
          exact hWS q h2 hq'
        · exact absurd (key hp0 hp') (by decide)
        · exact absurd (key hp0 hp') (by decide)
      · obtain ⟨h1, h2⟩ := mem_product.1 h
        have hq0 := hIS h2
        obtain ⟨hpW, hpC⟩ := mem_sdiff.1 h1
        rcases s153_mem_A.1 hA' with ⟨e, hp', hq'⟩ | ⟨hp', rfl⟩ | ⟨hp', rfl⟩
        · have e2 := key hq' hq0
          have : (s152P e).1 = 0 ∨ (s152P e).1 = 1 ∨ (s152P e).1 = 2 := s153_f4 e e2
          rcases this with h' | h' | h'
          · rw [h'] at hp'; exact hWS p hpW hp'
          · rw [h'] at hp'; exact hpC (mem_union_left _ hp')
          · rw [h'] at hp'; exact hpC (mem_union_right _ hp')
        · exact hpC (mem_union_left _ hp')
        · exact hpC (mem_union_right _ hp')
    · obtain ⟨h1, h2⟩ := mem_sdiff.1 h
      obtain ⟨hpW, hqW⟩ := mem_product.1 h1
      have := mem_product.1 (s153_A_sub ω hA')
      exact h2 (mem_product.2 ⟨mem_inter.2 ⟨hpW, this.1⟩, mem_inter.2 ⟨hqW, this.2⟩⟩)
  -- the dominating event
  set P1 : Pat n := ⟨A ∪ Gn, fun i => if i ∈ A then s153Val ω i else false⟩ with hP1
  have hAU : A ⊆ U₀ ×ˢ U₀ := (s153_A_sub ω).trans
    (product_subset_product subset_union_left subset_union_left)
  have hGU : Gn ⊆ U₀ ×ˢ U₀ := hGnS.trans
    (product_subset_product subset_union_right subset_union_right)
  have hmono : pr (1 / 2) (fun x => s153Good ω x ∧ Ind S' x) ≤
      pr (1 / 2) (fun x => P1.Cyl x ∧ ∀ v ∈ univ \ U₀, s153Out ω v x) := by
    refine pr_mono hp hp1 fun x ⟨hG, hInd⟩ => ⟨fun i hi => ?_, fun v hv => hG.2 v ?_⟩
    · simp only [hP1]
      by_cases hiA : i ∈ A
      · simp only [hiA, ↓reduceIte]; exact s153_good_val hG hiA
      · simp only [hiA, ↓reduceIte]
        exact hInd i (hGnS ((mem_union.1 hi).resolve_left hiA))
    · obtain ⟨-, hv'⟩ := mem_sdiff.1 hv
      exact mem_sdiff.2 ⟨mem_univ _, fun h => hv' (mem_union_left _ h)⟩
  have hdepP : DependsOn P1.Cyl ↑(U₀ ×ˢ U₀) :=
    (psm_dep_cyl P1).mono (Finset.coe_subset.2 (union_subset hAU hGU))
  have hdepO : ∀ v ∉ U₀, DependsOn (s153Out ω v) ↑(s062KK U₀ v) := fun v _ =>
    (s153_dep_out ω v).mono (Finset.coe_subset.2 (psm_KK_mono subset_union_left v))
  rw [Modal.GenSM.gsm_pr_in_out hdepP (s153Out ω) hdepO, psm_pr_cyl_half,
    Finset.prod_congr rfl fun v hv => s153_pr_out hω (fun h =>
      (mem_sdiff.1 hv).2 (mem_union_left _ h)), Finset.prod_const] at hmono
  -- sizes
  set mW := W.card with hmW
  set i := I.card with hi
  set aW := (W.filter (· ∈ U)).card with haW
  set bW := (W.filter (· ∉ U)).card with hbW
  have hab : aW + bW = mW := card_filter_add_card_filter_not _
  have hk : k = i + mW := by
    have := card_sdiff_add_card_inter S' (ω 0)
    rw [inter_comm, ← hW, ← hI, ← hmW, ← hi, hS'] at this
    omega
  have hm1 : 1 ≤ mW := by
    by_contra h0
    have h0' : W = ∅ := card_eq_zero.1 (by omega)
    have hsub : S' ⊆ ω 0 := sdiff_eq_empty_iff_subset.1 h0'
    exact hne (eq_of_subset_of_card_le hsub (by rw [s153_card hω 0, hS']; rfl))
  have hcardU₀ : (univ \ U₀).card + t + bW = n := by
    have hS'U : S' \ U = W.filter (· ∉ U) := by
      ext w
      simp only [mem_sdiff, mem_filter, hW]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun h => h2 (s062_sub_U ω 0 h)⟩, h2⟩
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    have h1 : U₀.card = U.card + (S' \ U).card := by
      rw [hU₀, ← card_union_of_disjoint disjoint_sdiff, union_sdiff_self_eq_union]
    have h2 := card_sdiff_add_card_eq_card (subset_univ U₀)
    rw [card_univ, Fintype.card_fin] at h2
    rw [hS'U, ← hbW, hUdef, s153_card_U hω, ← ht] at h1
    omega
  have hGcard : i * aW + (2 * i + mW) * bW ≤ Gn.card := by
    have d12 : Disjoint G1 G2 := disjoint_product.2 (Or.inl (Finset.disjoint_left.2
      fun p h1 h2 => hWS p (mem_sdiff.1 h2).1 (hIS h1)))
    have d13 : Disjoint G1 G3 := Finset.disjoint_left.2 fun pq h1 h3 => by
      have := mem_product.1 (mem_sdiff.1 h3).1
      exact hWS _ this.1 (hIS (mem_product.1 h1).1)
    have d23 : Disjoint G2 G3 := Finset.disjoint_left.2 fun pq h2 h3 => by
      have := mem_product.1 (mem_sdiff.1 h3).1
      exact hWS _ this.2 (hIS (mem_product.1 h2).2)
    have c12 : (G1 ∪ G2).card = G1.card + G2.card := card_union_of_disjoint d12
    have c123 : Gn.card = G1.card + G2.card + G3.card := by
      rw [hGn, card_union_of_disjoint (disjoint_union_left.2 ⟨d13, d23⟩), c12]
    have cG1 : G1.card = i * mW := card_product _ _
    have cG2 : G2.card = (W \ (ω 1 ∪ ω 2)).card * i := card_product _ _
    have hWU : (W ∩ U) = W.filter (· ∈ U) := by ext; simp
    have cG3 : G3.card + aW * aW = mW * mW := by
      rw [hG3, card_sdiff_of_subset (product_subset_product inter_subset_left inter_subset_left),
        card_product, card_product, hWU, ← haW, ← hmW]
      have : aW * aW ≤ mW * mW := Nat.mul_le_mul (card_filter_le _ _) (card_filter_le _ _)
      exact Nat.sub_add_cancel this
    have hb2 : bW ≤ (W \ (ω 1 ∪ ω 2)).card := by
      refine card_le_card fun w hw => ?_
      obtain ⟨hw1, hw2⟩ := mem_filter.1 hw
      refine mem_sdiff.2 ⟨hw1, fun h => hw2 ?_⟩
      rcases mem_union.1 h with h | h
      · exact s062_sub_U ω 1 h
      · exact s062_sub_U ω 2 h
    have h1 : bW * i ≤ (W \ (ω 1 ∪ ω 2)).card * i := Nat.mul_le_mul_right _ hb2
    have h2 : (aW + bW) * (aW + bW) = mW * mW := by rw [hab]
    nlinarith
  -- the product of the costs
  have hψ : ∏ w ∈ W, s149tψ U k i w =
      (64 / 49 * (32 / 49 : ℝ) ^ i) ^ aW *
        (64 / 49 * (32 / 49 : ℝ) ^ i * (1 / 2) ^ k) ^ bW := by
    rw [← prod_filter_mul_prod_filter_not W (· ∈ U)]
    congr 1
    · rw [prod_congr rfl fun w hw => (by simp only [s149tψ, (mem_filter.1 hw).2, ↓reduceIte] :
        s149tψ U k i w = 64 / 49 * (32 / 49 : ℝ) ^ i), prod_const]
    · rw [prod_congr rfl fun w hw => (by simp only [s149tψ, (mem_filter.1 hw).2, ↓reduceIte] :
        s149tψ U k i w = 64 / 49 * (32 / 49 : ℝ) ^ i * (1 / 2) ^ k), prod_const]
  have harith := s149t_cost_arith hm1 hab hk hGcard
  rw [← hψ] at harith
  have hcardAG : (A ∪ Gn).card = s153α k a m + Gn.card := by
    rw [union_comm, card_union_of_disjoint hGnA, hA, s153_card_A hω]; ring
  have hP1K : P1.K = A ∪ Gn := rfl
  rw [hP1K, hcardAG, pow_add] at hmono
  -- comparison with `Pr(Good ω)`
  have hπ := s153_pr_good_ge hω hka hkm
  rw [s153_sum_s, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at hπ
  have he0p : 0 < e0 := lt_of_lt_of_le (by norm_num) he0
  have hinv : e0⁻¹ ≤ 64 / 49 := by
    rw [inv_le_comm₀ he0p (by norm_num)]; linarith
  have hsplit : e0 ^ (n - t) = e0 ^ (univ \ U₀).card * e0 ^ bW := by
    rw [← pow_add]; congr 1; omega
  have hb : e0⁻¹ ^ bW ≤ (64 / 49 : ℝ) ^ k := by
    have hbk : bW ≤ k := by omega
    calc e0⁻¹ ^ bW ≤ (64 / 49 : ℝ) ^ bW := pow_le_pow_left₀ (by positivity) hinv _
      _ ≤ (64 / 49 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hbk
  set Ψ := ∏ w ∈ W, s149tψ U k i w with hΨ
  have hΨ0 : 0 ≤ Ψ := prod_nonneg fun w _ => by unfold s149tψ; split_ifs <;> positivity
  calc pr (1 / 2) (fun x => s153Good ω x ∧ Ind S' x)
      ≤ (1 / 2 : ℝ) ^ s153α k a m * (1 / 2) ^ Gn.card * e0 ^ (univ \ U₀).card := hmono
    _ = ((1 / 2 : ℝ) ^ s153α k a m * s153ι k a m * e0 ^ (n - t)) *
          ((s153ι k a m)⁻¹ * ((1 / 2) ^ Gn.card * e0⁻¹ ^ bW)) := by
        rw [hsplit, inv_pow]
        field_simp
    _ ≤ pr (1 / 2) (s153Good ω) * ((s153ι k a m)⁻¹ * ((1 / 2) ^ Gn.card * (64 / 49) ^ k)) := by
        refine mul_le_mul hπ ?_ (by positivity) (pr_nonneg hp hp1 _)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity))
          (inv_nonneg.2 hι.le)
    _ ≤ pr (1 / 2) (s153Good ω) * ((s153ι k a m)⁻¹ * Ψ) := by
        refine mul_le_mul_of_nonneg_left ?_ (pr_nonneg hp hp1 _)
        exact mul_le_mul_of_nonneg_left harith (inv_nonneg.2 hι.le)

end Ind

/-! ## The close pairs -/

/-- `Cl = ι⁻¹ (1 + ∑_{1 ≤ m ≤ k, k - m ≥ i₀} ρ_m^m)`. -/
noncomputable def s153Cl (n k a m i₀ : ℕ) : ℝ :=
  (s153ι k a m)⁻¹ * s149tCl n k (k + 2 * a + 2 * m) i₀

/-- The event that dominates the good second configurations with `S'`. -/
def s153Dom (ω : Fin 5 → Finset (Fin n)) (S' : Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    Prop :=
  if S' = ω 0 then True else Ind S' x

/-- **The close pairs**: `∑_{ω', |S ∩ S'| ≥ i₀} Pr(Good ω ∧ Good ω') ≤ Pr(Good ω) Cl`. -/
theorem s153_close (hω : ω ∈ s062Cfg n (s153S k a m)) (hka : k ≤ a) (hkm : k ≤ m)
    (hι : 0 < s153ι k a m) (hι1 : s153ι k a m ≤ 1) (he0 : 49 / 64 ≤ s153E0 k a m)
    (htn : k + 2 * a + 2 * m + k ≤ n) (i₀ : ℕ) :
    ∑ ω' ∈ (s062Cfg n (s153S k a m)).filter (fun ω' => ¬ (ω 0 ∩ ω' 0).card < i₀),
        pr (1 / 2 : ℝ) (fun x => s153Good ω x ∧ s153Good ω' x) ≤
      pr (1 / 2 : ℝ) (s153Good ω) * s153Cl n k a m i₀ := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set G := s153Good (n := n) with hG
  set s := (s062Cfg n (s153S k a m)).filter (fun ω' => ¬ (ω 0 ∩ ω' 0).card < i₀) with hs
  set tS := ((univ : Finset (Fin n)).powersetCard k).filter (fun S' => i₀ ≤ (ω 0 ∩ S').card)
  set π := pr (1 / 2 : ℝ) (G ω) with hπ
  set U := s062U ω with hUdef
  set ιi := (s153ι k a m)⁻¹ with hιi
  have hπ0 : 0 ≤ π := pr_nonneg hp hp1 _
  have hιi1 : 1 ≤ ιi := by rw [hιi]; exact one_le_inv₀ hι |>.2 hι1
  have h0 : (ω 0).card = k := s153_card hω 0
  have hUc : U.card = k + 2 * a + 2 * m := by rw [hUdef, s153_card_U hω]
  have hmaps : ∀ ω' ∈ s, ω' 0 ∈ tS := by
    intro ω' hω'
    obtain ⟨hω'c, hi⟩ := mem_filter.1 hω'
    simp only [tS, mem_filter, mem_powersetCard, subset_univ, true_and]
    exact ⟨s153_card hω'c 0, not_lt.1 hi⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ S' ∈ tS,
      ∑ ω' ∈ s with ω' 0 = S', pr (1 / 2 : ℝ) (fun x => G ω x ∧ G ω' x) ≤
        (1 : ℕ) * pr (1 / 2 : ℝ) (fun x => G ω x ∧ s153Dom ω S' x) := by
    intro S' _
    refine s150_sum_mult hp hp1 _ (G ω) (s153Dom ω S') G 1 ?_ ?_
    · intro x
      refine le_trans (card_le_card ?_) (s153_count (x := x)
        (s.filter fun ω' => ω' 0 = S') (fun ω' h => (mem_filter.1 (mem_filter.1 h).1).1) S')
      intro ω' h
      obtain ⟨h1, -, h2⟩ := mem_filter.1 h
      exact mem_filter.2 ⟨h1, h2, (mem_filter.1 h1).2⟩
    · intro x j hj _ hb'
      obtain ⟨hj1, hj2⟩ := mem_filter.1 hj
      unfold s153Dom
      by_cases hS : S' = ω 0
      · simp only [hS, ↓reduceIte]
      · simp only [hS, ↓reduceIte]
        rw [← hj2]; exact s153_ind (mem_filter.1 hj1).1 hb'
  have hbound : ∀ S' ∈ tS,
      pr (1 / 2 : ℝ) (fun x => G ω x ∧ s153Dom ω S' x) ≤
        if S' = ω 0 then π else π * (ιi * ∏ u ∈ S' \ ω 0, s149tψ U k (ω 0 ∩ S').card u) := by
    intro S' hS'
    unfold s153Dom
    by_cases hS : S' = ω 0
    · simp only [hS, ↓reduceIte]
      exact le_of_eq (pr_congr fun x => by simp)
    · simp only [hS, ↓reduceIte]
      exact s153_pr_ind hω hka hkm hι he0 htn (mem_powersetCard.1 (mem_filter.1 hS').1).2 hS
  calc ∑ S' ∈ tS, ∑ ω' ∈ s with ω' 0 = S', pr (1 / 2 : ℝ) (fun x => G ω x ∧ G ω' x)
      ≤ ∑ S' ∈ tS, (if S' = ω 0 then π else
          π * (ιi * ∏ u ∈ S' \ ω 0, s149tψ U k (ω 0 ∩ S').card u)) :=
        Finset.sum_le_sum fun S' hS' => (hfib S' hS').trans (by
          rw [Nat.cast_one, one_mul]; exact hbound S' hS')
    _ = ∑ S' ∈ tS.filter (· = ω 0), π +
        ∑ S' ∈ tS.filter (fun S' => ¬ S' = ω 0),
          π * (ιi * ∏ u ∈ S' \ ω 0, s149tψ U k (ω 0 ∩ S').card u) := by
        rw [← Finset.sum_filter_add_sum_filter_not tS (· = ω 0)]
        congr 1
        · exact Finset.sum_congr rfl fun S' hS' => by rw [(mem_filter.1 hS').2]; simp
        · exact Finset.sum_congr rfl fun S' hS' => by simp [(mem_filter.1 hS').2]
    _ ≤ π * ιi + π * (ιi * ∑ mm ∈ (Icc 1 k).filter (fun mm => i₀ ≤ k - mm),
          s149tρ' n k (k + 2 * a + 2 * m) mm ^ mm) := by
        gcongr
        · have hsub : tS.filter (· = ω 0) ⊆ {ω 0} := fun S' hS' =>
            mem_singleton.2 (mem_filter.1 hS').2
          refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hπ0).trans ?_
          rw [Finset.sum_singleton]
          exact le_mul_of_one_le_right hπ0 hιi1
        · rw [← Finset.mul_sum, ← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
            (by linarith)) hπ0
          have hF : tS.filter (fun S' => ¬ S' = ω 0) =
              ((univ : Finset (Fin n)).powersetCard k).filter
              (fun S' => S' ≠ ω 0 ∧ i₀ ≤ (ω 0 ∩ S').card) := by
            rw [Finset.filter_filter]; congr 1; ext S'; tauto
          rw [hF]
          exact s149t_sum_cost h0 hUc i₀
    _ = π * s153Cl n k a m i₀ := by unfold s153Cl s149tCl; ring

end Modal.Random
