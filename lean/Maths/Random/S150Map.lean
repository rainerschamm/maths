import Maths.Random.S150Close
import Maths.Random.S149T1Map
import Maths.Random.S062E15831

/-!
# S150, part 4: the frames, the event `E_*` and the partition (Lemma 38)

Theorem 150 (monograph Theorem A.51). The roles of the five non-central points are
`h, z, s, c, y = 0, 1, 2, 3, 4`; the absent arrows among them are `s ↛ s`, `c ↛ s`, `y ↛ s`,
`h ↛ y`, `z ↛ y`, `y ↛ z`, `y ↛ y` if `y` has no loop (`ℓ = false`) and `s ↛ z` if `σ`
(`s150Abs`); all other arrows are present. This is exactly what (K1)–(K4) of the book say (`h`
and `c` hosts for `y` and `s`; the hypotheses (K2)–(K4) fix every other arrow among
`y, s, z` but the loop at `y` and `s → z`), so the frames are described by their absent arrows,
as for Theorem 149 (`S150Hyp σ ℓ inv RF`: the point `a` has role `inv a`).

* `s150Ev m`: the book's event `E_*`: for every 3-set `V` and every point `u`, more than `m`
  successors of `u` in `{v ∈ Z(V) : V → v}`, more than `m` outside `Z(V)`, and, if `u ∉ V`,
  more than `m` in `{v ∈ Z(V) : V ↛ v}`;
* `s150_pr_notEv_le`: `Pr(¬ E_*) ≤ 3 n^{4+m} (1 - 2^{-7})^{n-4-m}` (a union bound, each
  required successor being a pattern on at most `7` arrows; the book: Chernoff);
* **`s150_map`**: on `E_*` with `m = k + c + 3 + e`, a good configuration `(S, C, V, Q)` gives
  a partition with clusters `P_s = S`, `P_c = C`, `P_y = V`, `P_z = Q` (`σ`) resp.
  `Q* = {u ∉ S ∪ C ∪ V : u ↛ V, V ↛ u}` (`¬σ`, then `e = 0`), `P_h = Z(V) \ (V ∪ Q ∪ P_z)`,
  and the rest for `x`. As in the book, Lemma 38 (`s059_mapsOnto_toF`).
-/

namespace Modal.Random

open Finset Modal.S045 Modal.PatSM

variable {n : ℕ}

/-! ## The event `E_*` -/

/-- **The book's event `E_*`.** -/
def s150Ev (m : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ V : Finset (Fin n), V.card = 3 → ∀ u : Fin n,
    m < ((s055Z x V).filter fun v => (∃ w ∈ V, x (w, v) = true) ∧ x (u, v) = true).card ∧
    m < ((s055Z x V)ᶜ.filter fun v => x (u, v) = true).card ∧
    (u ∉ V → m < ((s055Z x V).filter fun v =>
      (∀ w ∈ V, x (w, v) = false) ∧ x (u, v) = true).card)

/-- The pattern of a required successor `v` of `u` of type `τ` (`0`: in `Z(V)` with all
arrows `V → v`; `1`: with all arrows `v → V`; `2`: in `Z(V)` without arrows `V → v`). -/
def s150EP (V : Finset (Fin n)) (u : Fin n) (τ : Fin 3) (v : Fin n) : Pat n :=
  ⟨({v} ×ˢ V ∪ (if τ = 1 then ∅ else V ×ˢ {v})) ∪ {(u, v)},
    fun i => if i.1 = v then decide (τ = 1) else if i.1 = u then true else decide (τ = 0)⟩

lemma s150_EP_card (V : Finset (Fin n)) (hV : V.card = 3) (u : Fin n) (τ : Fin 3)
    (v : Fin n) : (s150EP V u τ v).K.card ≤ 7 := by
  unfold s150EP
  dsimp only
  refine (card_union_le _ _).trans ?_
  rw [card_singleton]
  refine Nat.add_le_add_right ((card_union_le _ _).trans ?_) 1
  rw [card_product, card_singleton, hV]
  split_ifs
  · simp
  · rw [card_product, card_singleton, hV]

lemma s150_EP_mem {V : Finset (Fin n)} {u τ v} {a b : Fin n} (h : (a, b) ∈ (s150EP V u τ v).K) :
    (a = v ∧ b ∈ V) ∨ ((a ∈ V ∨ a = u) ∧ b = v) := by
  unfold s150EP at h
  simp only [mem_union, mem_product, mem_singleton, Prod.mk.injEq] at h
  rcases h with (h | h) | h
  · exact Or.inl h
  · split_ifs at h
    · simp at h
    · simp only [mem_product, mem_singleton] at h; exact Or.inr ⟨Or.inl h.1, h.2⟩
  · exact Or.inr ⟨Or.inr h.1, h.2⟩

open Classical in
/-- One `V`, one `u`, one type. -/
lemma s150_one (hn : 1 ≤ n) {m : ℕ} {V : Finset (Fin n)} (hV : V.card = 3) (u : Fin n)
    (τ : Fin 3) (hm : m + 4 ≤ n) :
    pr (1 / 2) (fun x => ((univ \ (V ∪ {u})).filter fun v =>
      (s150EP V u τ v).Cyl x).card ≤ m) ≤
      (n : ℝ) ^ m * (1 - (1 / 2 : ℝ) ^ 7) ^ (n - 4 - m) := by
  classical
  set W := univ \ (V ∪ {u}) with hW
  have hWv : ∀ v ∈ W, v ∉ V ∧ v ≠ u := fun v hv => by
    simp only [hW, mem_sdiff, mem_univ, true_and, mem_union, mem_singleton, not_or] at hv
    exact hv
  set ρ := 1 - (1 / 2 : ℝ) ^ 7 with hρ
  have hρ0 : 0 ≤ ρ := by norm_num [hρ]
  have hρ1 : ρ ≤ 1 := by norm_num [hρ]
  have hdep : ∀ v ∈ W, DependsOn (s150EP V u τ v).Cyl ↑(s150EP V u τ v).K :=
    fun v _ => psm_dep_cyl _
  have hdisj : ∀ v ∈ W, ∀ w ∈ W, v ≠ w →
      Disjoint (↑(s150EP V u τ v).K : Set (Fin n × Fin n)) ↑(s150EP V u τ w).K := by
    intro v hv w hw hvw
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    have hv' := hWv v hv
    have hw' := hWv w hw
    rcases s150_EP_mem h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;>
      rcases s150_EP_mem h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
    · exact hvw (ha1.symm.trans ha2)
    · exact hw'.1 (hb2 ▸ hb1)
    · rcases ha1 with h | h
      · exact hw'.1 (ha2 ▸ h)
      · exact hw'.2 (ha2 ▸ h)
    · exact hvw (hb1.symm.trans hb2)
  have hρv : ∀ v ∈ W, pr (1 / 2) (fun x => ¬ (s150EP V u τ v).Cyl x) ≤ ρ := by
    intro v _
    have h1 := pr_add_not (p := (1 / 2 : ℝ)) (s150EP V u τ v).Cyl
    rw [psm_pr_cyl_half] at h1
    have h2 : (1 / 2 : ℝ) ^ 7 ≤ (1 / 2 : ℝ) ^ (s150EP V u τ v).K.card :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (s150_EP_card V hV u τ v)
    rw [hρ]; linarith
  have hfew := s062_pr_few_le (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) W
    (fun v => (s150EP V u τ v).Cyl) (fun v => ↑(s150EP V u τ v).K) hdep hdisj hρ0 hρv m
  refine hfew.trans ?_
  set N := W.card with hN
  have hNn : N ≤ n := by
    calc N ≤ (univ : Finset (Fin n)).card := card_le_card sdiff_subset
      _ = n := by simp
  have hNy : n - 4 ≤ N := by
    have : (V ∪ {u}).card ≤ 4 := by
      have := card_union_le V {u}; rw [card_singleton, hV] at this; exact this
    rw [hN, hW, card_sdiff, inter_univ, card_univ, Fintype.card_fin]; omega
  have hmN : m ≤ N := by omega
  refine mul_le_mul ?_ (pow_le_pow_of_le_one hρ0 hρ1 (by omega)) (by positivity)
    (by positivity)
  rw [Nat.choose_symm hmN]
  calc (N.choose m : ℝ) ≤ (N : ℝ) ^ m := by exact_mod_cast Nat.choose_le_pow N m
    _ ≤ (n : ℝ) ^ m := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hNn) m

/-- The patterns give the required successors. -/
lemma s150_EP_spec {V : Finset (Fin n)} (hV : V.Nonempty) {u v : Fin n} (hvV : v ∉ V)
    (hvu : v ≠ u) {x : Fin n × Fin n → Bool} {τ : Fin 3} (h : (s150EP V u τ v).Cyl x) :
    x (u, v) = true ∧
    (τ = 0 → v ∈ s055Z x V ∧ ∃ w ∈ V, x (w, v) = true) ∧
    (τ = 1 → v ∉ s055Z x V) ∧
    (τ = 2 → u ∉ V → v ∈ s055Z x V ∧ ∀ w ∈ V, x (w, v) = false) := by
  have hK : ∀ i ∈ (s150EP V u τ v).K, x i = (s150EP V u τ v).val i := h
  have huv : x (u, v) = true := by
    have := hK (u, v) (by simp [s150EP])
    rw [this]; simp [s150EP, hvu.symm]
  have hvw : ∀ w ∈ V, x (v, w) = decide (τ = 1) := fun w hw => by
    have := hK (v, w) (by simp [s150EP, hw])
    rw [this]; simp [s150EP]
  have hwv : τ ≠ 1 → ∀ w ∈ V, w ≠ u → x (w, v) = decide (τ = 0) := fun hτ w hw hwu => by
    have := hK (w, v) (by simp [s150EP, hτ, hw])
    rw [this]
    have hwv' : w ≠ v := fun e => hvV (e ▸ hw)
    simp [s150EP, hwv', hwu]
  refine ⟨huv, fun hτ => ?_, fun hτ => ?_, fun hτ huV => ?_⟩
  · subst hτ
    refine ⟨s055_mem_Z.2 fun w hw => by simpa using hvw w hw, ?_⟩
    obtain ⟨w, hw⟩ := hV
    by_cases hwu : w = u
    · exact ⟨w, hw, hwu ▸ huv⟩
    · exact ⟨w, hw, by simpa using hwv (by decide) w hw hwu⟩
  · subst hτ
    obtain ⟨w, hw⟩ := hV
    rw [s055_not_mem_Z]
    exact ⟨w, hw, by simpa using hvw w hw⟩
  · subst hτ
    refine ⟨s055_mem_Z.2 fun w hw => by simpa using hvw w hw, fun w hw => ?_⟩
    have hwu : w ≠ u := fun e => huV (e ▸ hw)
    simpa using hwv (by decide) w hw hwu

/-- **`Pr(¬ E_*) ≤ 3 n^{4+m} (1 - 2^{-7})^{n-4-m}`.** -/
theorem s150_pr_notEv_le (hn : 1 ≤ n) {m : ℕ} (hm : m + 4 ≤ n) :
    pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ s150Ev m x) ≤
      3 * (n : ℝ) ^ (4 + m) * (1 - (1 / 2 : ℝ) ^ 7) ^ (n - 4 - m) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set ρ := 1 - (1 / 2 : ℝ) ^ 7 with hρ
  set B : Finset (Fin n) → Fin n → Fin 3 → (Fin n × Fin n → Bool) → Prop :=
    fun V u τ x => ((univ \ (V ∪ {u})).filter fun v => (s150EP V u τ v).Cyl x).card ≤ m
  have hsub : ∀ x : Fin n × Fin n → Bool, ¬ s150Ev m x →
      ∃ V ∈ powersetCard 3 (univ : Finset (Fin n)), ∃ u ∈ (univ : Finset (Fin n)),
        ∃ τ ∈ (univ : Finset (Fin 3)), B V u τ x := by
    intro x hx
    simp only [s150Ev, not_forall, not_and_or, not_lt] at hx
    obtain ⟨V, hV, u, h⟩ := hx
    have hVne : V.Nonempty := by rw [← card_pos, hV]; norm_num
    have hW : ∀ v ∈ univ \ (V ∪ {u}), v ∉ V ∧ v ≠ u := fun v hv => by
      simp only [mem_sdiff, mem_univ, true_and, mem_union, mem_singleton, not_or] at hv
      exact hv
    refine ⟨V, mem_powersetCard.2 ⟨subset_univ _, hV⟩, u, mem_univ _, ?_⟩
    rcases h with h | h | h
    · refine ⟨0, mem_univ _, le_trans (card_le_card fun v hv => ?_) h⟩
      obtain ⟨hv1, hv2⟩ := mem_filter.1 hv
      obtain ⟨a, b, -, -⟩ := s150_EP_spec hVne (hW v hv1).1 (hW v hv1).2 hv2
      obtain ⟨b1, b2⟩ := b rfl
      exact mem_filter.2 ⟨b1, b2, a⟩
    · refine ⟨1, mem_univ _, le_trans (card_le_card fun v hv => ?_) h⟩
      obtain ⟨hv1, hv2⟩ := mem_filter.1 hv
      obtain ⟨a, -, b, -⟩ := s150_EP_spec hVne (hW v hv1).1 (hW v hv1).2 hv2
      exact mem_filter.2 ⟨mem_compl.2 (b rfl), a⟩
    · obtain ⟨huV, h⟩ := h
      refine ⟨2, mem_univ _, le_trans (card_le_card fun v hv => ?_) h⟩
      obtain ⟨hv1, hv2⟩ := mem_filter.1 hv
      obtain ⟨a, -, -, b⟩ := s150_EP_spec hVne (hW v hv1).1 (hW v hv1).2 hv2
      obtain ⟨b1, b2⟩ := b rfl huV
      exact mem_filter.2 ⟨b1, b2, a⟩
  calc pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ s150Ev m x)
      ≤ ∑ V ∈ powersetCard 3 (univ : Finset (Fin n)), ∑ u : Fin n, ∑ τ : Fin 3,
          pr (1 / 2) (B V u τ) := by
        refine (pr_mono hp hp1 hsub).trans ?_
        refine (pr_exists_le hp hp1 _ _).trans (Finset.sum_le_sum fun V _ => ?_)
        refine (pr_exists_le hp hp1 _ _).trans (Finset.sum_le_sum fun u _ => ?_)
        exact pr_exists_le hp hp1 _ _
    _ ≤ ∑ _V ∈ powersetCard 3 (univ : Finset (Fin n)), ∑ _u : Fin n, ∑ _τ : Fin 3,
          (n : ℝ) ^ m * ρ ^ (n - 4 - m) :=
        Finset.sum_le_sum fun V hV => Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun τ _ =>
          s150_one hn (mem_powersetCard.1 hV).2 u τ hm
    _ = (n.choose 3 : ℝ) * (n * (3 * ((n : ℝ) ^ m * ρ ^ (n - 4 - m)))) := by
        simp [card_powersetCard]
    _ ≤ (n : ℝ) ^ 3 * (n * (3 * ((n : ℝ) ^ m * ρ ^ (n - 4 - m)))) := by
        gcongr; exact_mod_cast Nat.choose_le_pow n 3
    _ = _ := by ring

/-! ## The frames and the partition -/

/-- The absent arrows among the roles `h, z, s, c, y = 0, …, 4`. -/
def s150Abs (σ ℓ : Bool) : List (Fin 5 × Fin 5) :=
  [(2, 2), (3, 2), (4, 2), (0, 4), (1, 4), (4, 1)] ++ (if ℓ then [] else [(4, 4)]) ++
    (if σ then [(2, 1)] else [])

/-- **The hypotheses**: the frame of Theorem 150, its point `a` in role `inv a`. -/
structure S150Hyp (σ ℓ : Bool) (inv : Fin 5 → Fin 5)
    (RF : Option (Fin 5) → Option (Fin 5) → Prop) : Prop where
  cen_out : ∀ a, RF none a
  cen_in : ∀ a, RF a none
  inv_inj : Function.Injective inv
  arr : ∀ a b : Fin 5, RF (some a) (some b) ↔ (inv a, inv b) ∉ s150Abs σ ℓ

lemma s150_f14 : ∀ σ ℓ : Bool,
    (2 : Fin 5) ∈ s150ReqIn σ ℓ 0 ∧ (2 : Fin 5) ∈ s150ReqIn σ ℓ 1 ∧
    (1 : Fin 5) ∈ s150ReqIn σ ℓ 0 ∧ (1 : Fin 5) ∈ s150ReqIn σ ℓ 1 ∧
    (1 : Fin 5) ∈ s150ReqIn σ ℓ 2 ∧ (1 : Fin 5) ∈ s150ReqIn σ ℓ 3 ∧
    (0 : Fin 5) ∈ s150ReqIn σ ℓ 3 ∧ (0 : Fin 5) ∈ s150ReqOut σ ∧ (1 : Fin 5) ∈ s150ReqOut σ ∧
    (ℓ = true → (2 : Fin 5) ∈ s150ReqIn σ ℓ 2) ∧
    (σ = true → (3 : Fin 5) ∈ s150ReqIn σ ℓ 1 ∧ (3 : Fin 5) ∈ s150ReqIn σ ℓ 3 ∧
      (3 : Fin 5) ∈ s150ReqOut σ) := by decide

lemma s150_f15 : ∀ ℓ : Bool, ((0, 0) : Fin 4 × Fin 4) ∈ s150Forb ℓ ∧
    ((1, 0) : Fin 4 × Fin 4) ∈ s150Forb ℓ ∧ ((2, 0) : Fin 4 × Fin 4) ∈ s150Forb ℓ ∧
    ((0, 3) : Fin 4 × Fin 4) ∈ s150Forb ℓ ∧ ((3, 2) : Fin 4 × Fin 4) ∈ s150Forb ℓ ∧
    ((2, 3) : Fin 4 × Fin 4) ∈ s150Forb ℓ ∧
    (ℓ = false → ((2, 2) : Fin 4 × Fin 4) ∈ s150Forb ℓ) := by decide

lemma s150_abs_cases : ∀ (σ ℓ : Bool) (a b : Fin 5), (a, b) ∈ s150Abs σ ℓ →
    (a, b) = (2, 2) ∨ (a, b) = (3, 2) ∨ (a, b) = (4, 2) ∨ (a, b) = (0, 4) ∨
      (a, b) = (1, 4) ∨ (a, b) = (4, 1) ∨ (ℓ = false ∧ (a, b) = (4, 4)) ∨
      (σ = true ∧ (a, b) = (2, 1)) := by
  intro σ ℓ a b h
  cases σ <;> cases ℓ <;> simp [s150Abs] at h <;> simp [h]

lemma s150_f16 (σ ℓ : Bool) : (2, 2) ∈ s150Abs σ ℓ ∧ (3, 2) ∈ s150Abs σ ℓ ∧
    (4, 2) ∈ s150Abs σ ℓ ∧ (0, 4) ∈ s150Abs σ ℓ ∧ (1, 4) ∈ s150Abs σ ℓ ∧
    (4, 1) ∈ s150Abs σ ℓ ∧ (ℓ = false → (4, 4) ∈ s150Abs σ ℓ) ∧
    (σ = true → (2, 1) ∈ s150Abs σ ℓ) := by
  cases σ <;> cases ℓ <;> simp [s150Abs]

/-- **A good configuration gives a partition** (Lemma 38). -/
theorem s150_map {σ ℓ : Bool} {inv : Fin 5 → Fin 5}
    {RF : Option (Fin 5) → Option (Fin 5) → Prop} (H : S150Hyp σ ℓ inv RF) {k c e m : ℕ}
    (hk : 1 ≤ k) (hc : 1 ≤ c) (he : σ = true → 1 ≤ e) (he0 : σ = false → e = 0)
    (hm : k + c + 3 + e ≤ m) {x : Fin n × Fin n → Bool} {ω : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s150S k c e)) (hG : s150Good σ ℓ ω x) (hE : s150Ev m x) :
    Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RF := by
  classical
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := s150_f14 σ ℓ
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := s150_f15 ℓ
  obtain ⟨b22, b32, b42, b04, b14, b41, b44, b21⟩ := s150_f16 σ ℓ
  have c0 : (ω 0).card = k := s150_card hω 0
  have c1 : (ω 1).card = c := s150_card hω 1
  have c2 : (ω 2).card = 3 := s150_card hω 2
  have c3 : (ω 3).card = e := s150_card hω 3
  have hdis : ∀ a b : Fin 4, a ≠ b → Disjoint (ω a) (ω b) := (s062_mem_cfg.1 hω).2
  set S := ω 0 with hS
  set C := ω 1 with hC
  set V := ω 2 with hV
  set Q := ω 3 with hQ
  set Z := s055Z x V with hZ
  set T := S ∪ C ∪ V with hT
  set Qs := (Z \ T).filter fun u => ∀ w ∈ V, x (w, u) = false with hQs
  set Pz := if σ then Q else Qs with hPz
  set Ph := Z \ (V ∪ Q ∪ Pz) with hPh
  have sU : ∀ a, ω a ⊆ s062U ω := s062_sub_U ω
  have hmA : ∀ {p q : Fin 4}, (p, q) ∈ s150Forb ℓ → ∀ {u v}, u ∈ ω p → v ∈ ω q →
      x (u, v) = false := fun hp _ _ hu hv => hG.1 _ (s150_mem_A hp hu hv)
  have hQe : σ = false → Q = ∅ := fun h => card_eq_zero.1 (by rw [c3, he0 h])
  have hPhZ : ∀ u ∈ Ph, u ∈ Z := fun u hu => (mem_sdiff.1 hu).1
  have hPzZ : ∀ u ∈ Pz, u ∈ Z ∧ ∀ w ∈ V, x (w, u) = false := by
    intro u hu
    cases σ
    · simp only [hPz, Bool.false_eq_true, ↓reduceIte, hQs, mem_filter, mem_sdiff] at hu
      exact ⟨hu.1.1, hu.2⟩
    · simp only [hPz, ↓reduceIte] at hu
      exact ⟨s055_mem_Z.2 fun w hw => hmA g5 hu hw, fun w hw => hmA g6 hw hu⟩
  have hSCnZ : ∀ u, u ∈ S ∨ u ∈ C → u ∉ Z := fun u hu => by
    rw [s055_not_mem_Z]
    rcases hu with h | h
    · obtain ⟨v, hv, hx⟩ := s150_hit_in hω hG h f1; exact ⟨v, hv, hx⟩
    · obtain ⟨v, hv, hx⟩ := s150_hit_in hω hG h f2; exact ⟨v, hv, hx⟩
  have hPzT : ∀ u ∈ Pz, u ∉ S ∧ u ∉ C ∧ u ∉ V := by
    intro u hu
    cases σ
    · simp only [hPz, Bool.false_eq_true, ↓reduceIte, hQs, mem_filter, mem_sdiff, hT,
        mem_union, not_or] at hu
      exact ⟨hu.1.2.1.1, hu.1.2.1.2, hu.1.2.2⟩
    · simp only [hPz, ↓reduceIte] at hu
      exact ⟨s150_disj hω (by decide) hu, s150_disj hω (by decide) hu,
        s150_disj hω (by decide) hu⟩
  -- the clusters by role
  set X : Fin 5 → Finset (Fin n) := ![Ph, Pz, S, C, V] with hXdef
  have dPhPz : Disjoint Ph Pz := Finset.disjoint_left.2 fun u h1 h2 =>
    (mem_sdiff.1 h1).2 (mem_union_right _ h2)
  have dPhV : Disjoint Ph V := Finset.disjoint_left.2 fun u h1 h2 =>
    (mem_sdiff.1 h1).2 (mem_union_left _ (mem_union_left _ h2))
  have dPhS : Disjoint Ph S := Finset.disjoint_left.2 fun u h1 h2 =>
    hSCnZ u (Or.inl h2) (hPhZ u h1)
  have dPhC : Disjoint Ph C := Finset.disjoint_left.2 fun u h1 h2 =>
    hSCnZ u (Or.inr h2) (hPhZ u h1)
  have dPzS : Disjoint Pz S := Finset.disjoint_left.2 fun u h1 h2 => (hPzT u h1).1 h2
  have dPzC : Disjoint Pz C := Finset.disjoint_left.2 fun u h1 h2 => (hPzT u h1).2.1 h2
  have dPzV : Disjoint Pz V := Finset.disjoint_left.2 fun u h1 h2 => (hPzT u h1).2.2 h2
  have hXd : ∀ i j, i ≠ j → Disjoint (X i) (X j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;>
      simp only [hXdef, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val] <;>
      first
      | exact dPhPz | exact dPhPz.symm | exact dPhV | exact dPhV.symm | exact dPhS
      | exact dPhS.symm | exact dPhC | exact dPhC.symm | exact dPzS | exact dPzS.symm
      | exact dPzC | exact dPzC.symm | exact dPzV | exact dPzV.symm
      | exact hdis _ _ (by decide)
  set X' : Fin 5 → Finset (Fin n) := fun b => X (inv b) with hX'
  have hX'd : ∀ i j, i ≠ j → Disjoint (X' i) (X' j) := fun i j h =>
    hXd _ _ fun h' => h (H.inv_inj h')
  have hmem : ∀ u (i : Fin 5), s059toF X' u = some i ↔ u ∈ X' i := fun u i =>
    s059toF_eq_some hX'd u i
  -- sizes
  have hall : (S ∪ C ∪ V ∪ Q).card ≤ m := by
    have h1 := card_union_le (S ∪ C ∪ V) Q
    have h2 := card_union_le (S ∪ C) V
    have h3 := card_union_le S C
    omega
  have hVQ : (V ∪ Q).card ≤ m := (card_union_le _ _).trans (by omega)
  have hTm : T.card ≤ m := by
    rw [hT]
    have h2 := card_union_le (S ∪ C) V
    have h3 := card_union_le S C
    omega
  -- every point has a successor in `P_h`
  have succPh : ∀ u, s055Sees x u Ph := by
    intro u
    have h1 := (hE V c2 u).1
    rw [← hZ] at h1
    by_contra hno
    have hsub : (Z.filter fun v => (∃ w ∈ V, x (w, v) = true) ∧ x (u, v) = true) ⊆ V ∪ Q := by
      intro v hv
      obtain ⟨hvZ, ⟨w, hw, hwv⟩, hx⟩ := mem_filter.1 hv
      by_contra hvVQ
      have hvPz : v ∉ Pz := fun h => by
        rw [(hPzZ v h).2 w hw] at hwv; exact Bool.false_ne_true hwv
      exact hno ⟨v, mem_sdiff.2 ⟨hvZ, by
        simp only [mem_union, not_or] at hvVQ ⊢; exact ⟨hvVQ, hvPz⟩⟩, hx⟩
    have := card_le_card hsub
    omega
  -- the rest
  have hrest : ∀ v, v ∉ Z → v ∉ S ∪ C ∪ V ∪ Q → ∀ i, v ∉ X i := by
    intro v hvZ hv i hvi
    simp only [mem_union, not_or] at hv
    fin_cases i
    · exact hvZ (hPhZ v hvi)
    · exact hvZ (hPzZ v hvi).1
    · exact hv.1.1.1 hvi
    · exact hv.1.1.2 hvi
    · exact hv.1.2 hvi
  have succA : ∀ u, ∃ v, (∀ i, v ∉ X i) ∧ x (u, v) = true := by
    intro u
    have h2 := (hE V c2 u).2.1
    rw [← hZ] at h2
    by_contra hno
    push Not at hno
    have hsub : (Zᶜ.filter fun v => x (u, v) = true) ⊆ S ∪ C ∪ V ∪ Q := by
      intro v hv
      rw [Finset.mem_filter, Finset.mem_compl] at hv
      by_contra hvSCQ
      exact hno v (hrest v hv.1 hvSCQ) hv.2
    have := card_le_card hsub
    omega
  have hA' : ∀ v, (∀ i, v ∉ X i) → ∀ i, v ∉ X' i := fun v h i => h _
  -- a successor in `P_z` (for `¬σ`, from outside `V`)
  have succQs : ∀ u, u ∉ V → s055Sees x u Qs := by
    intro u hu
    have h3 := (hE V c2 u).2.2 hu
    rw [← hZ] at h3
    by_contra hno
    have hsub : (Z.filter fun v => (∀ w ∈ V, x (w, v) = false) ∧ x (u, v) = true) ⊆ T := by
      intro v hv
      obtain ⟨hvZ, hV', hx⟩ := mem_filter.1 hv
      by_contra hvT
      exact hno ⟨v, mem_filter.2 ⟨mem_sdiff.2 ⟨hvZ, hvT⟩, hV'⟩, hx⟩
    have := card_le_card hsub
    omega
  -- nonempty clusters
  have hS0 : S.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨s0, hs0⟩ := hS0
  have hne : ∀ i, (X i).Nonempty := by
    intro i
    fin_cases i
    · obtain ⟨w, hw, -⟩ := succPh s0; exact ⟨w, hw⟩
    · show Pz.Nonempty
      cases σ
      · obtain ⟨w, hw, -⟩ := succQs s0 (s150_disj hω (by decide) hs0)
        exact ⟨w, by simpa [hPz] using hw⟩
      · simp only [hPz, ↓reduceIte]; rw [← Finset.card_pos]; have := he rfl; omega
    · exact ⟨s0, hs0⟩
    · change C.Nonempty; rw [← Finset.card_pos]; omega
    · change V.Nonempty; rw [← Finset.card_pos]; omega
  -- the forbidden arrows are absent
  have hno : ∀ a b : Fin 5, (a, b) ∈ s150Abs σ ℓ → ∀ u ∈ X a, ∀ v ∈ X b, x (u, v) = false := by
    intro a b hab u hu v hv
    have hab' := s150_abs_cases σ ℓ a b hab
    rcases hab' with h | h | h | h | h | h | ⟨hl, h⟩ | ⟨hσ, h⟩ <;>
      simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
    · exact hmA g1 hu hv
    · exact hmA g2 hu hv
    · exact hmA g3 hu hv
    · exact s055_mem_Z.1 (hPhZ u hu) v hv
    · exact s055_mem_Z.1 (hPzZ u hu).1 v hv
    · exact (hPzZ v hv).2 u hu
    · exact hmA (g7 hl) hu hv
    · subst hσ
      have hv' : v ∈ Q := by simpa [hXdef, hPz] using hv
      exact hmA g4 hu hv'
  -- the required arrows are present
  have hyes : ∀ u (j : Fin 5), (∀ a : Fin 5, u ∈ X a → (a, j) ∉ s150Abs σ ℓ) →
      s055Sees x u (X j) := by
    intro u j hj
    have nA : ∀ a, (a, j) ∈ s150Abs σ ℓ → u ∉ X a := fun a h hu => hj a hu h
    have out : u ∉ s062U ω → ∀ r ∈ s150ReqOut σ, r ≠ 4 → s055Sees x u (ω (s150Tg r)) := by
      intro hu r hr h4
      obtain ⟨⟨p, q⟩, hi, hx⟩ := s150_hit_out (ℓ := ℓ) hG hu hr
      simp only [s150H, h4, ↓reduceIte, mem_product, mem_singleton] at hi
      obtain ⟨rfl, hq⟩ := hi
      exact ⟨q, hq, hx⟩
    have inn : ∀ {a : Fin 4} {r : Fin 5}, u ∈ ω a → r ∈ s150ReqIn σ ℓ a →
        s055Sees x u (ω (s150Tg r)) := fun hu hr => s150_hit_in hω hG hu hr
    have hUc : u ∉ s062U ω ↔ u ∉ S ∧ u ∉ C ∧ u ∉ V ∧ u ∉ Q := by
      constructor
      · intro h; exact ⟨fun h' => h (sU 0 h'), fun h' => h (sU 1 h'), fun h' => h (sU 2 h'),
          fun h' => h (sU 3 h')⟩
      · rintro ⟨h0, h1, h2, h3⟩; exact s150_out_of h0 h1 h2 h3
    fin_cases j
    · exact succPh u
    · -- `P_z`
      have hV' : u ∉ V := nA 4 b41
      cases σ
      · simpa [hXdef, hPz] using succQs u hV'
      · have hS' : u ∉ S := nA 2 (b21 rfl)
        show s055Sees x u Pz
        simp only [hPz, ↓reduceIte]
        obtain ⟨h3C, h3Q, h3O⟩ := f11 rfl
        by_cases huC : u ∈ C
        · exact inn huC h3C
        by_cases huQ : u ∈ Q
        · exact inn huQ h3Q
        exact out (hUc.2 ⟨hS', huC, hV', huQ⟩) 3 h3O (by decide)
    · -- `S`
      have hS' : u ∉ S := nA 2 b22
      have hC' : u ∉ C := nA 3 b32
      have hV' : u ∉ V := nA 4 b42
      by_cases huQ : u ∈ Q
      · exact inn huQ f7
      exact out (hUc.2 ⟨hS', hC', hV', huQ⟩) 0 f8 (by decide)
    · -- `C`
      by_cases huS : u ∈ S
      · exact inn huS f3
      by_cases huC : u ∈ C
      · exact inn huC f4
      by_cases huV : u ∈ V
      · exact inn huV f5
      by_cases huQ : u ∈ Q
      · exact inn huQ f6
      exact out (hUc.2 ⟨huS, huC, huV, huQ⟩) 1 f9 (by decide)
    · -- `V`
      have hPh' : u ∉ Ph := nA 0 b04
      have hPz' : u ∉ Pz := nA 1 b14
      by_cases huS : u ∈ S
      · exact inn huS f1
      by_cases huC : u ∈ C
      · exact inn huC f2
      by_cases huV : u ∈ V
      · cases ℓ
        · exact absurd huV (nA 4 (b44 rfl))
        · exact inn huV (f10 rfl)
      have huQ : u ∉ Q := by
        cases σ
        · rw [hQe rfl]; exact Finset.notMem_empty u
        · intro h; exact hPz' (by simpa [hPz] using h)
      rw [← s055_not_mem_Z]
      intro hZu
      by_cases hP : u ∈ Pz
      · exact hPz' hP
      · exact hPh' (mem_sdiff.2 ⟨hZu, by simp only [mem_union, not_or]; exact ⟨⟨huV, huQ⟩, hP⟩⟩)
  have habs : ∀ a b : Fin 5, ¬ RF (some a) (some b) ↔ (inv a, inv b) ∈ s150Abs σ ℓ :=
    fun a b => by rw [H.arr, not_not]
  obtain ⟨v0, hv0, -⟩ := succA s0
  refine s059_mapsOnto_toF RF x X' hX'd (fun i => hne _) ⟨v0, hA' v0 hv0⟩ ?_ ?_
  · intro u v hno'
    rcases hu : s059toF X' u with _ | a
    · rw [hu] at hno'; exact absurd (H.cen_out _) hno'
    rcases hv : s059toF X' v with _ | b
    · rw [hv] at hno'; exact absurd (H.cen_in _) hno'
    rw [hu, hv, habs] at hno'
    exact hno _ _ hno' u ((hmem u a).1 hu) v ((hmem v b).1 hv)
  · intro u t ht
    rcases t with _ | j
    · obtain ⟨v, hv, hx⟩ := succA u
      exact ⟨v, s059toF_none (hA' v hv), hx⟩
    have hj : ∀ a : Fin 5, u ∈ X a → (a, inv j) ∉ s150Abs σ ℓ := by
      intro a hua haj
      obtain ⟨b, hb⟩ : ∃ b, inv b = a := Finite.surjective_of_injective H.inv_inj a
      have hub : s059toF X' u = some b := (hmem u b).2 (by simp only [hX', hb]; exact hua)
      rw [hub, ← not_not (a := RF (some b) (some j)), habs, hb] at ht
      exact ht haj
    obtain ⟨w, hw, hx⟩ := hyes u (inv j) hj
    exact ⟨w, (hmem w j).2 hw, hx⟩

end Modal.Random
