import Maths.Random.S231SigmaMaps
import Maths.Random.S231Lim
import Maths.Random.S238SigmaLim

/-!
# S231σ, part 7: the good event of a configuration and its probability

Source: the monograph, chapter 14, proof of Theorem 14.40(b) (`\stno{231}`).

For a configuration `ω` of Theorem 231 (`ω 0 = D \ {d*}`, `ω 1 = E⁻`, `ω 2 = {d*}`,
`ω 3 = {o*}`; `s231_spec f ω` the event `F_ω` with the arrow `d* → o*` for `f = true` (`τ₂''`)
and `o* → d*` for `f = false` (`τ₂'`)), the point `r̂` is `rr = d*` for `f = true` and `o*` for
`f = false`.

* `s231sg_Good f h₀ h₁ s₀ s₁ t_b ω x`: the prescriptions of `F_ω`, every point outside `U` is a
  `K`-point or hits `D \ {d*}` and `E⁻` (`Core`), the classes are good (`ConcF`) and N2, N3, N4
  hold (`GoodF`);
* `s231sg_Good_holds`: the good event implies `F_ω`;
* `s231sg_Good_maps`: with `|D \ {d*}| = k - 1`, `|E⁻| = k + l`, `h₀ = ⌊17k/10⌋`,
  `h₁ = ⌊23k/10⌋`, `s₀ = k - 18`, `t_b = k/48` and `60 l + 1000 ≤ k`, **on the good event the
  frame maps onto `s231sg_RF f fy (s231sg_bookS σ)` for some `σ`** (every `fy` for `f = true`,
  `fy = false` for `f = false`; `s231sg_maps` with `lo = ⌊k/3⌋`, `hi = ⌊2k/3⌋`);
* `s231sg_pr_good`: `P(Good ω) ≥ P(Pre) ρ^{|T|} (1 - δ)`, `δ` the bound of `s231sg_shape_fail`;
* `s231sg_W`, `s231sg_pz`, `s231sg_ex_W_ge`: the count of good configurations, Paley–Zygmund
  with the second moment of `Y` (`s231_pz`), and its first moment.
-/

namespace Modal.S231

open Finset Real Modal.Random Modal.S045 Modal.GenSM Modal.S229B Modal.S235 Modal.S230
  Modal.S234 Modal.S238

local notation "Dep" => Modal.Random.DependsOn

variable {n : ℕ}

/-- The point `r̂`. -/
def s231sg_rr (f : Bool) (o d : Fin n) : Fin n := if f then d else o

/-- The good event of a configuration with `ω 2 = {d}`, `ω 3 = {o}`. -/
def s231sg_GoodR (f : Bool) (h0 h1 s0 s1 : ℕ) (tb : ℝ) (ω : Fin 4 → Finset (Fin n))
    (o d : Fin n) (x : s234_St n) : Prop :=
  s231sg_Core (ω 0) (ω 1) o d (s231_spec f ω).Pre x ∧
  s231sg_ConcF (ω 0) (ω 1) o d (s231sg_rr f o d) tb h0 h1 s0 s1
    (s231sg_KS (ω 0) (ω 1) o d x) x ∧
  s231sg_GoodF (ω 0) (ω 1) o d (s231sg_rr f o d) s0 (s231sg_KS (ω 0) (ω 1) o d x) x

/-- The good event of a configuration. -/
def s231sg_Good (f : Bool) (h0 h1 s0 s1 : ℕ) (tb : ℝ) (ω : Fin 4 → Finset (Fin n))
    (x : s234_St n) : Prop :=
  ∃ o d, ω 2 = {d} ∧ ω 3 = {o} ∧ s231sg_GoodR f h0 h1 s0 s1 tb ω o d x

/-! ## The configuration -/

section cfg

variable {k m : ℕ} {ω : Fin 4 → Finset (Fin n)} {o d : Fin n}
  (hω : ω ∈ s062Cfg n (s235_sz k m)) (h2 : ω 2 = {d}) (h3 : ω 3 = {o})
include hω h2 h3

lemma s231sg_cfg_cf : s231sg_Cf (ω 0) (ω 1) o d := by
  have hd : d ∈ ω 2 := by rw [h2]; exact mem_singleton_self _
  have ho : o ∈ ω 3 := by rw [h3]; exact mem_singleton_self _
  have dj : ∀ {a b : Fin 4} {u : Fin n}, a ≠ b → u ∈ ω a → u ∉ ω b := fun h hu =>
    Finset.disjoint_left.1 (s235_disj hω h) hu
  exact ⟨fun h => dj (by decide : (3 : Fin 4) ≠ 2) ho (h ▸ hd),
    dj (by decide : (3 : Fin 4) ≠ 0) ho, dj (by decide : (3 : Fin 4) ≠ 1) ho,
    dj (by decide : (2 : Fin 4) ≠ 0) hd, dj (by decide : (2 : Fin 4) ≠ 1) hd,
    s235_disj hω (by decide)⟩

omit hω in
lemma s231sg_cfg_Q : s231sg_Q (ω 0) (ω 1) o d = s062U ω := by
  ext u
  rw [s231sg_mem_Q, s062_mem_U]
  constructor
  · rintro (rfl | rfl | h | h)
    · exact ⟨3, by rw [h3]; exact mem_singleton_self _⟩
    · exact ⟨2, by rw [h2]; exact mem_singleton_self _⟩
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  · rintro ⟨a, ha⟩
    fin_cases a
    · exact Or.inr (Or.inr (Or.inl ha))
    · exact Or.inr (Or.inr (Or.inr ha))
    · have h : u ∈ ω 2 := ha
      rw [h2, mem_singleton] at h; exact Or.inr (Or.inl h)
    · have h : u ∈ ω 3 := ha
      rw [h3, mem_singleton] at h; exact Or.inl h

lemma s231sg_cfg_T (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (s231sg_T (ω 0) (ω 1) o d).card = n - (k + m) := by
  unfold s231sg_T
  rw [s231sg_cfg_Q h2 h3, card_compl, Fintype.card_fin, s235_card_U hω hk hm]

omit hω h2 h3 in
lemma s231sg_cfg_neg {f : Bool} {c : Fin n × Fin n}
    (hc : c ∈ (s231_spec f ω).Pos ∪ (s231_spec f ω).Neg) : c ∈ s235_Neg ω := by
  rcases mem_union.1 hc with h | h
  · exact s231_arr_sub f ω h
  · exact (mem_sdiff.1 h).1

omit hω in
lemma s231sg_mem_Neg {c : Fin n × Fin n} : c ∈ s235_Neg ω ↔
    (c.1 ∈ s062U ω ∧ (c.2 ∈ ω 0 ∨ c.2 = d)) ∨ ((c.1 = d ∨ c.1 = o) ∧ (c.2 ∈ ω 1 ∨ c.2 = o)) := by
  unfold s235_Neg s235_D s235_E
  simp only [mem_union, mem_product, h2, h3, mem_singleton]

lemma s231sg_cfg_aok (f : Bool) :
    s231sg_AOk (ω 0) (ω 1) o d ↑((s231_spec f ω).Pos ∪ (s231_spec f ω).Neg) := by
  have hc := s231sg_cfg_cf hω h2 h3
  refine ⟨fun c hc' => ?_, fun c hc' => ?_, fun c hc' => ?_⟩
  · rw [s231sg_cfg_Q h2 h3]
    exact mem_coe.2 (s235_neg_sub ω (s231sg_cfg_neg (mem_coe.1 hc')))
  · rintro ⟨h1, h2'⟩
    rcases (s231sg_mem_Neg h2 h3).1 (s231sg_cfg_neg (mem_coe.1 hc')) with
      ⟨-, h | h⟩ | ⟨h | h, -⟩
    · exact hc.hoD (h2' ▸ h)
    · exact hc.hod (h2'.symm.trans h)
    · rw [h] at h1; rcases mem_union.1 h1 with h1 | h1
      · exact hc.hdD h1
      · exact hc.hdE h1
    · rw [h] at h1; rcases mem_union.1 h1 with h1 | h1
      · exact hc.hoD h1
      · exact hc.hoE h1
  · rintro ⟨h1, h2'⟩
    rcases (s231sg_mem_Neg h2 h3).1 (s231sg_cfg_neg (mem_coe.1 hc')) with
      ⟨-, h | h⟩ | ⟨h | h, -⟩
    · exact Finset.disjoint_left.1 hc.hDE h h2'
    · exact hc.hdE (h ▸ h2')
    · rw [h] at h1; rcases mem_union.1 h1 with h1 | h1
      · exact hc.hdD h1
      · exact hc.hdE h1
    · rw [h] at h1; rcases mem_union.1 h1 with h1 | h1
      · exact hc.hoD h1
      · exact hc.hoE h1

/-- The prescriptions of `F_ω` in the form of `s231sg_maps`. -/
lemma s231sg_cfg_pre {f : Bool} {x : s234_St n} (hP : (s231_spec f ω).Pre x) :
    (∀ u ∈ s231sg_Q (ω 0) (ω 1) o d, ∀ w ∈ insert d (ω 0),
      ¬ (f = false ∧ u = o ∧ w = d) → x (u, w) = false) ∧
    (∀ u, (u = o ∨ u = d) → ∀ w ∈ insert o (ω 1), ¬ (f = true ∧ u = d ∧ w = o) →
      x (u, w) = false) ∧
    (f = true → x (d, o) = true) ∧ (f = false → x (o, d) = true) := by
  have hc := s231sg_cfg_cf hω h2 h3
  have hd : d ∈ ω 2 := by rw [h2]; exact mem_singleton_self _
  have ho : o ∈ ω 3 := by rw [h3]; exact mem_singleton_self _
  have harr : ∀ {a b : Fin n}, (a, b) ∈ s231_arr f ω ↔
      (f = true ∧ a = d ∧ b = o) ∨ (f = false ∧ a = o ∧ b = d) := by
    intro a b
    rw [s231_mem_arr, h2, h3, mem_singleton, mem_singleton, mem_singleton, mem_singleton]
  have hneg : ∀ {a b : Fin n}, (a, b) ∈ s235_Neg ω → (a, b) ∉ s231_arr f ω →
      x (a, b) = false := fun h1 h2 => hP.2 _ (mem_sdiff.2 ⟨h1, h2⟩)
  refine ⟨fun u hu w hw hno => hneg ?_ ?_, fun u hu w hw hno => hneg ?_ ?_,
    fun hf => hP.1 _ (harr.2 (Or.inl ⟨hf, rfl, rfl⟩)),
    fun hf => hP.1 _ (harr.2 (Or.inr ⟨hf, rfl, rfl⟩))⟩
  · rw [s231sg_mem_Neg h2 h3]
    refine Or.inl ⟨by rw [← s231sg_cfg_Q h2 h3]; exact hu, ?_⟩
    rcases mem_insert.1 hw with h | h
    · exact Or.inr h
    · exact Or.inl h
  · rw [harr]
    rintro (⟨-, -, rfl⟩ | ⟨hf, hu', hw'⟩)
    · rcases mem_insert.1 hw with h | h
      · exact hc.hod h
      · exact hc.hoD h
    · exact hno ⟨hf, hu', hw'⟩
  · rw [s231sg_mem_Neg h2 h3]
    refine Or.inr ⟨by tauto, ?_⟩
    rcases mem_insert.1 hw with h | h
    · exact Or.inr h
    · exact Or.inl h
  · rw [harr]
    rintro (⟨hf, hu', hw'⟩ | ⟨-, -, rfl⟩)
    · exact hno ⟨hf, hu', hw'⟩
    · rcases mem_insert.1 hw with h | h
      · exact hc.hod h.symm
      · exact hc.hdE h

end cfg

/-! ## The good event implies `F_ω` and gives the map -/

section good

variable {k m h0 h1 s0 s1 : ℕ} {tb : ℝ} {ω : Fin 4 → Finset (Fin n)} {f : Bool}

/-- **The good event implies `F_ω`.** -/
lemma s231sg_Good_holds {x : s234_St n}
    (h : s231sg_Good f h0 h1 s0 s1 tb ω x) : (s231_spec f ω).Holds x := by
  obtain ⟨o, d, h2, h3, ⟨hP, hrow⟩, -, -⟩ := h
  rw [s231_holds_iff]
  refine ⟨hP, fun v hv ρ _ => ?_⟩
  have hvU : v ∉ s062U ω := (mem_sdiff.1 hv).2
  have hmem : ∀ d', d' ∈ s235_D ω → x (v, d') = true → ∃ i ∈ ((s231_spec f ω).req ρ).H v,
      x i = true := fun d' hd hx => ⟨(v, d'), by
    change (v, d') ∈ ({v} : Finset (Fin n)) ×ˢ s235_D ω
    exact mem_product.2 ⟨mem_singleton_self _, hd⟩, hx⟩
  have hvT : v ∈ s231sg_T (ω 0) (ω 1) o d := by
    rw [s231sg_mem_T, s231sg_cfg_Q h2 h3]; exact hvU
  rcases hrow v hvT with hK | hG
  · exact hmem d (s235_mem_D.2 (Or.inr (by rw [h2]; exact mem_singleton_self _))) hK.1
  · obtain ⟨d', hd, hx⟩ := hG.1
    exact hmem d' (s235_mem_D.2 (Or.inl hd)) hx

/-- From (Bal) to the bounds `⌊k/3⌋ ≤ X ≤ ⌊2k/3⌋`. -/
lemma s231sg_dev {X k : ℕ} {c : ℝ} (h : |(X : ℝ) - c| < (k : ℝ) / 48)
    (h1 : (k : ℝ) / 3 ≤ c - k / 48) (h2 : c + k / 48 ≤ 2 * (k : ℝ) / 3) :
    k / 3 ≤ X ∧ X ≤ 2 * k / 3 := by
  obtain ⟨a1, a2⟩ := abs_lt.1 h
  have b1 : (k : ℝ) ≤ 3 * X := by linarith
  have b2 : 3 * (X : ℝ) ≤ 2 * k := by linarith
  have c1 : k ≤ 3 * X := by exact_mod_cast b1
  have c2 : 3 * X ≤ 2 * k := by exact_mod_cast b2
  omega

/-- **On the good event the frame maps onto the book's frame for some sign pattern.** -/
theorem s231sg_Good_maps {l : ℕ} (hω : ω ∈ s062Cfg n (s235_sz k (k + l + 1)))
    (hkl : 60 * l + 1000 ≤ k) {fy : Bool} (hfy : f = false → fy = false) {x : s234_St n}
    (h : s231sg_Good f (17 * k / 10) (23 * k / 10) (k - 18) s1 ((k : ℝ) / 48) ω x) :
    ∃ σ : s231sg_Tri → Bool,
      MapsOnto (fun u v : Fin n => x (u, v) = true) (s231sg_RF f fy (s231sg_bookS σ)) := by
  obtain ⟨o, d, h2, h3, ⟨hP, hrow⟩, ⟨⟨hBD, hBE, hBK⟩, -, hK0, hK1⟩, hG⟩ := h
  have hc := s231sg_cfg_cf hω h2 h3
  obtain ⟨hA1, hA2, hA3, hA4⟩ := s231sg_cfg_pre hω h2 h3 hP
  have hD := s235_card0 hω
  have hE : (ω 1).card = k + l := by rw [s235_card1 hω]; omega
  have hkR : (1000 : ℝ) ≤ k := by exact_mod_cast (by omega : 1000 ≤ k)
  have hlR : 60 * (l : ℝ) + 1000 ≤ k := by exact_mod_cast hkl
  have hDR : ((ω 0).card : ℝ) = k - 1 := by rw [hD]; push_cast [(by omega : 1 ≤ k)]; ring
  have hER : ((ω 1).card : ℝ) = k + l := by rw [hE]; push_cast; ring
  set Ks := s231sg_KS (ω 0) (ω 1) o d x with hKs
  have hK0R : ((17 * k / 10 : ℕ) : ℝ) ≤ Ks.card := by exact_mod_cast hK0
  have hK1R : (Ks.card : ℝ) ≤ ((23 * k / 10 : ℕ) : ℝ) := by exact_mod_cast hK1
  have h17 : (17 * (k : ℝ) - 9) / 10 ≤ ((17 * k / 10 : ℕ) : ℝ) := by
    have : 17 * k ≤ 10 * (17 * k / 10) + 9 := by omega
    have : (17 * (k : ℝ)) ≤ 10 * ((17 * k / 10 : ℕ) : ℝ) + 9 := by exact_mod_cast this
    linarith
  have h23 : ((23 * k / 10 : ℕ) : ℝ) ≤ 23 * (k : ℝ) / 10 := by
    have h := (Nat.cast_div_le : ((23 * k / 10 : ℕ) : ℝ) ≤ ((23 * k : ℕ) : ℝ) / ((10 : ℕ) : ℝ))
    push_cast at h; linarith
  refine ⟨_, s231sg_maps (fy := fy) (lo := k / 3) (hi := 2 * k / 3) hfy hc
    (by unfold s231sg_rr; rfl) hA1 hA2 hA3 hA4 hrow (fun i => s231sg_dev (hBD i) ?_ ?_)
    (fun i => s231sg_dev (hBE i) ?_ ?_) (fun p => s231sg_dev (hBK p) ?_ ?_) (by omega)
    (by omega) (by omega) (by rw [hD]; omega) hG⟩
  · rw [hDR]; linarith
  · rw [hDR]; linarith
  · rw [hER]; linarith
  · rw [hER]; linarith
  · linarith
  · linarith

end good

/-! ## The probability of the good event -/

/-- The bound for the failure of the shape conditions. -/
noncomputable def s231sg_delta (n k m w h1 s0 s1 : ℕ) (s ε tb : ℝ) : ℝ :=
  ((n - (k + m) : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (k - 1 + 1) / s238_rhoK k m) / s ^ 2 +
    ((((k - 1 : ℕ) : ℝ) + ((m - 1 : ℕ) : ℝ) + h1) / tb ^ 2 +
      256 * ((s1 - s0 : ℕ) : ℝ) * (2 / w)) + ε

section prob

variable {k m h0 h1 s0 s1 : ℕ} {tb : ℝ} {ω : Fin 4 → Finset (Fin n)} {f : Bool}

/-- **The probability of the good event**: `P(Good ω) ≥ 2^{-((k+m)k+2m)} ρ^{n-k-m} (1 - δ)`. -/
theorem s231sg_pr_good (hω : ω ∈ s062Cfg n (s235_sz k m)) (hk : 1 ≤ k) (hm : 1 ≤ m)
    {w smin : ℕ} {s ε : ℝ} (htb : 0 < tb) (hw : 0 < w)
    (hD : 16 * w ^ 2 ≤ k - 1) (hE : 16 * w ^ 2 ≤ m - 1) (hK : 16 * w ^ 2 ≤ h0) (hs1 : s1 ≤ h0)
    (hsmin : 1 ≤ smin) (hsD : tb < ((k - 1 : ℕ) : ℝ) / 2)
    (hsE : (smin : ℝ) ≤ ((m - 1 : ℕ) : ℝ) / 2 - tb) (hsK : (smin : ℝ) ≤ h0 / 4 - tb)
    (hs : 0 < s)
    (hμ0 : (h0 : ℝ) + s ≤
      ((n - (k + m) : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (k - 1 + 1) / s238_rhoK k m))
    (hμ1 : ((n - (k + m) : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (k - 1 + 1) / s238_rhoK k m) + s ≤ h1)
    (hε0 : 0 ≤ ε)
    (hε : ∀ bb kk : ℕ, bb + kk = n - (k + m) → h0 ≤ kk → kk ≤ h1 →
      s238_gK k m ^ bb * (6 * (((k + m : ℕ) : ℝ) + kk) * (1 / 2 : ℝ) ^ smin) +
        s231sg_eps3 n bb s0 s1 (s238_gK k m) ≤ s238_gK k m ^ bb * ε) :
    (1 / 2 : ℝ) ^ ((k + m) * k + 2 * m) * s238_rhoK k m ^ (n - (k + m)) *
        (1 - s231sg_delta n k m w h1 s0 s1 s ε tb) ≤
      pr (1 / 2) (s231sg_Good f h0 h1 s0 s1 tb ω) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  obtain ⟨d, h2⟩ := card_eq_one.1 (s235_card2 hω)
  obtain ⟨o, h3⟩ := card_eq_one.1 (s235_card3 hω)
  have hstep : pr (1 / 2) (s231sg_GoodR f h0 h1 s0 s1 tb ω o d) ≤
      pr (1 / 2) (s231sg_Good f h0 h1 s0 s1 tb ω) :=
    pr_mono hp hp1 fun x h => ⟨o, d, h2, h3, h⟩
  refine le_trans ?_ hstep
  have hcf := s231sg_cfg_cf hω h2 h3
  have hok := s231sg_cfg_aok hω h2 h3 f
  have hrr : s231sg_rr f o d = o ∨ s231sg_rr f o d = d := by
    unfold s231sg_rr; split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hA : Dep (s231_spec f ω).Pre ↑((s231_spec f ω).Pos ∪ (s231_spec f ω).Neg) :=
    gsm_dep_pre _
  have h0c := s235_card0 hω
  have h1c := s235_card1 hω
  have hTc := s231sg_cfg_T hω h2 h3 hk hm
  have hQc : (s231sg_Q (ω 0) (ω 1) o d).card = k + m := by
    rw [s231sg_cfg_Q h2 h3, s235_card_U hω hk hm]
  have hgeq : s238_g (ω 0) (ω 1) = s238_gK k m := by
    unfold s238_g s238_gK; rw [h0c, h1c]
  have hkeq : s238_kap (ω 0) = (1 / 2 : ℝ) ^ (k - 1 + 1) := by
    unfold s238_kap; rw [h0c]
  have hρeq : s238_rho (ω 0) (ω 1) = s238_rhoK k m := by
    unfold s238_rho; rw [hgeq, hkeq]; rfl
  have hPA : pr (1 / 2) (s231_spec f ω).Pre = (1 / 2 : ℝ) ^ ((k + m) * k + 2 * m) := by
    rw [gsm_pr_pre _ (s231_valid f ω), show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_add]
    change (1 / 2 : ℝ) ^ ((s231_arr f ω).card + (s235_Neg ω \ s231_arr f ω).card) = _
    rw [s231_card_PN hω hk hm]
  have hCore : pr (1 / 2) (s231sg_Core (ω 0) (ω 1) o d (s231_spec f ω).Pre) =
      (1 / 2 : ℝ) ^ ((k + m) * k + 2 * m) * s238_rhoK k m ^ (n - (k + m)) := by
    rw [s231sg_pr_Core hcf _ hA hok.sub, hPA, hρeq, hTc]
  have hfail := s231sg_shape_fail hcf hrr (s231_spec f ω).Pre hA hok htb hw
    (by rw [h0c]; exact hD) (by rw [h1c]; exact hE) hK hs1 hsmin (by rw [h0c]; exact hsD)
    (by rw [h1c]; exact hsE) hsK hs (by rw [hTc, hkeq, hρeq]; exact hμ0)
    (by rw [hTc, hkeq, hρeq]; exact hμ1) hε0
    (by
      intro bb kk hbk hk0 hkk
      rw [hTc] at hbk
      rw [hgeq, hQc]
      exact hε bb kk hbk hk0 hkk) (s0 := s0)
  rw [hTc, hkeq, hρeq, hCore, h0c, h1c] at hfail
  have hsum := s230_pr_or_disj
    (A := fun x : s234_St n => s231sg_GoodR f h0 h1 s0 s1 tb ω o d x)
    (B := fun x : s234_St n => s231sg_Core (ω 0) (ω 1) o d (s231_spec f ω).Pre x ∧
      ¬ (s231sg_ConcF (ω 0) (ω 1) o d (s231sg_rr f o d) tb h0 h1 s0 s1
          (s231sg_KS (ω 0) (ω 1) o d x) x ∧
        s231sg_GoodF (ω 0) (ω 1) o d (s231sg_rr f o d) s0 (s231sg_KS (ω 0) (ω 1) o d x) x))
    (fun x ⟨h1, h2⟩ => h2.2 h1.2)
  rw [pr_congr (fun x : s234_St n => (by
    unfold s231sg_GoodR; tauto :
    (s231sg_GoodR f h0 h1 s0 s1 tb ω o d x ∨
      (s231sg_Core (ω 0) (ω 1) o d (s231_spec f ω).Pre x ∧
        ¬ (s231sg_ConcF (ω 0) (ω 1) o d (s231sg_rr f o d) tb h0 h1 s0 s1
            (s231sg_KS (ω 0) (ω 1) o d x) x ∧
          s231sg_GoodF (ω 0) (ω 1) o d (s231sg_rr f o d) s0
            (s231sg_KS (ω 0) (ω 1) o d x) x))) ↔
      s231sg_Core (ω 0) (ω 1) o d (s231_spec f ω).Pre x)), hCore] at hsum
  unfold s231sg_delta
  linarith

end prob

/-! ## The count of the good configurations -/

/-- `W`: the number of good configurations. -/
noncomputable def s231sg_W (f : Bool) (h0 h1 s0 s1 : ℕ) (tb : ℝ) (n k m : ℕ)
    (x : s234_St n) : ℝ :=
  gsm_W (s062Cfg n (s235_sz k m)) (fun _ => (1 : ℝ))
    (fun ω x => ω ∈ s062Cfg n (s235_sz k m) ∧ s231sg_Good f h0 h1 s0 s1 tb ω x) x

section count

variable {f : Bool} {h0 h1 s0 s1 k m : ℕ} {tb : ℝ}

/-- **Paley–Zygmund** for `W`, with the second moment of `Y`. -/
theorem s231sg_pz :
    ex (1 / 2) (s231sg_W f h0 h1 s0 s1 tb n k m) ^ 2 ≤
      ex (1 / 2) (fun x => s231_Y f n k m x ^ 2) *
        pr (1 / 2) (fun x => s231sg_W f h0 h1 s0 s1 tb n k m x ≠ 0) :=
  s231_pz f k m _ fun _ _ h => s231sg_Good_holds h.2

/-- The first moment of `W`. -/
lemma s231sg_ex_W_ge {c : ℝ}
    (h : ∀ ω ∈ s062Cfg n (s235_sz k m), c ≤ pr (1 / 2) (s231sg_Good f h0 h1 s0 s1 tb ω)) :
    ((s062Cfg n (s235_sz k m)).card : ℝ) * c ≤ ex (1 / 2) (s231sg_W f h0 h1 s0 s1 tb n k m) := by
  unfold s231sg_W
  rw [gsm_ex_W, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun ω hω => ?_
  rw [one_mul]
  refine (h ω hω).trans (le_of_eq (pr_congr fun x => ?_))
  exact (and_iff_right hω).symm

end count

end Modal.S231
