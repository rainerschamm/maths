import Maths.Random.S238Moment
import Maths.Random.S231Frame
import Maths.Random.S231Moment

/-!
# S231, part 3: the configurations of Theorem 231 with a marked point and the shape conditions

For a configuration `ω = (D₀, E₀, {c}, {b})` of Theorem 231 (`Maths/Random/S231Defs.lean`; `c`
is the point `p`, `b` the point `q`) and a point `r` outside it (the *marked point*, the class
`r̂` of the frames), `s231_AR f` prescribes

* the arrows of `s231_spec f ω`: all arrows of `s235_Neg ω` absent, except the arrow `c → b`
  (`τ₂''`) or `b → c` (`τ₂'`), which is present;
* the arrows from `r` into the configuration as Theorem 238 does for `υ₂`: `r → c`, `r → b`,
  arrows to the `j` points of a fixed subset `E_m ⊆ E₀`, no arrow into `D₀` (`m + 2` arrows
  if `j = m + 1 - k`).

The coordinates are those of `s238_AR true false` (`s238_KA`), so `s238_aok` and the conditioning
theorem `s238_shape_fail` of Theorem 238 apply unchanged.

* `s231_Good f ω`: for some `r` outside the configuration, `s231_AR`, the rows of the points of
  `T` (`s238_RowOK`) and the shape conditions (`s238_ConcF`, `s238_GoodF`);
* `s231_Good_maps`: on `Good ω` the frame maps onto some `s231_H f f_C f_B f_r S` with `S`
  admissible; `s231_Good_holds`: `Good ω` implies the event `F_ω` (`s231_spec f ω`);
* `s231_pr_good`: the lower bound of `s238_pr_good` for `P(Good ω)` (Bonferroni over `r`);
* `s231_W`: the number of good configurations.
-/

namespace Modal.S231

open Finset Modal.Random Modal.S045 Modal.GenSM Modal.S229B Modal.S235 Modal.S230 Modal.S234
  Modal.S238

local notation "Dep" => Modal.Random.DependsOn

variable {n : ℕ}

/-- The values of the prescribed arrows. -/
noncomputable def s231_cs (f : Bool) (j : ℕ) (ω : Fin 4 → Finset (Fin n)) (r c b : Fin n)
    (p : Fin n × Fin n) : Bool :=
  decide (p ∈ s231_arr f ω) || s238_cs true false j ω r c b p

/-- The event `A`: the prescribed arrows of the configuration and of `r`. -/
def s231_AR (f : Bool) (j : ℕ) (ω : Fin 4 → Finset (Fin n)) (r c b : Fin n)
    (x : s234_St n) : Prop :=
  ∀ p ∈ s238_KA true false j ω r c b, x p = s231_cs f j ω r c b p

/-- The good event of a configuration with the point `r`. -/
def s231_GoodR (f : Bool) (j smin h1 s0 s1 : ℕ) (ω : Fin 4 → Finset (Fin n))
    (r c b : Fin n) (x : s234_St n) : Prop :=
  s238_Core (ω 0) (ω 1) r c b (s231_AR f j ω r c b) x ∧
  s238_ConcF (ω 0) (ω 1) (s238_Em j (ω 1)) r c b smin h1 s0 s1
    (s238_KS (ω 0) (ω 1) r c b x) x ∧
  s238_GoodF (ω 0) (ω 1) (s238_Em j (ω 1)) (s238_XE false ω r) (s238_XD false r) r c b s0
    (s238_KS (ω 0) (ω 1) r c b x) x

/-- The good event of a configuration. -/
def s231_Good (f : Bool) (j smin h1 s0 s1 : ℕ) (ω : Fin 4 → Finset (Fin n))
    (x : s234_St n) : Prop :=
  ∃ r c b, ω 2 = {c} ∧ ω 3 = {b} ∧ r ∉ s062U ω ∧ s231_GoodR f j smin h1 s0 s1 ω r c b x

lemma s231_tf : ¬ ((true : Bool) = true ∧ (false : Bool) = true) := by simp

section cfg

variable {k m j : ℕ} {ω : Fin 4 → Finset (Fin n)} {r c b : Fin n} {f : Bool}

lemma s231_arr_notKM (h : s238_W0 k m ω r c b) {p : Fin n × Fin n} (hp : p ∈ s231_arr f ω) :
    p ∉ s238_KM true false j ω r c b := fun hp' =>
  Finset.disjoint_left.1 (s238_KM_disj h) (s231_arr_sub f ω hp) hp'

lemma s231_arr_iff (h : s238_W0 k m ω r c b) {p : Fin n × Fin n} :
    p ∈ s231_arr f ω ↔ (f = true ∧ p = (c, b)) ∨ (f = false ∧ p = (b, c)) := by
  obtain ⟨p1, p2⟩ := p
  rw [s231_mem_arr, h.hc, h.hb]
  simp only [mem_singleton, Prod.mk.injEq]

/-- `P(A) = 2^{-|Neg| - (m + 2)}`. -/
lemma s231_pr_AR (h : s238_W0 k m ω r c b) (hk : 2 ≤ k) (hkm : k ≤ m) (hj : j + k = m + 1) :
    pr (1 / 2) (s231_AR f j ω r c b) = (1 / 2 : ℝ) ^ ((k + m) * k + 2 * m + (m + 2)) := by
  unfold s231_AR
  rw [s238_pr_allEq, s238_card_KA h s231_tf hk hkm hj]

lemma s231_AR_Mk (h : s238_W0 k m ω r c b) {x : s234_St n} (hA : s231_AR f j ω r c b x) :
    s238_Mk true false j ω r c b x := fun p hp => by
  rw [hA p (mem_union_right _ hp)]
  have : p ∉ s231_arr f ω := fun hp' => s231_arr_notKM h hp' hp
  simp [s231_cs, this]

lemma s231_AR_true {x : s234_St n} (hA : s231_AR f j ω r c b x) {z : Fin n}
    (hz : z ∈ s238_Zp true false j ω r c b) : x (r, z) = true := by
  have := hA (r, z) (mem_union_right _ (mem_product.2 ⟨mem_singleton_self _,
    mem_union_left _ hz⟩))
  rw [this]
  simp [s231_cs, s238_cs, hz]

lemma s231_AR_false (h : s238_W0 k m ω r c b)
    {x : s234_St n} (hA : s231_AR f j ω r c b x) {z : Fin n}
    (hz : z ∈ s238_Zn true false ω) : x (r, z) = false := by
  have hKM : (r, z) ∈ s238_KM true false j ω r c b :=
    mem_product.2 ⟨mem_singleton_self _, mem_union_right _ hz⟩
  have := hA (r, z) (mem_union_right _ hKM)
  rw [this]
  have hz' : z ∉ s238_Zp true false j ω r c b := fun hp =>
    Finset.disjoint_left.1 (s238_Z_disj h) hp hz
  have ha : (r, z) ∉ s231_arr f ω := fun hp' => s231_arr_notKM h hp' hKM
  simp [s231_cs, s238_cs, hz', ha]

lemma s231_AR_neg (h : s238_W0 k m ω r c b) {x : s234_St n}
    (hA : s231_AR f j ω r c b x) {p : Fin n × Fin n} (hp : p ∈ s235_Neg ω)
    (hpa : p ∉ s231_arr f ω) : x p = false := by
  have hcf := s238_cf h
  rw [hA p (mem_union_left _ hp)]
  have hpr : p.1 ≠ r := by
    intro hpr
    rcases (s238_mem_Neg h).1 hp with ⟨h1, -⟩ | ⟨h1 | h1, -⟩
    · exact h.hr (hpr ▸ h1)
    · exact hcf.hrc (hpr.symm.trans h1)
    · exact hcf.hrb (hpr.symm.trans h1)
  simp [s231_cs, s238_cs, hpr, hpa]

lemma s231_AR_arr {x : s234_St n}
    (hA : s231_AR f j ω r c b x) {p : Fin n × Fin n} (hp : p ∈ s231_arr f ω) :
    x p = true := by
  rw [hA p (mem_union_left _ (s231_arr_sub f ω hp))]
  simp [s231_cs, hp]

/-- The prescribed arrows give the conditions of Lemma 1. -/
lemma s231_base (h : s238_W0 k m ω r c b) {x : s234_St n}
    (hA : s231_AR f j ω r c b x) :
    s231_Base f (ω 0) (ω 1) (s238_XE false ω r) r c b x := by
  have hcf := s238_cf h
  have hU := fun u => s238_mem_U0 h (u := u)
  have hcb : (c, b) ∈ s235_Neg ω := (s238_mem_Neg h).2 (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)
  have hbc : (b, c) ∈ s235_Neg ω :=
    (s238_mem_Neg h).2 (Or.inl ⟨(hU b).2 (Or.inr (Or.inr (Or.inr rfl))), Or.inr rfl⟩)
  refine ⟨fun u hu d hd hne => s231_AR_neg h hA ((s238_mem_Neg h).2 (Or.inl ⟨?_, ?_⟩)) ?_, ?_,
    fun u hu e he hne => s231_AR_neg h hA ((s238_mem_Neg h).2 (Or.inr ⟨?_, ?_⟩)) ?_, ?_,
    s231_AR_true hA (s238_mem_Zp.2 (Or.inl rfl)),
    s231_AR_true hA (s238_mem_Zp.2 (Or.inr (Or.inl rfl))), ?_, ?_⟩
  · simp only [mem_union, mem_insert, mem_singleton] at hu
    exact (hU _).2 (by tauto)
  · simpa [or_comm] using hd
  · intro ha
    rcases (s231_arr_iff h).1 ha with ⟨-, e⟩ | ⟨-, e⟩
    · obtain ⟨-, e2⟩ := Prod.mk.inj e
      rcases mem_insert.1 hd with h1 | h1
      · exact hcf.hcb (h1.symm.trans e2)
      · exact hcf.hbD (e2 ▸ h1)
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      exact hne e1 e2
  · cases f
    · exact s231_AR_arr hA ((s231_arr_iff h).2 (Or.inr ⟨rfl, rfl⟩))
    · refine s231_AR_neg h hA hbc fun ha => ?_
      rcases (s231_arr_iff h).1 ha with ⟨-, e⟩ | ⟨e, -⟩
      · exact hcf.hcb (Prod.mk.inj e).1.symm
      · cases e
  · simpa using hu
  · simpa [or_comm] using he
  · intro ha
    rcases (s231_arr_iff h).1 ha with ⟨-, e⟩ | ⟨-, e⟩
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      exact hne e1 e2
    · obtain ⟨-, e2⟩ := Prod.mk.inj e
      rcases mem_insert.1 he with h1 | h1
      · exact hcf.hcb (e2.symm.trans h1)
      · exact hcf.hcE (e2 ▸ h1)
  · cases f
    · refine s231_AR_neg h hA hcb fun ha => ?_
      rcases (s231_arr_iff h).1 ha with ⟨e, -⟩ | ⟨-, e⟩
      · cases e
      · exact hcf.hcb (Prod.mk.inj e).1
    · exact s231_AR_arr hA ((s231_arr_iff h).2 (Or.inl ⟨rfl, rfl⟩))
  · intro d hd
    exact s231_AR_false h hA (s238_mem_Zn.2 (Or.inr ⟨rfl, rfl, hd⟩))
  · simp [s238_XE]

end cfg

section good

variable {k m j smin h1 s0 s1 : ℕ} {ω : Fin 4 → Finset (Fin n)} {f : Bool}

/-- **On the good event the frame maps onto some `s231_H f f_C f_B f_r S`** (Lemma 1). -/
theorem s231_Good_maps (hω : ω ∈ s062Cfg n (s235_sz k m))
    {x : s234_St n} (h : s231_Good f j smin h1 s0 s1 ω x) :
    ∃ (fC fB fr : Bool) (S : Finset s238_Lab), s238_Adm S ∧
      MapsOnto (fun u v : Fin n => x (u, v) = true) (s231_H f fC fB fr S) := by
  obtain ⟨r, c, b, hc, hb, hr, hCore, hConc, hGood⟩ := h
  have hW : s238_W0 k m ω r c b := ⟨hω, hc, hb, hr⟩
  obtain ⟨S, hS, hM⟩ := s231_good_maps (s238_cf hW) s238_XE_sup (s231_base hW hCore.1)
    hCore.2 hConc hGood
  exact ⟨_, _, _, S, hS, hM⟩

/-- The good event implies the event `F_ω` of Theorem 231. -/
lemma s231_Good_holds (hω : ω ∈ s062Cfg n (s235_sz k m)) {x : s234_St n}
    (h : s231_Good f j smin h1 s0 s1 ω x) : (s231_spec f ω).Holds x := by
  obtain ⟨r, c, b, hc, hb, hr, hCore, -, -⟩ := h
  have hW : s238_W0 k m ω r c b := ⟨hω, hc, hb, hr⟩
  rw [s231_holds_iff]
  refine ⟨⟨fun i hi => s231_AR_arr hCore.1 hi, fun i hi =>
    s231_AR_neg hW hCore.1 (mem_sdiff.1 hi).1 (mem_sdiff.1 hi).2⟩, fun v hv ρ _ => ?_⟩
  have hvU : v ∉ s062U ω := (mem_sdiff.1 hv).2
  have hmem : ∀ d, d ∈ s235_D ω → x (v, d) = true → ∃ i ∈ ((s231_spec f ω).req ρ).H v,
      x i = true := fun d hd hx => ⟨(v, d), by
    change (v, d) ∈ ({v} : Finset (Fin n)) ×ˢ s235_D ω
    exact mem_product.2 ⟨mem_singleton_self _, hd⟩, hx⟩
  have hcD : c ∈ s235_D ω := s235_mem_D.2 (Or.inr (by rw [hc]; exact mem_singleton_self _))
  by_cases hvr : v = r
  · subst hvr
    exact hmem c hcD (s231_AR_true hCore.1 (s238_mem_Zp.2 (Or.inl rfl)))
  · have hvT : v ∈ s238_T (ω 0) (ω 1) r c b :=
      mem_compl.2 fun hU => ((s238_mem_U' hW).1 hU).elim hvr hvU
    rcases hCore.2 v hvT with hK | hG
    · exact hmem c hcD hK.1
    · obtain ⟨d, hd, hx⟩ := hG.1
      exact hmem d (s235_mem_D.2 (Or.inl hd)) hx

/-- **The probability of the good event** (as `s238_pr_good`). -/
theorem s231_pr_good (hω : ω ∈ s062Cfg n (s235_sz k m))
    (hk : 2 ≤ k) (hkm : k ≤ m) (hn : k + m + 2 ≤ n) (hj : j + k = m + 1) {w h0 : ℕ}
    {s ε : ℝ} (hw : 0 < w) (hD : 16 * w ^ 2 ≤ k - 2) (hK : 16 * w ^ 2 ≤ h0) (hs1 : s1 ≤ h0)
    (hs0 : 3 ≤ s0) (hsmin : 1 ≤ smin) (hs : 0 < s)
    (hμ0 : (h0 : ℝ) + s ≤
      ((n - (k + m) - 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (k - 1 + 1) / s238_rhoK k m))
    (hμ1 : ((n - (k + m) - 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (k - 1 + 1) / s238_rhoK k m) + s ≤ h1)
    (hε0 : 0 ≤ ε)
    (hε : ∀ bb kk : ℕ, bb + kk = n - (k + m) - 1 → kk ≤ h1 →
      s238_gK k m ^ bb * ((4 * (((k + m : ℕ) : ℝ) + kk) + 4 +
        4 * (((k + m + 1 : ℕ) : ℝ) + kk)) * (1 / 2 : ℝ) ^ smin) +
        s238_eps3 n bb s0 s1 (s238_gK k m) ≤ s238_gK k m ^ bb * ε) :
    ((n - (k + m) : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ ((k + m) * k + 2 * m + (m + 2)) *
        s238_rhoK k m ^ (n - (k + m) - 1 - 1) *
        (s238_rhoK k m * (1 - s238_delta n k m w smin s0 s1 s ε) -
          ((n - (k + m) - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m + 2))) ≤
      pr (1 / 2) (s231_Good f j smin h1 s0 s1 ω) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  obtain ⟨c, hc⟩ := card_eq_one.1 (s235_card2 hω)
  obtain ⟨b, hb⟩ := card_eq_one.1 (s235_card3 hω)
  set R := (s062U ω)ᶜ with hR
  have hRcard : R.card = n - (k + m) := by
    rw [hR, card_compl, s235_card_U hω (by omega) (by omega), Fintype.card_fin]
  set G : Fin n → s234_St n → Prop := fun r => s231_GoodR f j smin h1 s0 s1 ω r c b with hG
  have hstep : pr (1 / 2) (fun x => ∃ r ∈ R, G r x) ≤
      pr (1 / 2) (s231_Good f j smin h1 s0 s1 ω) :=
    pr_mono hp hp1 fun x ⟨r, hr, h⟩ => ⟨r, c, b, hc, hb, mem_compl.1 hr, h⟩
  refine le_trans ?_ ((s238_bonferroni R G).trans hstep)
  set ρ := s238_rhoK k m with hρ
  set PA : ℝ := (1 / 2 : ℝ) ^ ((k + m) * k + 2 * m + (m + 2)) with hPA
  set t := n - (k + m) - 1 with ht
  have ht1 : t = (t - 1) + 1 := by omega
  have hterm : ∀ r ∈ R, PA * ρ ^ (t - 1) *
      (ρ * (1 - s238_delta n k m w smin s0 s1 s ε) - (t : ℝ) * (1 / 2 : ℝ) ^ (m + 2)) ≤
      pr (1 / 2) (G r) - ∑ r' ∈ R.erase r, pr (1 / 2) (fun x => G r x ∧ G r' x) := by
    intro r hr
    have hW : s238_W0 k m ω r c b := ⟨hω, hc, hb, mem_compl.1 hr⟩
    have hcf := s238_cf hW
    have hok := s238_aok (j := j) (fD := true) (fE := false) hW
    have hA : Dep (s231_AR f j ω r c b) ↑(s238_KA true false j ω r c b) :=
      s238_dep_allEq _ _
    have h0c := s235_card0 hω
    have h1c := s235_card1 hω
    have hTc := s238_card_T hW (by omega) (by omega)
    have hgeq : s238_g (ω 0) (ω 1) = s238_gK k m := by
      unfold s238_g s238_gK; rw [h0c, h1c]
    have hkeq : s238_kap (ω 0) = (1 / 2 : ℝ) ^ (k - 1 + 1) := by
      unfold s238_kap; rw [h0c]
    have hρeq : s238_rho (ω 0) (ω 1) = ρ := by
      unfold s238_rho; rw [hgeq, hkeq, hρ]; rfl
    have hPAr := s231_pr_AR (f := f) hW hk hkm hj
    have hCore : pr (1 / 2) (s238_Core (ω 0) (ω 1) r c b (s231_AR f j ω r c b)) =
        PA * ρ ^ t := by
      rw [s238_pr_Core hcf _ hA hok.sub, hPAr, hρeq, hTc]
    -- the shape conditions
    have hEmc : (ω 1 \ s238_Em j (ω 1)).card = k - 2 := by
      have h1 := card_sdiff_add_card_eq_card (s238_Em_sub j (ω 1))
      have h2 := s238_Em_card (j := j) (E := ω 1) (by omega)
      omega
    have hXEc : ((s238_XE false ω r).card : ℝ) ≤ ((k + m : ℕ) : ℝ) := by
      have h1 : (s238_XE false ω r).card ≤ (ω 0 ∪ ω 1).card + 1 := by
        unfold s238_XE
        refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
        simp
      have h2 := card_union_le (ω 0) (ω 1)
      exact_mod_cast (by omega : (s238_XE false ω r).card ≤ k + m)
    have hXDc : ((s238_XD false r).card : ℝ) ≤ 1 := by
      have : (s238_XD false r).card ≤ 1 := by
        unfold s238_XD; simp
      exact_mod_cast this
    have hUc := s238_card_U hW (by omega : 1 ≤ k) (by omega : 1 ≤ m)
    have hfail := s238_shape_fail hcf (s231_AR f j ω r c b) hA hok hw
      (by rw [h0c]; omega) (by rw [hEmc]; exact hD) hK hs1 hs0 hsmin hs
      (by rw [hTc, hkeq, hρeq]; exact hμ0) (by rw [hTc, hkeq, hρeq]; exact hμ1) hε0
      (by
        intro bb kk hbk hkk
        rw [hTc] at hbk
        rw [hgeq, hUc]
        refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_
          (by positivity)) (pow_nonneg (by rw [← hgeq]; exact s238_g_nonneg) _)) le_rfl)
          (hε bb kk hbk hkk)
        linarith) (h1 := h1)
    rw [hTc, hkeq, hρeq, hCore] at hfail
    have hsum := s230_pr_or_disj
      (A := fun x : s234_St n => G r x)
      (B := fun x : s234_St n => s238_Core (ω 0) (ω 1) r c b (s231_AR f j ω r c b) x ∧
        ¬ (s238_ConcF (ω 0) (ω 1) (s238_Em j (ω 1)) r c b smin h1 s0 s1
            (s238_KS (ω 0) (ω 1) r c b x) x ∧
          s238_GoodF (ω 0) (ω 1) (s238_Em j (ω 1)) (s238_XE false ω r) (s238_XD false r) r c b
            s0 (s238_KS (ω 0) (ω 1) r c b x) x))
      (fun x ⟨h1, h2⟩ => h2.2 h1.2)
    rw [pr_congr (fun x : s234_St n => (by
      rw [hG]; unfold s231_GoodR; tauto :
      (G r x ∨ (s238_Core (ω 0) (ω 1) r c b (s231_AR f j ω r c b) x ∧
        ¬ (s238_ConcF (ω 0) (ω 1) (s238_Em j (ω 1)) r c b smin h1 s0 s1
            (s238_KS (ω 0) (ω 1) r c b x) x ∧
          s238_GoodF (ω 0) (ω 1) (s238_Em j (ω 1)) (s238_XE false ω r) (s238_XD false r) r c b
            s0 (s238_KS (ω 0) (ω 1) r c b x) x))) ↔
      s238_Core (ω 0) (ω 1) r c b (s231_AR f j ω r c b) x)), hCore] at hsum
    -- pairs
    have hpair : ∀ r' ∈ R.erase r, pr (1 / 2) (fun x => G r x ∧ G r' x) ≤
        PA * ρ ^ (t - 1) * (1 / 2 : ℝ) ^ (m + 2) := by
      intro r' hr'
      have hne : r' ≠ r := ne_of_mem_erase hr'
      have hr'U : r' ∉ s062U ω := mem_compl.1 (mem_of_mem_erase hr')
      have hW' : s238_W0 k m ω r' c b := ⟨hω, hc, hb, hr'U⟩
      have hr'T : r' ∈ s238_T (ω 0) (ω 1) r c b :=
        mem_compl.2 fun hU => ((s238_mem_U' hW).1 hU).elim hne hr'U
      have e := s238_pr_prod hcf (s231_AR f j ω r c b) (s238_Mk true false j ω r' c b) hA
        hok.sub ((s238_T (ω 0) (ω 1) r c b).erase r') (erase_subset _ _)
        ↑(s238_KM true false j ω r' c b) (s238_dep_allEq _ _) (fun p hp hpA => by
          have hp1 : p.1 = r' := mem_singleton.1 (mem_product.1 (mem_coe.1 hp)).1
          rcases mem_union.1 (mem_coe.1 hpA) with h | h
          · rcases (s238_mem_Neg hW).1 h with ⟨h3, -⟩ | ⟨h3 | h3, -⟩
            · exact hr'U (hp1 ▸ h3)
            · exact (s238_cf hW').hrc (hp1.symm.trans h3)
            · exact (s238_cf hW').hrb (hp1.symm.trans h3)
          · exact hne (hp1.symm.trans (mem_singleton.1 (mem_product.1 h).1)))
        (fun p hp => Or.inl fun hm =>
          (ne_of_mem_erase hm) (mem_singleton.1 (mem_product.1 (mem_coe.1 hp)).1))
      rw [card_erase_of_mem hr'T, hTc, hPAr, hρeq, s238_pr_Mk hW' s231_tf hk hkm hj] at e
      rw [← e]
      refine pr_mono hp hp1 fun x ⟨h1, h2⟩ => ⟨h1.1.1, fun w hw => h1.1.2 w
        (mem_of_mem_erase hw), s231_AR_Mk hW' h2.1.1⟩
    have hsumpair : ∑ r' ∈ R.erase r, pr (1 / 2) (fun x => G r x ∧ G r' x) ≤
        (t : ℝ) * (PA * ρ ^ (t - 1) * (1 / 2 : ℝ) ^ (m + 2)) := by
      refine (Finset.sum_le_sum hpair).trans (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul, card_erase_of_mem hr, hRcard]
    have hρt : ρ ^ t = ρ ^ (t - 1) * ρ := by rw [← pow_succ, ← ht1]
    rw [hρt] at hsum hfail
    unfold s238_delta
    rw [← hρ, ← ht]
    have hmain : PA * (ρ ^ (t - 1) * ρ) * (1 - ((t : ℝ) * ((1 / 2 : ℝ) ^ (k - 1 + 1) / ρ) /
        s ^ 2 + (12 * (smin : ℝ) + 32768 * ((s1 - s0 : ℕ) : ℝ)) * (2 / w) + ε)) ≤
        pr (1 / 2) (G r) := by linarith
    linarith
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum hterm)
  rw [Finset.sum_const, nsmul_eq_mul, hRcard]

end good

/-! ## The count -/

/-- `W`: the number of good configurations. -/
noncomputable def s231_W (f : Bool) (j smin h1 s0 s1 n k m : ℕ) (x : s234_St n) : ℝ :=
  gsm_W (s062Cfg n (s235_sz k m)) (fun _ => (1 : ℝ))
    (fun ω x => ω ∈ s062Cfg n (s235_sz k m) ∧ s231_Good f j smin h1 s0 s1 ω x) x

section count

variable {f : Bool} {j smin h1 s0 s1 k m : ℕ}

/-- **Paley–Zygmund** for `W`, with the second moment of `Y`. -/
theorem s231_pz_W :
    ex (1 / 2) (s231_W f j smin h1 s0 s1 n k m) ^ 2 ≤
      ex (1 / 2) (fun x => s231_Y f n k m x ^ 2) *
        pr (1 / 2) (fun x => s231_W f j smin h1 s0 s1 n k m x ≠ 0) :=
  s231_pz f k m _ fun _ _ h => s231_Good_holds h.1 h.2

/-- The first moment of `W`. -/
lemma s231_ex_W_ge {c : ℝ}
    (h : ∀ ω ∈ s062Cfg n (s235_sz k m), c ≤ pr (1 / 2) (s231_Good f j smin h1 s0 s1 ω)) :
    ((s062Cfg n (s235_sz k m)).card : ℝ) * c ≤
      ex (1 / 2) (s231_W f j smin h1 s0 s1 n k m) := by
  unfold s231_W
  rw [gsm_ex_W, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun ω hω => ?_
  rw [one_mul]
  refine (h ω hω).trans (le_of_eq (pr_congr fun x => ?_))
  exact (and_iff_right hω).symm

end count

end Modal.S231
