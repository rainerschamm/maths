import Maths.Statements.S238SigmaFrame
import Maths.Random.S230SigmaCond

/-!
# S238σ, part 2: (Bal) and the window for `|K|` fail with small probability

Source: the monograph, chapter 14, proof of Theorem 14.65(b) (`\stno{238}`), conditions (S4),
(S5). This file strengthens `Maths/Random/S238Cond.lean` by the conditions that decide *which*
labels occur (`Maths/Statements/S238SigmaFrame.lean`):

* `s238sg_Bal t Ks x`: each of the four classes of `D0`, of `E0` and of `Ks` (by the pattern
  `([u → r], [u → y_B])`) differs from a quarter of its set by less than `t`;
* `s238sg_ConcB`: `s238_ConcF`, (Bal), and `h₀ ≤ |Ks|`;
* `s238sg_pr_notBal`: `P(¬ Bal) ≤ (|D0| + |E0| + |Ks|)/t²` (Chebyshev, `s230sg_pr_cls`);
* `s238sg_pr_key`: as `s238_pr_key`, with `ConcB` and the term `(|D0| + |E0| + h₁)/t²` added;
* `s238sg_shape_fail`: as `s238_shape_fail`, with `ConcB`.
-/

namespace Modal.S238

open Finset Modal.Random Modal.S045 Modal.S230 Modal.S234

local notation "Dep" => Modal.Random.DependsOn

variable {n : ℕ} (D0 E0 Em : Finset (Fin n)) (r c b : Fin n)

/-- (Bal): the classes of `D0`, `E0` and `Ks` are within `t` of a quarter of their sets. -/
def s238sg_Bal (t : ℝ) (Ks : Finset (Fin n)) (x : s234_St n) : Prop :=
  ∀ i, |(s230sg_cls D0 (s230_pat r b x) i : ℝ) - D0.card / 4| < t ∧
    |(s230sg_cls E0 (s230_pat r b x) i : ℝ) - E0.card / 4| < t ∧
    |(s230sg_cls Ks (s230_pat r b x) i : ℝ) - Ks.card / 4| < t

/-- The strengthened conditions on the classes: `ConcF`, (Bal), and `h₀ ≤ |Ks|`. -/
def s238sg_ConcB (smin h0 h1 s0 s1 : ℕ) (t : ℝ) (Ks : Finset (Fin n)) (x : s234_St n) : Prop :=
  s238_ConcF D0 E0 Em r c b smin h1 s0 s1 Ks x ∧ s238sg_Bal D0 E0 r b t Ks x ∧ h0 ≤ Ks.card

variable {D0 E0 Em r c b} {XE XD : Finset (Fin n)}

lemma s238sg_Bal_congr {Ks : Finset (Fin n)} {x x' : s234_St n}
    (h : ∀ q ∈ D0 ∪ E0 ∪ Ks, s230_pat r b x q = s230_pat r b x' q) (t : ℝ) :
    s238sg_Bal D0 E0 r b t Ks x ↔ s238sg_Bal D0 E0 r b t Ks x' := by
  have e : ∀ (P : Finset (Fin n)), P ⊆ D0 ∪ E0 ∪ Ks → ∀ i,
      s230sg_cls P (s230_pat r b x) i = s230sg_cls P (s230_pat r b x') i := by
    intro P hP i
    unfold s230sg_cls
    congr 1
    exact filter_congr fun q hq => by rw [h q (hP hq)]
  unfold s238sg_Bal
  have h1 := e D0 (fun q hq => by simp [hq])
  have h2 := e E0 (fun q hq => by simp [hq])
  have h3 := e Ks (fun q hq => by simp [hq])
  simp only [h1, h2, h3]

lemma s238sg_ConcB_congr {Ks : Finset (Fin n)} {x x' : s234_St n}
    (h : ∀ q ∈ D0 ∪ E0 ∪ Ks, s230_pat r b x q = s230_pat r b x' q) (smin h0 h1 s0 s1 : ℕ)
    (t : ℝ) :
    s238sg_ConcB D0 E0 Em r c b smin h0 h1 s0 s1 t Ks x ↔
      s238sg_ConcB D0 E0 Em r c b smin h0 h1 s0 s1 t Ks x' := by
  unfold s238sg_ConcB
  rw [s238_ConcF_congr h, s238sg_Bal_congr h]

/-- **(Bal) fails with probability at most `(|D0| + |E0| + |Ks|)/t²`.** -/
theorem s238sg_pr_notBal (hrb : r ≠ b) {t : ℝ} (ht : 0 < t) (Ks : Finset (Fin n)) :
    pr (1 / 2) (fun x : s234_St n => ¬ s238sg_Bal D0 E0 r b t Ks x) ≤
      ((Ks.card : ℝ) + D0.card + E0.card) / t ^ 2 := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hcls : ∀ P : Finset (Fin n), pr (1 / 2) (fun x : s234_St n => ∃ i ∈ (univ : Finset s230_P),
      ¬ |(s230sg_cls P (s230_pat r b x) i : ℝ) - P.card / 4| < t) ≤ P.card / t ^ 2 := by
    intro P
    have h := (pr_exists_le hp hp1 univ _).trans (Finset.sum_le_sum fun i (_ : i ∈ univ) =>
      s230sg_pr_cls (r := r) (y := b) P hrb i ht)
    rw [Finset.sum_const, nsmul_eq_mul] at h
    have h4 : ((univ : Finset s230_P).card : ℝ) = 4 := by simp [Finset.card_univ]
    rw [h4] at h
    refine h.trans (le_of_eq ?_)
    ring
  have hsplit : ∀ x : s234_St n, ¬ s238sg_Bal D0 E0 r b t Ks x →
      ((∃ i ∈ (univ : Finset s230_P),
        ¬ |(s230sg_cls Ks (s230_pat r b x) i : ℝ) - Ks.card / 4| < t) ∨
      (∃ i ∈ (univ : Finset s230_P),
        ¬ |(s230sg_cls D0 (s230_pat r b x) i : ℝ) - D0.card / 4| < t)) ∨
      (∃ i ∈ (univ : Finset s230_P),
        ¬ |(s230sg_cls E0 (s230_pat r b x) i : ℝ) - E0.card / 4| < t) := by
    intro x hx
    unfold s238sg_Bal at hx
    push Not at hx
    obtain ⟨i, hi⟩ := hx
    by_cases h1 : |(s230sg_cls D0 (s230_pat r b x) i : ℝ) - D0.card / 4| < t
    · by_cases h2 : |(s230sg_cls E0 (s230_pat r b x) i : ℝ) - E0.card / 4| < t
      · exact Or.inl (Or.inl ⟨i, mem_univ _, not_lt.2 (hi h1 h2)⟩)
      · exact Or.inr ⟨i, mem_univ _, h2⟩
    · exact Or.inl (Or.inr ⟨i, mem_univ _, h1⟩)
  refine (pr_mono hp hp1 hsplit).trans ((pr_or_le hp hp1 _ _).trans ?_)
  refine (add_le_add ((pr_or_le hp hp1 _ _).trans (add_le_add (hcls Ks) (hcls D0)))
    (hcls E0)).trans (le_of_eq ?_)
  ring

/-- **The classes are good and balanced**, given `Core` and the number of `K`-points. -/
theorem s238sg_pr_key (hc : s238_Cf D0 E0 r c b) (A : s234_St n → Prop)
    {SA : Set (Fin n × Fin n)} (hA : Dep A SA) (hok : s238_AOk D0 E0 Em XE XD r c b SA)
    {w smin h0 h1 s0 s1 : ℕ} {t : ℝ} (ht : 0 < t) (hw : 0 < w) (hD : 16 * w ^ 2 ≤ D0.card)
    (hE : 16 * w ^ 2 ≤ (E0 \ Em).card) (hK : 16 * w ^ 2 ≤ h0) (hs1 : s1 ≤ h0)
    (hs0 : 3 ≤ s0) (hsmin : 1 ≤ smin) :
    pr (1 / 2) (fun x => s238_Core D0 E0 r c b A x ∧
      (h0 ≤ (s238_KS D0 E0 r c b x).card ∧ (s238_KS D0 E0 r c b x).card ≤ h1) ∧
      ¬ s238sg_ConcB D0 E0 Em r c b smin h0 h1 s0 s1 t (s238_KS D0 E0 r c b x) x) ≤
      pr (1 / 2) (s238_Core D0 E0 r c b A) *
        ((12 * (smin : ℝ) + 32768 * ((s1 - s0 : ℕ) : ℝ)) * (2 / w) +
          (D0.card + E0.card + h1) / t ^ 2) := by
  classical
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  set K := (s238_Coins D0 E0 r c b)ᶜ with hK'
  have hSAK : SA ⊆ K := by
    rintro c' hc' ⟨h1, h2⟩
    rcases mem_union.1 h1 with h | h
    · exact hok.coin c' hc' ⟨h, h2⟩
    · exact s238_T_notMem_U h (mem_product.1 (mem_coe.1 (hok.sub hc'))).1
  have hH : Dep (s238_Core D0 E0 r c b A) K := by
    refine (hA.and (DependsOn.forall_finset (s238_T D0 E0 r c b) _
      (fun w => s238_RowBlk D0 E0 c w) fun w _ => s238_dep_RowOK w)).mono ?_
    rintro c' (hc' | hc')
    · exact hSAK hc'
    · simp only [Set.mem_iUnion] at hc'
      obtain ⟨w, -, hcw⟩ := hc'
      exact s238_RowBlk_notCoin hc w hcw
  have hG : Dep (fun x : s234_St n => h0 ≤ (s238_KS D0 E0 r c b x).card ∧
      (s238_KS D0 E0 r c b x).card ≤ h1) K := fun x x' h => by
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [s238_KS_congr hc h]
  refine Modal.S212.cond_restrict K _ _ _ hH hG (by positivity) fun a' ha' => ?_
  set Ks := s238_KS D0 E0 r c b a' with hKs
  have hsub : Ks ⊆ s238_T D0 E0 r c b := s238_KS_sub
  have hcongr : ∀ x : s234_St n,
      (¬ s238sg_ConcB D0 E0 Em r c b smin h0 h1 s0 s1 t
        (s238_KS D0 E0 r c b (Modal.S212.merge K a' x)) (Modal.S212.merge K a' x)) ↔
      ¬ s238sg_ConcB D0 E0 Em r c b smin h0 h1 s0 s1 t Ks x := by
    intro x
    have e1 : s238_KS D0 E0 r c b (Modal.S212.merge K a' x) = Ks :=
      s238_KS_congr hc fun c' hc' => Modal.S212.merge_on hc'
    rw [e1]
    refine not_congr (s238sg_ConcB_congr (fun q hq => ?_) _ _ _ _ _ _)
    have hq' : q ∈ D0 ∪ E0 ∪ s238_T D0 E0 r c b := by
      rcases mem_union.1 hq with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (hsub h)
    unfold s230_pat
    rw [Modal.S212.merge_off (fun h : (q, r) ∈ K => h ⟨hq', Or.inl rfl⟩),
      Modal.S212.merge_off (fun h : (q, b) ∈ K => h ⟨hq', Or.inr rfl⟩)]
  rw [pr_congr hcongr]
  have hF := s238_pr_notConcF (Em := Em) hc hsub hw hD hE (hK.trans ha'.1) ha'.2
    (hs1.trans ha'.1) hs0 hsmin
  have hB := s238sg_pr_notBal (D0 := D0) (E0 := E0) hc.hrb ht Ks
  have hKc : ((Ks.card : ℝ) + D0.card + E0.card) / t ^ 2 ≤ (D0.card + E0.card + h1) / t ^ 2 := by
    have : (Ks.card : ℝ) ≤ h1 := by exact_mod_cast ha'.2
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine (pr_mono (by norm_num) (by norm_num) (B := fun x : s234_St n =>
    ¬ s238_ConcF D0 E0 Em r c b smin h1 s0 s1 Ks x ∨ ¬ s238sg_Bal D0 E0 r b t Ks x)
    fun x hx => ?_).trans ((pr_or_le (by norm_num) (by norm_num) _ _).trans
      (add_le_add hF (hB.trans hKc)))
  by_contra hno
  push Not at hno
  exact hx ⟨hno.1, hno.2, ha'.1⟩

/-! ## The shape conditions with (Bal) and the window -/

/-- **The strengthened shape conditions fail with small conditional probability.** -/
theorem s238sg_shape_fail (hc : s238_Cf D0 E0 r c b) (A : s234_St n → Prop)
    {SA : Set (Fin n × Fin n)} (hA : Dep A SA) (hok : s238_AOk D0 E0 Em XE XD r c b SA)
    {w smin h0 h1 s0 s1 : ℕ} {s ε t : ℝ} (ht : 0 < t) (hw : 0 < w) (hD : 16 * w ^ 2 ≤ D0.card)
    (hE : 16 * w ^ 2 ≤ (E0 \ Em).card) (hK : 16 * w ^ 2 ≤ h0) (hs1 : s1 ≤ h0)
    (hs0 : 3 ≤ s0) (hsmin : 1 ≤ smin) (hs : 0 < s)
    (hμ0 : (h0 : ℝ) + s ≤ (s238_T D0 E0 r c b).card * (s238_kap D0 / s238_rho D0 E0))
    (hμ1 : (s238_T D0 E0 r c b).card * (s238_kap D0 / s238_rho D0 E0) + s ≤ h1)
    (hε0 : 0 ≤ ε)
    (hε : ∀ bb kk : ℕ, bb + kk = (s238_T D0 E0 r c b).card → kk ≤ h1 →
      s238_g D0 E0 ^ bb * ((4 * ((XE.card : ℝ) + kk) + 4 * (XD.card : ℝ) +
        4 * (((s238_U D0 E0 r c b).card : ℝ) + kk)) * (1 / 2 : ℝ) ^ smin) +
        s238_eps3 n bb s0 s1 (s238_g D0 E0) ≤ s238_g D0 E0 ^ bb * ε) :
    pr (1 / 2) (fun x => s238_Core D0 E0 r c b A x ∧
      ¬ (s238sg_ConcB D0 E0 Em r c b smin h0 h1 s0 s1 t (s238_KS D0 E0 r c b x) x ∧
        s238_GoodF D0 E0 Em XE XD r c b s0 (s238_KS D0 E0 r c b x) x)) ≤
      pr (1 / 2) (s238_Core D0 E0 r c b A) *
        ((s238_T D0 E0 r c b).card * (s238_kap D0 / s238_rho D0 E0) / s ^ 2 +
          ((12 * (smin : ℝ) + 32768 * ((s1 - s0 : ℕ) : ℝ)) * (2 / w) +
            (D0.card + E0.card + h1) / t ^ 2) + ε) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hw1 : 1 ≤ w ^ 2 := Nat.one_le_pow _ _ hw
  have hD2 : 2 ≤ D0.card := by omega
  have hE2 : 2 ≤ E0.card := by
    have := card_le_card (sdiff_subset : E0 \ Em ⊆ E0)
    omega
  have hT1 := s238_pr_notK hc A hA hok.sub hs
  have hT2 := s238sg_pr_key hc A hA hok ht hw hD hE hK hs1 hs0 hsmin (h1 := h1)
  have hT3 : pr (1 / 2) (fun x => s238_Core D0 E0 r c b A x ∧
      (s238sg_ConcB D0 E0 Em r c b smin h0 h1 s0 s1 t (s238_KS D0 E0 r c b x) x ∧
        ¬ s238_GoodF D0 E0 Em XE XD r c b s0 (s238_KS D0 E0 r c b x) x)) ≤
      pr (1 / 2) (s238_Core D0 E0 r c b A) * ε :=
    (pr_mono hp hp1 fun x ⟨h1, h2, h3⟩ => ⟨h1, h2.1, h3⟩).trans
      (s238_pr_bulk hc A hA hok hD2 hE2 hε0 hε)
  have hsplit : ∀ x : s234_St n, (s238_Core D0 E0 r c b A x ∧
      ¬ (s238sg_ConcB D0 E0 Em r c b smin h0 h1 s0 s1 t (s238_KS D0 E0 r c b x) x ∧
        s238_GoodF D0 E0 Em XE XD r c b s0 (s238_KS D0 E0 r c b x) x)) →
      ((s238_Core D0 E0 r c b A x ∧
        s ≤ |((s238_KS D0 E0 r c b x).card : ℝ) -
          (s238_T D0 E0 r c b).card * (s238_kap D0 / s238_rho D0 E0)|) ∨
      (s238_Core D0 E0 r c b A x ∧
        (h0 ≤ (s238_KS D0 E0 r c b x).card ∧ (s238_KS D0 E0 r c b x).card ≤ h1) ∧
        ¬ s238sg_ConcB D0 E0 Em r c b smin h0 h1 s0 s1 t (s238_KS D0 E0 r c b x) x)) ∨
      (s238_Core D0 E0 r c b A x ∧
        (s238sg_ConcB D0 E0 Em r c b smin h0 h1 s0 s1 t (s238_KS D0 E0 r c b x) x ∧
          ¬ s238_GoodF D0 E0 Em XE XD r c b s0 (s238_KS D0 E0 r c b x) x)) := by
    rintro x ⟨hC, hno⟩
    by_cases hsz : h0 ≤ (s238_KS D0 E0 r c b x).card ∧ (s238_KS D0 E0 r c b x).card ≤ h1
    · by_cases hCo : s238sg_ConcB D0 E0 Em r c b smin h0 h1 s0 s1 t (s238_KS D0 E0 r c b x) x
      · exact Or.inr ⟨hC, hCo, fun hG => hno ⟨hCo, hG⟩⟩
      · exact Or.inl (Or.inr ⟨hC, hsz, hCo⟩)
    · refine Or.inl (Or.inl ⟨hC, ?_⟩)
      generalize (s238_KS D0 E0 r c b x).card = kk at hsz
      generalize ((s238_T D0 E0 r c b).card : ℝ) * (s238_kap D0 / s238_rho D0 E0) = μ
        at hμ0 hμ1
      by_cases h : h0 ≤ kk
      · have h' : h1 + 1 ≤ kk := by
          by_contra hlt
          exact hsz ⟨h, by omega⟩
        have h'' : (h1 : ℝ) + 1 ≤ kk := by exact_mod_cast h'
        rw [le_abs]; left; linarith
      · have h' : kk + 1 ≤ h0 := by omega
        have h'' : (kk : ℝ) + 1 ≤ h0 := by exact_mod_cast h'
        rw [le_abs]; right; linarith
  refine (pr_mono hp hp1 hsplit).trans ((pr_or_le hp hp1 _ _).trans
    ((add_le_add ((pr_or_le hp hp1 _ _).trans (add_le_add hT1 hT2)) hT3).trans (le_of_eq ?_)))
  ring

end Modal.S238
