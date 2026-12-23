import Maths.Random.S227CMain
import Maths.Random.S227DMain

/-!
# S227D: part (c) with present blocks: the frame, invariance under the flip, the partition

Theorem 227(c) for `δ = all` (abstract data `f : Dat8 ι`), reusing Theorem 227(c)'s
formalisation (`Maths/Random/S227C*.lean`) through the flip `flp` of `S227DFlip`:

* the events of (c) (`Good7`, Theorem 224's `Hev`, `HevC`) do not read the flipped arrows
  `S → ρ j`, `j ∈ J` (`hev_flp`, `hevC_flp`; Theorem 224's parts `Spart` read only the arrows to
  roles without a prescribed block), so `P(DA ∧ ¬GoodC) = P(D ∧ ¬GoodC)` (`pr_DA_badC`);
* the frame `RFD f θ`: Theorem 227(c)'s frame `RFC f.e θ` with the arrows from every class of `S`
  to the roles of `J` added (the book: the parts of `S` "restricted by `δ`": for `δ = all` every
  part sees every designated point);
* `pmorph_add`: adding arrows on both sides of a p-morphism keeps it a p-morphism when the new
  arrows correspond; so the map `fptC` of Theorem 227(c) for the state `flp x` is a p-morphism
  from `x` onto `RFD` (`partitionD`), with the valuation of (c) (`ValD_eq`), and `r` has the
  type `(col r, Dat8.Tcomp)` on `RFD` (`of_configD`);
* `pr_no_cfgD`: the second-moment argument for `DA` with an arbitrary good event.
-/

set_option linter.unusedSectionVars false

namespace Modal.S227D

open Modal.S223 Modal.S224 Modal.S227 Modal.S227C Modal.Random Modal.S236 Modal.S209 Finset
open Modal.S207 (Rx)
open Modal.S207 hiding St

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
variable {J : ι → Bool} {S : Finset (Fin n)} {ρ : ι → Fin n} {k : ℕ}

/-! ## The events of (c) do not read the flipped arrows -/

section inv

variable (hv : Valid S ρ k)
include hv

lemma Spart_flp {d : Dat ι} (hJ : ∀ j, J j = true → d.cin j = true) (x : St n) (a : Fin n) :
    Spart d ρ (flp J S ρ x) a = Spart d ρ x a := by
  funext j
  unfold Spart
  split_ifs with h
  · rfl
  · refine flp_notJ hv ?_
    rcases hj : J j
    · rfl
    · rw [hJ j hj] at h; exact absurd rfl h

lemma Nset_flp (π : ι → Bool) (x : St n) : Nset S ρ π (flp J S ρ x) = Nset S ρ π x := by
  ext v
  rw [mem_Nset, mem_Nset]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by rwa [bulk_flp hv h1] at h2, by rwa [ob_flp hv h1] at h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by rwa [bulk_flp hv h1], by rwa [ob_flp hv h1]⟩

lemma Kset_flp {d : Dat ι} (hJ : ∀ j, J j = true → d.cin j = true) (x : St n) {v : Fin n}
    (hvS : v ∉ S) : Kset d S ρ v (flp J S ρ x) = Kset d S ρ v x := by
  ext I
  rw [mem_Kset, mem_Kset]
  simp only [flp_src hv hvS, Spart_flp hv hJ]

lemma Mset_flp {d : Dat ι} (x : St n) (v : Fin n) :
    Mset d S ρ v (flp J S ρ x) = Mset d S ρ v x := by
  ext π
  rw [mem_Mset, mem_Mset, Nset_flp hv]
  refine and_congr_right fun _ => forall₂_congr fun c hc => ?_
  rw [flp_out hv (mem_Nset.1 hc).1]

lemma Wcl_flp (e : Dat7 ι) (o : ι → Bool) (x : St n) :
    Wcl e S ρ o (flp J S ρ x) = Wcl e S ρ o x := by
  ext v
  rw [mem_Wcl, mem_Wcl]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, (bulk_flp hv h1 x).1 h2, (inW_flp hv e h1 x).1 h3, by rwa [ob_flp hv h1] at h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, (bulk_flp hv h1 x).2 h2, (inW_flp hv e h1 x).2 h3, by rwa [ob_flp hv h1]⟩

lemma Wmiss_flp (e : Dat7 ι) (x : St n) (v : Fin n) :
    Wmiss e S ρ v (flp J S ρ x) = Wmiss e S ρ v x := by
  ext o
  rw [mem_Wmiss, mem_Wmiss, Wcl_flp hv]
  refine forall₂_congr fun c hc => ?_
  rw [flp_out hv (mem_Wcl.1 hc).1]

lemma hev_flp_imp {d : Dat ι} (hJ : ∀ j, J j = true → d.cin j = true) {θ : ℝ} {x : St n}
    (h : Hev d S ρ θ x) : Hev d S ρ θ (flp J S ρ x) := by
  have hO : ∀ {v : Fin n}, v ∉ Zs S ρ → v ∉ S := fun h1 h2 => h1 (S_sub_Zs h2)
  constructor
  · intro I hI
    obtain ⟨a, ha, h1⟩ := h.h1 I hI
    exact ⟨a, ha, by rw [Spart_flp hv hJ]; exact h1⟩
  · intro a ha π hπ
    obtain ⟨c, hc, h1⟩ := h.h3S a ha π hπ
    exact ⟨c, by rw [Nset_flp hv]; exact hc, by rw [flp_out hv (mem_Nset.1 hc).1]; exact h1⟩
  · intro u hu hb π hπ
    obtain ⟨c, hc, h1⟩ := h.h3O u hu (by rwa [bulk_flp hv hu] at hb) π hπ
    exact ⟨c, by rw [Nset_flp hv]; exact hc, by rw [flp_out hv (mem_Nset.1 hc).1]; exact h1⟩
  · intro j hj I hI
    obtain ⟨a, ha, h1, h2⟩ := h.h4 j hj I hI
    exact ⟨a, ha, by rw [Spart_flp hv hJ]; exact h1, by rw [flp_rho_src hv]; exact h2⟩
  · intro K o M hB
    obtain ⟨v, hvZ, hb, hK, ho, hM, hr⟩ := h.h5 K o M hB
    exact ⟨v, hvZ, (bulk_flp hv hvZ x).2 hb, by rw [Kset_flp hv hJ x (hO hvZ)]; exact hK,
      by rw [ob_flp hv hvZ]; exact ho, by rw [Mset_flp hv]; exact hM,
      fun j => by rw [flp_rho_src hv]; exact hr j⟩
  · intro w hw K o M hB
    obtain ⟨v, hvZ, hb, hK, ho, hM, hr⟩ := h.h6 w hw K o M hB
    exact ⟨v, hvZ, (bulk_flp hv hvZ x).2 hb, by rw [Kset_flp hv hJ x (hO hvZ)]; exact hK,
      by rw [ob_flp hv hvZ]; exact ho, by rw [Mset_flp hv]; exact hM,
      by rw [flp_out hv hvZ]; exact hr⟩
  · intro v hvZ hb
    rw [Kset_flp hv hJ x (hO hvZ), Mset_flp hv]
    exact h.h7 v hvZ ((bulk_flp hv hvZ x).1 hb)

lemma hev_flp {d : Dat ι} (hJ : ∀ j, J j = true → d.cin j = true) (θ : ℝ) (x : St n) :
    Hev d S ρ θ (flp J S ρ x) ↔ Hev d S ρ θ x :=
  ⟨fun h => by simpa only [flp_flp] using hev_flp_imp hv hJ h, hev_flp_imp hv hJ⟩

lemma hevC_flp_imp {e : Dat7 ι} (hJ : ∀ j, J j = true → e.d.cin j = true) {θ : ℝ} {x : St n}
    (h : HevC e S ρ θ x) : HevC e S ρ θ (flp J S ρ x) := by
  have hO : ∀ {v : Fin n}, v ∉ Zs S ρ → v ∉ S := fun h1 h2 => h1 (S_sub_Zs h2)
  constructor
  · intro u hu hbw o
    obtain ⟨c, hc, h1⟩ := h.c3 u hu (by rwa [bulk_flp hv hu, inW_flp hv e hu] at hbw) o
    exact ⟨c, by rw [Wcl_flp hv]; exact hc, by rw [flp_out hv (mem_Wcl.1 hc).1]; exact h1⟩
  · intro u hu hb hw π hπ
    obtain ⟨c, hc, h1⟩ := h.c3N u hu ((bulk_flp hv hu x).1 hb) ((inW_flp hv e hu x).1 hw) π hπ
    exact ⟨c, by rw [Nset_flp hv]; exact hc, by rw [flp_out hv (mem_Nset.1 hc).1]; exact h1⟩
  · intro u hu hb hw I hI
    obtain ⟨a, ha, h1, h2⟩ :=
      h.c3P u hu ((bulk_flp hv hu x).1 hb) ((inW_flp hv e hu x).1 hw) I hI
    exact ⟨a, ha, by rw [Spart_flp hv hJ]; exact h1, by rw [flp_src hv (hO hu)]; exact h2⟩
  · intro K o M N hB
    obtain ⟨v, hvZ, hb, hw, hK, ho, hM, hN, hr⟩ := h.h5 K o M N hB
    exact ⟨v, hvZ, (bulk_flp hv hvZ x).2 hb, by rwa [inW_flp hv e hvZ],
      by rw [Kset_flp hv hJ x (hO hvZ)]; exact hK, by rw [ob_flp hv hvZ]; exact ho,
      by rw [Mset_flp hv]; exact hM, by rw [Wmiss_flp hv]; exact hN,
      fun j => by rw [flp_rho_src hv]; exact hr j⟩
  · intro w hw' K o M N hB
    obtain ⟨v, hvZ, hb, hw, hK, ho, hM, hN, hr⟩ := h.h6 w hw' K o M N hB
    exact ⟨v, hvZ, (bulk_flp hv hvZ x).2 hb, by rwa [inW_flp hv e hvZ],
      by rw [Kset_flp hv hJ x (hO hvZ)]; exact hK, by rw [ob_flp hv hvZ]; exact ho,
      by rw [Mset_flp hv]; exact hM, by rw [Wmiss_flp hv]; exact hN,
      by rw [flp_out hv hvZ]; exact hr⟩
  · intro v hvZ hb hw
    rw [Kset_flp hv hJ x (hO hvZ), Mset_flp hv, Wmiss_flp hv]
    exact h.h7 v hvZ ((bulk_flp hv hvZ x).1 hb) (by rwa [inW_flp hv e hvZ] at hw)

lemma hevC_flp {e : Dat7 ι} (hJ : ∀ j, J j = true → e.d.cin j = true) (θ : ℝ) (x : St n) :
    HevC e S ρ θ (flp J S ρ x) ↔ HevC e S ρ θ x :=
  ⟨fun h => by simpa only [flp_flp] using hevC_flp_imp hv hJ h, hevC_flp_imp hv hJ⟩

lemma goodC_flp {e : Dat7 ι} (hJ : ∀ j, J j = true → e.d.cin j = true) (θ : ℝ) (x : St n) :
    GoodC e θ (S, ρ) (flp J S ρ x) ↔ GoodC e θ (S, ρ) x := by
  unfold GoodC
  rw [good7_flp hv e hJ, hev_flp hv hJ, hevC_flp hv hJ]

end inv

variable {f : Dat8 ι}

/-- **Lemma 2 of (c) for `DA`**: `P(DA ∧ ¬GoodC) = P(D ∧ ¬GoodC)`. -/
lemma pr_DA_badC (hv : Valid S ρ k) (hJ : ∀ j, f.J j = true → f.e.d.cin j = true) (θ : ℝ) :
    pr (1 / 2) (fun x => DA S ρ f x ∧ ¬ GoodC f.e θ (S, ρ) x) =
      pr (1 / 2) (fun x => D f.e.d S ρ x ∧ ¬ GoodC f.e θ (S, ρ) x) := by
  rw [← pr_comp_flp (J := f.J) (S := S) (ρ := ρ)
    (A := fun x => D f.e.d S ρ x ∧ ¬ GoodC f.e θ (S, ρ) x)]
  refine pr_congr fun x => ?_
  unfold DA
  rw [goodC_flp hv hJ]

/-! ## The second-moment argument with an arbitrary good event -/

/-- The number of configurations with `DA` and a good event. -/
noncomputable def YD (f : Dat8 ι) (G : Finset (Fin n) × (ι → Fin n) → St n → Prop) (k : ℕ)
    (x : St n) : ℝ := by
  classical exact ∑ Z ∈ Cf ι n k, if (DA Z.1 Z.2 f x ∧ G Z x) then (1 : ℝ) else 0

/-- **The second-moment argument for `DA` with an arbitrary good event.** -/
theorem pr_no_cfgD (hk : 1 ≤ k) (hn : 2 * (k + Fintype.card ι) ≤ n)
    (G : Finset (Fin n) × (ι → Fin n) → St n → Prop) {ε : ℝ} (hε : ε < 1)
    (hbad : ∀ Z ∈ Cf ι n k, pr (1 / 2) (fun x => DA Z.1 Z.2 f x ∧ ¬ G Z x) ≤
      PD f.e.d n k * ε) :
    pr (1 / 2) (fun x : St n => ¬ ∃ Z ∈ Cf ι n k, DA Z.1 Z.2 f x ∧ G Z x) ≤
      Rr f.e.d n k / (1 - ε) ^ 2 - 1 := by
  classical
  set F : St n → ℝ := Ycnt8 f k
  set g : St n → ℝ := YD f G k
  have hPD : 0 < PD f.e.d n k := by unfold PD; have := pok_pos (d := f.e.d) hk; positivity
  have hC : 0 < ((Cf ι n k).card : ℝ) := by
    refine lt_of_lt_of_le ?_ (card_Cf_ge k)
    have h1 : 0 < n.choose k := Nat.choose_pos (by omega)
    have h2 : 0 < n - (k + Fintype.card ι) := by omega
    positivity
  have hEf : ex (1 / 2) F = (Cf ι n k).card * PD f.e.d n k := ex_Y8 k
  have hf : 0 < ex (1 / 2) F := by rw [hEf]; positivity
  have hg0 : ∀ x, 0 ≤ g x := fun x => by
    simp only [g]; unfold YD; exact Finset.sum_nonneg fun Z _ => by split_ifs <;> norm_num
  have hgf : ∀ x, g x ≤ F x := fun x => by
    simp only [g, F]; unfold YD Ycnt8
    refine Finset.sum_le_sum fun Z _ => ?_
    by_cases h1 : DA Z.1 Z.2 f x <;> by_cases h2 : G Z x <;> simp [h1, h2]
  have hE : (1 - ε) * ex (1 / 2) F ≤ ex (1 / 2) g := by
    have hEg : ex (1 / 2) g = ∑ Z ∈ Cf ι n k,
        pr (1 / 2) (fun x => DA Z.1 Z.2 f x ∧ G Z x) := by
      simp only [g]
      unfold YD
      rw [s055_ex_sum]
      exact Finset.sum_congr rfl fun Z _ => s055_ex_ind _
    rw [hEg, hEf]
    have hterm : ∀ Z ∈ Cf ι n k, (1 - ε) * PD f.e.d n k ≤
        pr (1 / 2) (fun x => DA Z.1 Z.2 f x ∧ G Z x) := by
      intro Z hZ
      have hsplit := pr_split (fun x => G Z x) (DA Z.1 Z.2 f)
      rw [pr_DA (mem_Cf.1 hZ)] at hsplit
      have h1 := hbad Z hZ
      rw [pr_congr (A := fun x => DA Z.1 Z.2 f x ∧ G Z x)
        (B := fun x => G Z x ∧ DA Z.1 Z.2 f x) (fun x => and_comm)]
      rw [pr_congr (A := fun x => DA Z.1 Z.2 f x ∧ ¬ G Z x)
        (B := fun x => ¬ G Z x ∧ DA Z.1 Z.2 f x) (fun x => and_comm)] at h1
      linarith
    calc (1 - ε) * (((Cf ι n k).card : ℝ) * PD f.e.d n k) =
          ∑ _Z ∈ Cf ι n k, (1 - ε) * PD f.e.d n k := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum hterm
  have hBad : ∀ x, (¬ ∃ Z ∈ Cf ι n k, DA Z.1 Z.2 f x ∧ G Z x) → g x = 0 := by
    intro x hx
    simp only [g]; unfold YD
    refine Finset.sum_eq_zero fun Z hZ => ?_
    rw [if_neg]
    exact fun h => hx ⟨Z, hZ, h⟩
  have h := Modal.S222.s222_second F g hg0 hgf hε hf hE _ hBad
  have h2 := ex_Y2_le8 (f := f) (n := n) k hk hn
  have hpos : 0 < ((1 - ε) * ex (1 / 2) F) ^ 2 := by
    have : 0 < 1 - ε := by linarith
    positivity
  refine h.trans ?_
  have : ex (1 / 2) (fun x => F x ^ 2) / ((1 - ε) * ex (1 / 2) F) ^ 2 ≤
      Rr f.e.d n k / (1 - ε) ^ 2 := by
    rw [div_le_div_iff₀ hpos (by have : 0 < 1 - ε := by linarith
                                 positivity)]
    calc ex (1 / 2) (fun x => F x ^ 2) * (1 - ε) ^ 2
        ≤ Rr f.e.d n k * ex (1 / 2) F ^ 2 * (1 - ε) ^ 2 := by gcongr
      _ = Rr f.e.d n k * ((1 - ε) * ex (1 / 2) F) ^ 2 := by ring
  linarith

/-! ## The frame with the present blocks -/

/-- Adding arrows on both sides of a p-morphism. -/
lemma pmorph_add {G F : Type*} {RG : G → G → Prop} {RF : F → F → Prop} {g : G → F}
    (hp : IsPMorphism RG RF g) (P : G → G → Prop) (Q : F → F → Prop)
    (h1 : ∀ u v, P u v → Q (g u) (g v)) (h2 : ∀ u t, Q (g u) t → ∃ v, P u v ∧ g v = t) :
    IsPMorphism (fun u v => RG u v ∨ P u v) (fun p q => RF p q ∨ Q p q) g := by
  refine ⟨fun u v h => ?_, fun u t h => ?_⟩
  · rcases h with h | h
    · exact Or.inl (hp.forth u v h)
    · exact Or.inr (h1 u v h)
  · rcases h with h | h
    · obtain ⟨v, hv, rfl⟩ := hp.back u t h
      exact ⟨v, Or.inl hv, rfl⟩
    · obtain ⟨v, hv, rfl⟩ := h2 u t h
      exact ⟨v, Or.inr hv, rfl⟩

/-- The new arrows: from every class of `S` to every role of `J`. -/
def QD (J : ι → Bool) (p q : PtC ι) : Prop := (∃ I, p = .part I) ∧ ∃ j, J j = true ∧ q = .role j

variable (f) in
/-- **The frame `𝓕''_{Σ,θ}` with present blocks**: Theorem 227(c)'s frame `RFC f.e θ` with the
arrows from every class of `S` to every role of `J`. -/
def RFD (θ : ℝ) (p q : FPtC f.e θ) : Prop := RFC f.e θ p q ∨ QD f.J p.1 q.1

/-- **The central point.** -/
theorem centralD (θ : ℝ) : IsCentral (RFD f θ) ⟨ctrC f.e, ctrC_valid f.e θ⟩ := by
  obtain ⟨h1, h2⟩ := centralC f.e θ
  exact ⟨Or.inl h1, fun u => ⟨Or.inl (h2 u).1, Or.inl (h2 u).2⟩⟩

lemma fmapC_part_iff (hv : Valid S ρ k) {x : St n} {u : Fin n} :
    (∃ I, fmapC f.e S ρ x u = .part I) ↔ u ∈ S := by
  rcases point_cases hv u with hu | ⟨j, rfl⟩ | hu
  · exact ⟨fun _ => hu, fun _ => ⟨_, fmapC_S hv hu⟩⟩
  · rw [fmapC_rho hv]
    exact ⟨fun ⟨I, h⟩ => (by cases h), fun h => absurd h (hv.2.2 j)⟩
  · refine ⟨fun ⟨I, h⟩ => ?_, fun h => absurd (S_sub_Zs h) hu⟩
    by_cases hb : bulk S u x
    · by_cases hw : inW f.e S ρ u x
      · rw [fmapC_W hv hu hb hw] at h; cases h
      · rw [fmapC_free hv hu hb hw] at h; cases h
    · rw [fmapC_nb hv hu hb] at h; cases h

/-- **The partition lemma for `DA`**: on `DA`, `Good7`, `H_Z` and `HevC` the clusters of the
flipped state are an `RFD`-partition of `x`. -/
theorem partitionD (hv : Valid S ρ k) (hJ : ∀ j, f.J j = true → f.e.d.cin j = true) {θ θ' : ℝ}
    {x : St n} (hD : DA S ρ f x) (hG : Good7 f.e S ρ x) (hH : Hev f.e.d S ρ θ' x)
    (hC : HevC f.e S ρ θ x) :
    ∃ g : Fin n → FPtC f.e θ, Function.Surjective g ∧ IsPMorphism (Rx x) (RFD f θ) g ∧
      g (ρ f.e.d.r) = ⟨.role f.e.d.r, trivial⟩ ∧ Val7 f.e S ρ x = fun a => g ⁻¹' VFC f.e θ a := by
  set y := flp f.J S ρ x
  have hDy : D f.e.d S ρ y := hD
  have hGy : Good7 f.e S ρ y := (good7_flp hv f.e hJ x).2 hG
  have hHy : Hev f.e.d S ρ θ' y := (hev_flp hv hJ θ' x).2 hH
  have hCy : HevC f.e S ρ θ y := (hevC_flp hv hJ θ x).2 hC
  obtain ⟨hs, hp⟩ := partitionC hv hDy hGy hHy hCy
  set g := fptC hv hDy hCy
  have hRx : ∀ u v, Rx x u v ↔ Rx y u v ∨ flipB f.J S ρ (u, v) := by
    intro u v
    simp only [Rx, y, flp]
    by_cases h : flipB f.J S ρ (u, v)
    · simp only [h, if_true, or_true, iff_true]
      obtain ⟨hu, j, hj, rfl⟩ := h
      have := (pre8 hv hJ hD).2.2.1 j hj u hu
      exact this
    · simp [h]
  refine ⟨g, hs, ?_, Subtype.ext (fmapC_rho hv f.e.d.r), ?_⟩
  · have h := pmorph_add hp (fun u v => flipB f.J S ρ (u, v)) (fun p q => QD f.J p.1 q.1)
      (fun u v ⟨hu, j, hj, hv'⟩ => ⟨(fmapC_part_iff hv).2 hu, j, hj, by
        have e' : ρ j = v := hv'
        simp only [g, fptC]; rw [← e']; exact fmapC_rho hv j⟩)
      (fun u t ⟨hu, j, hj, ht⟩ => ⟨ρ j, ⟨(fmapC_part_iff hv).1 hu, j, hj, rfl⟩,
        Subtype.ext (by simp only [g, fptC]; rw [ht]; exact fmapC_rho hv j)⟩)
    have e1 : Rx x = fun u v => Rx y u v ∨ flipB f.J S ρ (u, v) :=
      funext fun u => funext fun v => propext (hRx u v)
    rw [e1]
    exact h
  · rw [← ValC_eq hv hDy hGy hCy]
    funext a
    ext u
    simp only [Val7, Set.mem_setOf_eq]
    refine or_congr_right (or_congr_left ?_)
    exact and_congr_right fun hu => (inW_flp hv f.e hu x).symm

/-- A configuration with `DA` and the good event of (c) gives a partition onto `RFD` and the
type of `r` on it. -/
theorem of_configD (hwf : f.WF8) (hv : Valid S ρ k) {θ θ' : ℝ} {x : St n} (hD : DA S ρ f x)
    (hG : Good7 f.e S ρ x) (hH : Hev f.e.d S ρ θ' x) (hC : HevC f.e S ρ θ x) :
    MapsOnto (Rx x) (RFD f θ) ∧
      tp3 (RFD f θ) (VFC f.e θ) ⟨.role f.e.d.r, trivial⟩ = (f.e.d.col f.e.d.r, f.Tcomp) := by
  obtain ⟨g, hs, hp, hr, hV⟩ := partitionD hv hwf.J_cin hD hG hH hC
  refine ⟨⟨g, hs, hp⟩, ?_⟩
  have ht := tp3_r8 hv hwf.J_cin (fun j hc => by
    rcases h : f.J j
    · rfl
    · rw [hwf.J_col j h] at hc; exact absurd hc (by simp)) hwf.wf7 hD hG
  rw [← sat_hat3] at ht ⊢
  rw [hV, hp.sat_iff, hr] at ht
  exact ht

end Modal.S227D
