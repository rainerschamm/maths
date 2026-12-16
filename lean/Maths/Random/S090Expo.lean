import Maths.Random.S090Defs

/-!
# S90: the exponent of `q` for the merged configuration

For the sizes `k` of `Φ P` (Theorem 90, `Maths/Random/S090Defs.lean`), the exponent
`∑_{(c,u) ∈ Dp} k_c k_u` of `q` is split among the points: the cycles, the own pairs, the pairs
given to the leaves (`d_u k_u`), the pairs given to the paid points (`K₁ e_u k_u`), and the
surplus of the pairs at tied leaves (`m_u (k_u - K₁)`) and at representatives of merged leaves
(`J (z - m K₁)`). A family of `m` given pairs `(ℓ_i, u)` is represented in `Dp` by the one pair
`(rep, u)`, whose factor `q^{z k_u}`, `z = |Z*| ≥ m K₁`, pays for all `m` of them.
-/

namespace Modal.Random

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

namespace S090Data

variable (d : S090Data V)

/-- A merged leaf stands for the representative of its core point. -/
def rh (v : V) : V := if v ∈ d.ML then d.rep (d.α v) else v

/-- The given pairs that are kept in `Dp`. -/
def Dg : Finset (V × V) := d.Gv.filter fun e => e.1 ∉ d.NR ∧ e.2 ∉ d.NR

/-- The charge of a given pair: `K₁ k_u` if it is given to a paid point `u`, `k_u` if it is
given to a leaf `u`. -/
def chg (K1 : ℕ) (k : V → ℕ) (e : V × V) : ℕ :=
  if d.rcv e ∈ d.Pd then K1 * k (d.rcv e) else k (d.rcv e)

/-- The surplus of a kept pair at a tied leaf or a representative. -/
def extra (K1 : ℕ) (k : V → ℕ) (e : V × V) : ℕ :=
  (∑ l ∈ d.Lf \ d.ML,
      if d.rcv e ∈ d.Pd ∧ s090other e (d.rcv e) = l then k l - K1 else 0) +
    ∑ t ∈ d.Mg, if e.1 = d.rep t ∨ e.2 = d.rep t then
      k (d.rep t) - (s090leaves d.Lf d.α t).card * K1 else 0

variable (RF) in
/-- The sizes of a box of `Φ P` (`S090Data.box`). -/
structure Sizes (S : Finset V) (K1 : ℕ) (k : V → ℕ) : Prop where
  forced : ∀ v ∈ s088Forced RF S, v ∉ d.ML → K1 ≤ k v
  small : ∀ v ∈ S, v ∉ d.ML → 1 ≤ k v
  rep : ∀ t ∈ d.Mg, (s090leaves d.Lf d.α t).card * K1 ≤ k (d.rep t)

end S090Data

namespace S090Data.Valid

variable {d : S090Data V} {p : ℝ} {S : Finset V} (hd : d.Valid RF p S)
include hd

lemma rep_inj {t t' : V} (ht : t ∈ d.Mg) (ht' : t' ∈ d.Mg) (h : d.rep t = d.rep t') :
    t = t' := by
  rw [← hd.rep_alpha ht, ← hd.rep_alpha ht', h]

lemma rh_ML {v : V} (hv : v ∈ d.ML) : d.rh v ∈ d.ML := by
  obtain ⟨hMg, -⟩ := hd.ML_leaves hv
  simp only [S090Data.rh, hv, ↓reduceIte]
  exact hd.leaves_ML hMg (hd.rep_mem hMg)

lemma rh_not_ML {v : V} (hv : v ∉ d.ML) : d.rh v = v := by simp [S090Data.rh, hv]

lemma pd_not_ML {u : V} (hu : u ∈ d.Pd) : u ∉ d.ML := fun h => hd.lf_not_pd (hd.ML_lf h) hu

lemma reps_not_NR {v : V} (hv : v ∈ d.Reps) : v ∉ d.NR := fun h => (Finset.mem_sdiff.1 h).2 hv

/-- A given pair with an end at a merged leaf of `t` is given to the other end, a paid
point. -/
lemma given_ML1 {e : V × V} (he : e ∈ d.Gv) {t : V} (ht : t ∈ d.Mg)
    (h1 : e.1 ∈ s090leaves d.Lf d.α t) :
    d.rcv e = e.2 ∧ e.2 ∈ d.Pd ∧ ∀ l ∈ s090leaves d.Lf d.α t, (l, e.2) ∈ d.Gv ∧
      d.rcv (l, e.2) = e.2 := by
  obtain ⟨hpd, h2', -⟩ := (hd.merged t ht).2.2.2.1 e he (Or.inl h1)
  have hr : d.rcv e = e.2 := by
    rcases hd.rcv_end e he with h | h
    · exact absurd (h ▸ hpd) (hd.lf_not_pd (Finset.mem_filter.1 h1).1)
    · exact h
  exact ⟨hr, hr ▸ hpd, h2' hr⟩

lemma given_ML2 {e : V × V} (he : e ∈ d.Gv) {t : V} (ht : t ∈ d.Mg)
    (h2 : e.2 ∈ s090leaves d.Lf d.α t) :
    d.rcv e = e.1 ∧ e.1 ∈ d.Pd ∧ ∀ l ∈ s090leaves d.Lf d.α t, (e.1, l) ∈ d.Gv ∧
      d.rcv (e.1, l) = e.1 := by
  obtain ⟨hpd, -, h1'⟩ := (hd.merged t ht).2.2.2.1 e he (Or.inr h2)
  have hr : d.rcv e = e.1 := by
    rcases hd.rcv_end e he with h | h
    · exact h
    · exact absurd (h ▸ hpd) (hd.lf_not_pd (Finset.mem_filter.1 h2).1)
  exact ⟨hr, hr ▸ hpd, h1' hr⟩

/-- `π e = (rh e.1, rh e.2)` maps the given pairs to the kept ones. -/
lemma pi_mem {e : V × V} (he : e ∈ d.Gv) : (d.rh e.1, d.rh e.2) ∈ d.Dg := by
  unfold S090Data.Dg
  by_cases h1 : e.1 ∈ d.ML
  · obtain ⟨hMg, hl⟩ := hd.ML_leaves h1
    obtain ⟨-, hpd, hfam⟩ := hd.given_ML1 he hMg hl
    have h2 : e.2 ∉ d.ML := hd.pd_not_ML hpd
    simp only [S090Data.rh, h1, h2, ↓reduceIte, Finset.mem_filter]
    refine ⟨(hfam _ (hd.rep_mem hMg)).1, hd.reps_not_NR (Finset.mem_image_of_mem _ hMg),
      fun h => h2 (Finset.mem_sdiff.1 h).1⟩
  · by_cases h2 : e.2 ∈ d.ML
    · obtain ⟨hMg, hl⟩ := hd.ML_leaves h2
      obtain ⟨-, hpd, hfam⟩ := hd.given_ML2 he hMg hl
      simp only [S090Data.rh, h1, h2, ↓reduceIte, Finset.mem_filter]
      refine ⟨(hfam _ (hd.rep_mem hMg)).1, fun h => h1 (Finset.mem_sdiff.1 h).1,
        hd.reps_not_NR (Finset.mem_image_of_mem _ hMg)⟩
    · simp only [S090Data.rh, h1, h2, ↓reduceIte, Finset.mem_filter]
      exact ⟨he, fun h => h1 (Finset.mem_sdiff.1 h).1, fun h => h2 (Finset.mem_sdiff.1 h).1⟩

/-- **One kept pair** pays the charges of the given pairs it stands for, and its surplus. -/
lemma pair_le {K1 : ℕ} {k : V → ℕ} (hk : d.Sizes RF S K1 k) {e' : V × V} (he' : e' ∈ d.Dg) :
    ∑ e ∈ d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e'), d.chg K1 k e +
      d.extra K1 k e' ≤ k e'.1 * k e'.2 := by
  obtain ⟨heG, hn1, hn2⟩ := Finset.mem_filter.1 he'
  obtain ⟨hS1, hS2, -, -, -⟩ := hd.given e' heG
  by_cases h1 : e'.1 ∈ d.ML
  · -- `e' = (rep t, u)`
    have hR : e'.1 ∈ d.Reps := by by_contra h; exact hn1 (Finset.mem_sdiff.2 ⟨h1, h⟩)
    obtain ⟨t, ht, he1, -⟩ := hd.reps_rep hR
    have hl1 : e'.1 ∈ s090leaves d.Lf d.α t := he1 ▸ hd.rep_mem ht
    obtain ⟨hr, hpd, -⟩ := hd.given_ML1 heG ht hl1
    set u := e'.2
    have huML : u ∉ d.ML := hd.pd_not_ML hpd
    have hfib : ∀ e ∈ d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e'),
        e.1 ∈ s090leaves d.Lf d.α t ∧ e.2 = u ∧ d.chg K1 k e = K1 * k u := by
      intro e he
      obtain ⟨heG', hpi⟩ := Finset.mem_filter.1 he
      have hpi1 : d.rh e.1 = e'.1 := congrArg Prod.fst hpi
      have hpi2 : d.rh e.2 = u := congrArg Prod.snd hpi
      have he1ML : e.1 ∈ d.ML := by
        by_contra h; rw [hd.rh_not_ML h] at hpi1; exact h (hpi1 ▸ h1)
      have he2ML : e.2 ∉ d.ML := fun h => huML (hpi2 ▸ hd.rh_ML h)
      rw [hd.rh_not_ML he2ML] at hpi2
      obtain ⟨hMg, hl⟩ := hd.ML_leaves he1ML
      have hαt : d.α e.1 = t := by
        simp only [S090Data.rh, he1ML, ↓reduceIte] at hpi1
        exact hd.rep_inj hMg ht (hpi1.trans he1)
      rw [hαt] at hl
      obtain ⟨hr', hpd', -⟩ := hd.given_ML1 heG' ht hl
      refine ⟨hl, hpi2, ?_⟩
      simp only [S090Data.chg, hr', hpi2, hpd, ↓reduceIte]
    have hcard : (d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e')).card ≤
        (s090leaves d.Lf d.α t).card := by
      refine Finset.card_le_card_of_injOn (fun e => e.1) (fun e he => (hfib e he).1) ?_
      intro e he e2 he2 h
      exact Prod.ext h (((hfib e he).2.1).trans ((hfib e2 he2).2.1).symm)
    have hsum : ∑ e ∈ d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e'), d.chg K1 k e =
        (d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e')).card * (K1 * k u) := by
      rw [Finset.sum_congr rfl fun e he => (hfib e he).2.2, Finset.sum_const, smul_eq_mul]
    -- the surplus
    have hext : d.extra K1 k e' = k e'.1 - (s090leaves d.Lf d.α t).card * K1 := by
      unfold S090Data.extra
      have hA : ∑ l ∈ d.Lf \ d.ML, (if d.rcv e' ∈ d.Pd ∧ s090other e' (d.rcv e') = l then
          k l - K1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun l hl => if_neg fun ⟨_, ho⟩ => ?_
        have : s090other e' (d.rcv e') = e'.1 := by
          rw [hr]; unfold s090other; split_ifs with h; exacts [h, rfl]
        exact (Finset.mem_sdiff.1 hl).2 (ho ▸ this ▸ h1)
      have hB : ∑ t' ∈ d.Mg, (if e'.1 = d.rep t' ∨ e'.2 = d.rep t' then
          k (d.rep t') - (s090leaves d.Lf d.α t').card * K1 else 0) =
          k e'.1 - (s090leaves d.Lf d.α t).card * K1 := by
        rw [Finset.sum_eq_single t]
        · simp only [he1, true_or, ↓reduceIte]
        · intro t' ht' hne
          refine if_neg fun h => ?_
          rcases h with h | h
          · exact hne (hd.rep_inj ht' ht (h.symm.trans he1))
          · have h' : u = d.rep t' := h
            exact huML (h' ▸ hd.leaves_ML ht' (hd.rep_mem ht'))
        · intro h; exact absurd ht h
      rw [hA, hB, zero_add]
    rw [hsum, hext]
    have hz := hk.rep t ht
    rw [← he1] at hz
    have hu1 : 1 ≤ k u := hk.small u hS2 huML
    have h3 : (d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e')).card * (K1 * k u) ≤
        (s090leaves d.Lf d.α t).card * K1 * k u := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcard)
    have h4 : (s090leaves d.Lf d.α t).card * K1 * k u + (k e'.1 -
        (s090leaves d.Lf d.α t).card * K1) ≤ k e'.1 * k u := by
      set m := (s090leaves d.Lf d.α t).card * K1
      obtain ⟨z, hz'⟩ := Nat.exists_eq_add_of_le hz
      rw [hz', Nat.add_sub_cancel_left]
      nlinarith
    omega
  · by_cases h2 : e'.2 ∈ d.ML
    · -- `e' = (u, rep t)`
      have hR : e'.2 ∈ d.Reps := by by_contra h; exact hn2 (Finset.mem_sdiff.2 ⟨h2, h⟩)
      obtain ⟨t, ht, he2, -⟩ := hd.reps_rep hR
      have hl2 : e'.2 ∈ s090leaves d.Lf d.α t := he2 ▸ hd.rep_mem ht
      obtain ⟨hr, hpd, -⟩ := hd.given_ML2 heG ht hl2
      set u := e'.1
      have huML : u ∉ d.ML := hd.pd_not_ML hpd
      have hfib : ∀ e ∈ d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e'),
          e.2 ∈ s090leaves d.Lf d.α t ∧ e.1 = u ∧ d.chg K1 k e = K1 * k u := by
        intro e he
        obtain ⟨heG', hpi⟩ := Finset.mem_filter.1 he
        have hpi1 : d.rh e.1 = u := congrArg Prod.fst hpi
        have hpi2 : d.rh e.2 = e'.2 := congrArg Prod.snd hpi
        have he2ML : e.2 ∈ d.ML := by
          by_contra h; rw [hd.rh_not_ML h] at hpi2; exact h (hpi2 ▸ h2)
        have he1ML : e.1 ∉ d.ML := fun h => huML (hpi1 ▸ hd.rh_ML h)
        rw [hd.rh_not_ML he1ML] at hpi1
        obtain ⟨hMg, hl⟩ := hd.ML_leaves he2ML
        have hαt : d.α e.2 = t := by
          simp only [S090Data.rh, he2ML, ↓reduceIte] at hpi2
          exact hd.rep_inj hMg ht (hpi2.trans he2)
        rw [hαt] at hl
        obtain ⟨hr', hpd', -⟩ := hd.given_ML2 heG' ht hl
        refine ⟨hl, hpi1, ?_⟩
        simp only [S090Data.chg, hr', hpi1, hpd, ↓reduceIte]
      have hcard : (d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e')).card ≤
          (s090leaves d.Lf d.α t).card := by
        refine Finset.card_le_card_of_injOn (fun e => e.2) (fun e he => (hfib e he).1) ?_
        intro e he e2 he2 h
        exact Prod.ext (((hfib e he).2.1).trans ((hfib e2 he2).2.1).symm) h
      have hsum : ∑ e ∈ d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e'), d.chg K1 k e =
          (d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e')).card * (K1 * k u) := by
        rw [Finset.sum_congr rfl fun e he => (hfib e he).2.2, Finset.sum_const, smul_eq_mul]
      have hext : d.extra K1 k e' = k e'.2 - (s090leaves d.Lf d.α t).card * K1 := by
        unfold S090Data.extra
        have hA : ∑ l ∈ d.Lf \ d.ML, (if d.rcv e' ∈ d.Pd ∧ s090other e' (d.rcv e') = l then
            k l - K1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun l hl => if_neg fun ⟨_, ho⟩ => ?_
          have : s090other e' (d.rcv e') = e'.2 := by
            rw [hr]; unfold s090other; split_ifs with h; exacts [rfl, absurd rfl h]
          exact (Finset.mem_sdiff.1 hl).2 (ho ▸ this ▸ h2)
        have hB : ∑ t' ∈ d.Mg, (if e'.1 = d.rep t' ∨ e'.2 = d.rep t' then
            k (d.rep t') - (s090leaves d.Lf d.α t').card * K1 else 0) =
            k e'.2 - (s090leaves d.Lf d.α t).card * K1 := by
          rw [Finset.sum_eq_single t]
          · simp only [he2, or_true, ↓reduceIte]
          · intro t' ht' hne
            refine if_neg fun h => ?_
            rcases h with h | h
            · have h' : u = d.rep t' := h
              exact huML (h' ▸ hd.leaves_ML ht' (hd.rep_mem ht'))
            · exact hne (hd.rep_inj ht' ht (h.symm.trans he2))
          · intro h; exact absurd ht h
        rw [hA, hB, zero_add]
      rw [hsum, hext]
      have hz := hk.rep t ht
      rw [← he2] at hz
      have hu1 : 1 ≤ k u := hk.small u hS1 huML
      have h3 : (d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e')).card * (K1 * k u) ≤
          (s090leaves d.Lf d.α t).card * K1 * k u := by
        rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcard)
      have h4 : (s090leaves d.Lf d.α t).card * K1 * k u + (k e'.2 -
          (s090leaves d.Lf d.α t).card * K1) ≤ k u * k e'.2 := by
        set m := (s090leaves d.Lf d.α t).card * K1
        obtain ⟨z, hz'⟩ := Nat.exists_eq_add_of_le hz
        rw [hz', Nat.add_sub_cancel_left]
        nlinarith
      omega
    · -- no end a merged leaf
      have hfib : d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e') ⊆ {e'} := by
        intro e he
        obtain ⟨-, hpi⟩ := Finset.mem_filter.1 he
        have hpi1 : d.rh e.1 = e'.1 := congrArg Prod.fst hpi
        have hpi2 : d.rh e.2 = e'.2 := congrArg Prod.snd hpi
        have he1 : e.1 ∉ d.ML := fun h => h1 (hpi1 ▸ hd.rh_ML h)
        have he2 : e.2 ∉ d.ML := fun h => h2 (hpi2 ▸ hd.rh_ML h)
        rw [hd.rh_not_ML he1] at hpi1
        rw [hd.rh_not_ML he2] at hpi2
        exact Finset.mem_singleton.2 (Prod.ext hpi1 hpi2)
      have hsum : ∑ e ∈ d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e'), d.chg K1 k e ≤
          d.chg K1 k e' :=
        (Finset.sum_le_sum_of_subset hfib).trans (by simp)
      have hB : ∑ t' ∈ d.Mg, (if e'.1 = d.rep t' ∨ e'.2 = d.rep t' then
          k (d.rep t') - (s090leaves d.Lf d.α t').card * K1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun t' ht' => if_neg fun h => ?_
        rcases h with h | h
        · exact h1 (h ▸ hd.leaves_ML ht' (hd.rep_mem ht'))
        · exact h2 (h ▸ hd.leaves_ML ht' (hd.rep_mem ht'))
      have hk1 := hk.small _ hS1 h1
      have hk2 := hk.small _ hS2 h2
      refine le_trans (Nat.add_le_add_right hsum _) ?_
      unfold S090Data.extra
      rw [hB, add_zero]
      rcases hd.rcv_ok e' heG with hL | ⟨hP, hF⟩
      · -- given to a leaf: the surplus is `0`
        have hA : ∑ l ∈ d.Lf \ d.ML, (if d.rcv e' ∈ d.Pd ∧ s090other e' (d.rcv e') = l then
            k l - K1 else 0) = 0 :=
          Finset.sum_eq_zero fun l _ => if_neg fun ⟨h, _⟩ => hd.lf_not_pd hL h
        rw [hA, add_zero]
        simp only [S090Data.chg, hd.lf_not_pd hL, ↓reduceIte]
        rcases hd.rcv_end e' heG with h | h <;> rw [h]
        · exact Nat.le_mul_of_pos_right _ hk2
        · exact Nat.le_mul_of_pos_left _ hk1
      · -- given to a paid point `u`, the other end `c` is forced
        rw [show d.chg K1 k e' = K1 * k (d.rcv e') by simp [S090Data.chg, hP]]
        set c := s090other e' (d.rcv e')
        have hcML : c ∉ d.ML := by
          rcases hd.rcv_end e' heG with h | h
          · have : c = e'.2 := by simp [c, s090other, h]
            rw [this]; exact h2
          · by_cases h' : d.rcv e' = e'.1
            · have : c = e'.2 := by simp [c, s090other, h']
              rw [this]; exact h2
            · have : c = e'.1 := by simp [c, s090other, h']
              rw [this]; exact h1
        have hkc : K1 ≤ k c := hk.forced c hF hcML
        have hA : ∑ l ∈ d.Lf \ d.ML, (if d.rcv e' ∈ d.Pd ∧ s090other e' (d.rcv e') = l then
            k l - K1 else 0) ≤ k c - K1 := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          refine le_trans (Finset.sum_le_sum fun l hl => ?_) (Finset.sum_le_card_nsmul _ _
            (k c - K1) fun _ _ => le_rfl) |>.trans ?_
          · have := (Finset.mem_filter.1 hl).2.2
            rw [← this]
          · rw [smul_eq_mul]
            have : ((d.Lf \ d.ML).filter fun l => d.rcv e' ∈ d.Pd ∧
                s090other e' (d.rcv e') = l).card ≤ 1 :=
              Finset.card_le_one.2 fun a ha b hb =>
                ((Finset.mem_filter.1 ha).2.2).symm.trans (Finset.mem_filter.1 hb).2.2
            calc _ ≤ 1 * (k c - K1) := Nat.mul_le_mul_right _ this
              _ = _ := one_mul _
        have hku : 1 ≤ k (d.rcv e') := by
          rcases hd.rcv_end e' heG with h | h <;> rw [h]
          · exact hk1
          · exact hk2
        -- `k_{e'.1} k_{e'.2} = k_u k_c`
        have hprod : k e'.1 * k e'.2 = k (d.rcv e') * k c := by
          rcases hd.rcv_end e' heG with h | h
          · have : c = e'.2 := by simp [c, s090other, h]
            rw [this, h]
          · by_cases h' : d.rcv e' = e'.1
            · have : c = e'.2 := by simp [c, s090other, h']
              rw [this, h']
            · have : c = e'.1 := by simp [c, s090other, h']
              rw [this, h, mul_comm]
        rw [hprod]
        obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hkc
        have : k c - K1 = z := by omega
        rw [this] at hA
        rw [hz]
        nlinarith

omit hd in
/-- A pair with exactly one end in `R0` determines that end's partner. -/
lemma one_end {R0 : Finset V} {e : V × V} {x y x' y' : V} (hx : x ∉ R0) (hy : y ∈ R0)
    (hx' : x' ∉ R0) (hy' : y' ∈ R0) (h1 : e = (x, y) ∨ e = (y, x))
    (h2 : e = (x', y') ∨ e = (y', x')) : x = x' := by
  rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> simp only [Prod.mk.injEq] at h
  · exact h.1
  · exact absurd (h.1 ▸ hy') hx
  · exact absurd (h.2 ▸ hy') hx
  · exact h.2

lemma own_inj : Set.InjOn d.own ↑((d.Lf \ d.ML) ∪ d.U) := by
  intro w hw w' hw' h
  rw [Finset.mem_coe] at hw hw'
  have hLU : ∀ v ∈ (d.Lf \ d.ML) ∪ d.U, v ∈ d.Lf ∪ d.U := fun v hv => by
    rcases Finset.mem_union.1 hv with h | h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.1 h).1
    · exact Finset.mem_union_right _ h
  have hm := hd.own_mem w (hLU w hw)
  have hm' := hd.own_mem w' (hLU w' hw')
  simp only [Finset.mem_union] at hw hw'
  rcases hw with hw | hw <;> rcases hw' with hw' | hw'
  · have hl := (Finset.mem_sdiff.1 hw).1
    have hl' := (Finset.mem_sdiff.1 hw').1
    exact one_end (hd.lf_R0 hl) (hd.leaf w hl) (hd.lf_R0 hl') (hd.leaf w' hl') hm (h ▸ hm')
  · exfalso
    have hl := (Finset.mem_sdiff.1 hw).1
    have hy := hd.leaf w hl
    rcases hm with e1 | e1 <;> rcases hm' with e2 | e2 <;> rw [e1, e2] at h <;>
      simp only [Prod.mk.injEq] at h
    · exact (hd.pend w' hw').2.1 (h.2 ▸ hy)
    · exact hd.u_R0 hw' (h.2 ▸ hy)
    · exact hd.u_R0 hw' (h.1 ▸ hy)
    · exact (hd.pend w' hw').2.1 (h.1 ▸ hy)
  · exfalso
    have hl := (Finset.mem_sdiff.1 hw').1
    have hy := hd.leaf w' hl
    rcases hm with e1 | e1 <;> rcases hm' with e2 | e2 <;> rw [e1, e2] at h <;>
      simp only [Prod.mk.injEq] at h
    · exact (hd.pend w hw).2.1 (h.2.symm ▸ hy)
    · exact hd.u_R0 hw (h.1.symm ▸ hy)
    · exact hd.u_R0 hw (h.2.symm ▸ hy)
    · exact (hd.pend w hw).2.1 (h.1.symm ▸ hy)
  · exact s088_own_inj hd.pend_noReturn d.own (fun u hu => hd.own_mem u
      (Finset.mem_union_right _ hu)) hw hw' h

lemma own_rep {t : V} (ht : t ∈ d.Mg) :
    d.own (d.rep t) = (d.rep t, t) ∨ d.own (d.rep t) = (t, d.rep t) := by
  have := hd.own_mem (d.rep t) (Finset.mem_union_left _ (Finset.mem_filter.1 (hd.rep_mem ht)).1)
  rwa [hd.rep_alpha ht] at this

lemma own_rep_inj : Set.InjOn (fun t => d.own (d.rep t)) d.Mg := by
  intro t ht t' ht' h
  have hl := (Finset.mem_filter.1 (hd.rep_mem ht)).1
  have hl' := (Finset.mem_filter.1 (hd.rep_mem ht')).1
  exact hd.rep_inj ht ht' (one_end (hd.lf_R0 hl) (hd.Mg_sub ht) (hd.lf_R0 hl')
    (hd.Mg_sub ht') (hd.own_rep ht) (by
    have h' : d.own (d.rep t) = d.own (d.rep t') := h
    rw [h']; exact hd.own_rep ht'))

/-- **The exponent**, split into the cycles, the own pairs, the representatives, the charges
of all given pairs and the surplus. -/
lemma expo {K1 : ℕ} {k : V → ℕ} (hk : d.Sizes RF S K1 k) :
    ∑ x ∈ d.R0, k x * k (d.σ x) + ∑ w ∈ (d.Lf \ d.ML) ∪ d.U, k w * k (d.α w) +
      ∑ t ∈ d.Mg, k (d.rep t) * k t + ∑ e ∈ d.Gv, d.chg K1 k e +
      ∑ e ∈ d.Dg, d.extra K1 k e ≤ ∑ e ∈ d.Dp RF, k e.1 * k e.2 := by
  set A := d.R0.image (s088pp RF d.σ)
  set B := ((d.Lf \ d.ML) ∪ d.U).image d.own
  set C := d.Mg.image (fun t => d.own (d.rep t))
  have hDp : d.Dp RF = A ∪ B ∪ C ∪ d.Dg := rfl
  have hA : ∀ e ∈ A, e.1 ∈ d.R0 ∧ e.2 ∈ d.R0 := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
    have hσ := (hd.cycles x hx).1
    rcases s088pp_mem RF d.σ x with h | h <;> rw [h] <;> exact ⟨by assumption, by assumption⟩
  have hLU : ∀ v ∈ (d.Lf \ d.ML) ∪ d.U, v ∈ d.Lf ∪ d.U ∧ v ∉ d.R0 ∧ v ∉ d.ML := fun v hv => by
    rcases Finset.mem_union.1 hv with h | h
    · exact ⟨Finset.mem_union_left _ (Finset.mem_sdiff.1 h).1,
        hd.lf_R0 (Finset.mem_sdiff.1 h).1, (Finset.mem_sdiff.1 h).2⟩
    · exact ⟨Finset.mem_union_right _ h, hd.u_R0 h,
        fun h' => hd.lf_not_u (hd.ML_lf h') h⟩
  have hB : ∀ e ∈ B, ∃ w ∈ (d.Lf \ d.ML) ∪ d.U, e = d.own w := by
    intro e he
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 he
    exact ⟨w, hw, rfl⟩
  have hdAB : Disjoint A B := Finset.disjoint_left.2 fun e h1 h2 => by
    obtain ⟨w, hw, rfl⟩ := hB e h2
    obtain ⟨-, hR, -⟩ := hLU w hw
    rcases hd.own_mem w (hLU w hw).1 with h | h <;> rw [h] at h1
    · exact hR (hA _ h1).1
    · exact hR (hA _ h1).2
  have hdABC : Disjoint (A ∪ B) C := Finset.disjoint_left.2 fun e h1 h2 => by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h2
    have hl := (Finset.mem_filter.1 (hd.rep_mem ht)).1
    rcases Finset.mem_union.1 h1 with h1 | h1
    · rcases hd.own_rep ht with h | h <;> rw [h] at h1
      · exact hd.lf_R0 hl (hA _ h1).1
      · exact hd.lf_R0 hl (hA _ h1).2
    · obtain ⟨w, hw, hwe⟩ := hB _ h1
      obtain ⟨hwLU, hwR, hwML⟩ := hLU w hw
      have hrML : d.rep t ∈ d.ML := hd.leaves_ML ht (hd.rep_mem ht)
      have htR := hd.Mg_sub ht
      rcases hd.own_mem w hwLU with e1 | e1 <;> rcases hd.own_rep ht with e2 | e2 <;>
        rw [e1, e2] at hwe <;> simp only [Prod.mk.injEq] at hwe
      · exact hwML (hwe.1 ▸ hrML)
      · exact hwR (hwe.1 ▸ htR)
      · exact hwR (hwe.2 ▸ htR)
      · exact hwML (hwe.2 ▸ hrML)
  have hdD : Disjoint (A ∪ B ∪ C) d.Dg := Finset.disjoint_left.2 fun e h1 h2 => by
    have heG := (Finset.mem_filter.1 h2).1
    obtain ⟨-, -, -, hnR, hnown⟩ := hd.given e heG
    rcases Finset.mem_union.1 h1 with h1 | h1
    · rcases Finset.mem_union.1 h1 with h1 | h1
      · exact hnR (hA e h1)
      · obtain ⟨w, hw, rfl⟩ := hB e h1
        exact hnown w (hLU w hw).1 rfl
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h1
      exact hnown _ (Finset.mem_union_left _ (Finset.mem_filter.1 (hd.rep_mem ht)).1) rfl
  -- the given pairs: charges and surplus
  have hG : ∑ e ∈ d.Gv, d.chg K1 k e + ∑ e ∈ d.Dg, d.extra K1 k e ≤
      ∑ e ∈ d.Dg, k e.1 * k e.2 := by
    rw [Finset.sum_fiberwise_of_maps_to (g := fun e => (d.rh e.1, d.rh e.2))
      (fun e he => hd.pi_mem he) (fun e => d.chg K1 k e) |>.symm, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun e he => hd.pair_le hk he
  rw [hDp, Finset.sum_union hdD, Finset.sum_union hdABC, Finset.sum_union hdAB,
    Finset.sum_image (fun x hx y hy h => s088_cp_inj RF hd.cycles hx hy h),
    Finset.sum_image (fun x hx y hy h => hd.own_inj hx hy h),
    Finset.sum_image (fun x hx y hy h => hd.own_rep_inj hx hy h)]
  have e1 : ∑ x ∈ d.R0, k (s088pp RF d.σ x).1 * k (s088pp RF d.σ x).2 =
      ∑ x ∈ d.R0, k x * k (d.σ x) := Finset.sum_congr rfl fun x _ => s088pp_mul RF d.σ k x
  have e2 : ∑ w ∈ (d.Lf \ d.ML) ∪ d.U, k (d.own w).1 * k (d.own w).2 =
      ∑ w ∈ (d.Lf \ d.ML) ∪ d.U, k w * k (d.α w) := by
    refine Finset.sum_congr rfl fun w hw => ?_
    rcases hd.own_mem w (hLU w hw).1 with h | h <;> rw [h]
    exact mul_comm _ _
  have e3 : ∑ t ∈ d.Mg, k (d.own (d.rep t)).1 * k (d.own (d.rep t)).2 =
      ∑ t ∈ d.Mg, k (d.rep t) * k t := by
    refine Finset.sum_congr rfl fun t ht => ?_
    rcases hd.own_rep ht with h | h <;> rw [h]
    exact mul_comm _ _
  rw [e1, e2, e3]
  omega

/-- The ends of a given pair are its receiving end and the other end. -/
lemma ends_given {e : V × V} (he : e ∈ d.Gv) :
    (e.1 = d.rcv e ∨ e.1 = s090other e (d.rcv e)) ∧
      (e.2 = d.rcv e ∨ e.2 = s090other e (d.rcv e)) := by
  unfold s090other
  rcases hd.rcv_end e he with h | h
  · rw [h]; simp
  · by_cases h' : e.2 = e.1
    · rw [h, if_pos h']; exact ⟨Or.inl h'.symm, Or.inl rfl⟩
    · rw [h, if_neg h']; exact ⟨Or.inr rfl, Or.inl rfl⟩

/-- The charges, grouped by the receiving end. -/
lemma chg_sum (K1 : ℕ) (k : V → ℕ) :
    ∑ e ∈ d.Gv, d.chg K1 k e =
      ∑ u ∈ d.Pd, d.dcnt u * (K1 * k u) + ∑ l ∈ d.Lf, d.dcnt l * k l := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := d.rcv) (t := d.Lf ∪ d.Pd) (fun e he => by
    rcases hd.rcv_ok e he with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ h.1), Finset.sum_union hd.disj_LP, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.sum_congr rfl fun e he => (by
      rw [S090Data.chg, (Finset.mem_filter.1 he).2, if_pos hu] :
        d.chg K1 k e = K1 * k u), Finset.sum_const, smul_eq_mul]
    rfl
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.sum_congr rfl fun e he => (by
      rw [S090Data.chg, (Finset.mem_filter.1 he).2, if_neg (hd.lf_not_pd hl)] :
        d.chg K1 k e = k l), Finset.sum_const, smul_eq_mul]
    rfl

/-- The surplus, grouped by tied leaves and representatives. -/
lemma extra_sum (K1 : ℕ) (k : V → ℕ) :
    ∑ l ∈ d.Lf \ d.ML, d.mcnt l * (k l - K1) +
      ∑ t ∈ d.Mg, d.J t * (k (d.rep t) - (s090leaves d.Lf d.α t).card * K1) ≤
    ∑ e ∈ d.Dg, d.extra K1 k e := by
  unfold S090Data.extra
  rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := d.Dg)]
  refine add_le_add (Finset.sum_le_sum fun l hl => ?_) (Finset.sum_le_sum fun t ht => ?_)
  · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    refine Nat.mul_le_mul_right _ (Finset.card_le_card fun e he => ?_)
    obtain ⟨heG, hP, ho⟩ := Finset.mem_filter.1 he
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨heG, ?_, ?_⟩, hP, ho⟩
    · have hrNR : d.rcv e ∉ d.NR := fun h => hd.pd_not_ML hP (Finset.mem_sdiff.1 h).1
      have hoNR : s090other e (d.rcv e) ∉ d.NR := fun h =>
        (Finset.mem_sdiff.1 hl).2 (ho ▸ (Finset.mem_sdiff.1 h).1)
      rcases (hd.ends_given heG).1 with h | h <;> rw [h] <;> assumption
    · have hrNR : d.rcv e ∉ d.NR := fun h => hd.pd_not_ML hP (Finset.mem_sdiff.1 h).1
      have hoNR : s090other e (d.rcv e) ∉ d.NR := fun h =>
        (Finset.mem_sdiff.1 hl).2 (ho ▸ (Finset.mem_sdiff.1 h).1)
      rcases (hd.ends_given heG).2 with h | h <;> rw [h] <;> assumption
  · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    refine Nat.mul_le_mul_right _ (Finset.card_le_card fun e he => ?_)
    obtain ⟨heG, hr⟩ := Finset.mem_filter.1 he
    have hrep : d.rep t ∉ d.NR := hd.reps_not_NR (Finset.mem_image_of_mem _ ht)
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨heG, ?_, ?_⟩, hr⟩
    · rcases hr with h | h
      · rw [h]; exact hrep
      · obtain ⟨-, hpd, -⟩ := hd.given_ML2 heG ht (h ▸ hd.rep_mem ht)
        exact fun h' => hd.pd_not_ML hpd (Finset.mem_sdiff.1 h').1
    · rcases hr with h | h
      · obtain ⟨-, hpd, -⟩ := hd.given_ML1 heG ht (h ▸ hd.rep_mem ht)
        exact fun h' => hd.pd_not_ML hpd (Finset.mem_sdiff.1 h').1
      · rw [h]; exact hrep

/-- **The exponent of `q`**, by points. -/
theorem expo_split {K1 : ℕ} {k : V → ℕ} (hk : d.Sizes RF S K1 k) :
    ∑ x ∈ d.R0, k x * k (d.σ x) + ∑ w ∈ (d.Lf \ d.ML) ∪ d.U, k w * k (d.α w) +
      ∑ t ∈ d.Mg, k (d.rep t) * k t + ∑ u ∈ d.Pd, d.dcnt u * (K1 * k u) +
      ∑ l ∈ d.Lf \ d.ML, d.dcnt l * k l + ∑ l ∈ d.Lf \ d.ML, d.mcnt l * (k l - K1) +
      ∑ t ∈ d.Mg, d.J t * (k (d.rep t) - (s090leaves d.Lf d.α t).card * K1) ≤
    ∑ e ∈ d.Dp RF, k e.1 * k e.2 := by
  have h1 := hd.expo hk
  have h2 := hd.chg_sum K1 k
  have h3 := hd.extra_sum K1 k
  have h4 : ∑ l ∈ d.Lf \ d.ML, d.dcnt l * k l ≤ ∑ l ∈ d.Lf, d.dcnt l * k l :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.zero_le _)
  omega

end S090Data.Valid

end Modal.Random
