import Maths.Random.S238Cls

/-!
# S238, part 4: the classes are good with probability near `1` (anticoncentration)

For fixed sets `D0`, `E0 ⊇ Em` and a fixed set `Ks ⊆ T` of `K`-points, under fair coins the
patterns `([u → r], [u → b])` of the points of `D0 ∪ E0 ∪ Ks` are independent and uniform.

`s238_pr_notConcF`: the conditions `s238_ConcF` (all twelve classes have at least `smin` points,
and no admissible `M` has `s(M)` strictly between `s₀` and `s₁`) fail with probability at most
`(12 smin + 32768 (s₁ - s₀)) · 2/w` if `16 w² ≤ |D0|, |E0 \ Em|, |Ks|` and `s₁ ≤ |Ks|`.

This is the book's (S4) "by the local limit theorem", with the elementary substitute of
Theorem 230 in Lean (`s230_ac_pat`): the size of a union of classes of one kind that is neither
empty nor everything takes each value with probability at most `2/w`; the classes of the other
kinds are conditioned on (`s238_ac_sum`). An `M` that is trivial on each kind and admissible
misses no `D`- or `E`-class, so `s(M) ≤ 3` or `s(M) ≥ |Ks|`.
-/

namespace Modal.S238

open Finset Modal.Random Modal.S230 Modal.S234

local notation "Dep" => Modal.Random.DependsOn

variable {n : ℕ} {D0 E0 Em : Finset (Fin n)} {r c b : Fin n}

/-- The size of a union of classes of `P` plus a number that does not depend on the coins of
`P`. -/
lemma s238_ac_sum (hrb : r ≠ b) (P : Finset (Fin n)) (f : Bool × Bool → Bool)
    (h1 : ∃ i, f i = true) (h0 : ∃ i, f i = false) {w : ℕ} (hw : 0 < w)
    (hP : 16 * w ^ 2 ≤ P.card) (e : s234_St n → ℕ)
    (he : ∀ x x' : s234_St n, (∀ c' : Fin n × Fin n, c'.1 ∉ P → x c' = x' c') → e x = e x')
    (s : ℕ) :
    pr (1 / 2) (fun x : s234_St n =>
      (P.filter fun u => f (s230_pat r b x u) = true).card + e x = s) ≤ 2 / w := by
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  have hF : ∀ a : ℕ, Dep (fun x : s234_St n =>
      (P.filter fun u => f (s230_pat r b x u) = true).card + a = s)
      {c' : Fin n × Fin n | c'.1 ∉ P}ᶜ := by
    intro a x x' h
    have : (P.filter fun u => f (s230_pat r b x u) = true) =
        P.filter fun u => f (s230_pat r b x' u) = true := by
      refine filter_congr fun u hu => ?_
      unfold s230_pat
      rw [h (u, r) (fun hn => hn hu), h (u, b) (fun hn => hn hu)]
    change _ + a = s ↔ _ + a = s
    rw [this]
  have hc := pr_condition (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (K := {c' : Fin n × Fin n | c'.1 ∉ P}) e (fun x x' h => he x x' fun c' hc' => h c' hc')
    (fun _ => True)
    (fun a x => (P.filter fun u => f (s230_pat r b x u) = true).card + a = s) hF
    (ε := 2 / w) (by positivity) (fun a _ => by
      refine (pr_mono (by norm_num) (by norm_num) (B := fun x : s234_St n =>
        (P.filter fun u => f (s230_pat r b x u) = true).card = s - a) fun x hx => by
          omega).trans ?_
      exact s230_ac_pat P hrb f h1 h0 hw hP _)
  refine le_trans (le_of_eq (pr_congr fun x => ?_)) hc
  simp

/-- A class of `P` has exactly `j` points with probability at most `2/w`. -/
lemma s238_ac_class (hrb : r ≠ b) (P : Finset (Fin n)) (i : Bool × Bool) {w : ℕ} (hw : 0 < w)
    (hP : 16 * w ^ 2 ≤ P.card) (j : ℕ) :
    pr (1 / 2) (fun x : s234_St n => (P.filter fun u => s230_pat r b x u = i).card = j) ≤
      2 / w := by
  have h := s230_ac_pat P hrb (fun p => decide (p = i)) ⟨i, by simp⟩
    ⟨(!i.1, i.2), by
      simp only [decide_eq_false_iff_not]
      intro h
      have := congrArg Prod.fst h
      simp at this⟩ hw hP j
  refine le_trans (le_of_eq (pr_congr fun x => ?_)) h
  have : (P.filter fun u => s230_pat r b x u = i) =
      P.filter fun u => decide (s230_pat r b x u = i) = true :=
    filter_congr fun u _ => by simp
  rw [this]

lemma s238_cls_congr {Ks : Finset (Fin n)} {x x' : s234_St n} {q : Fin n}
    (h1 : x (q, r) = x' (q, r)) (h2 : x (q, b) = x' (q, b)) :
    s238_cls D0 E0 r c b Ks x q = s238_cls D0 E0 r c b Ks x' q := by
  unfold s238_cls s230_pat
  rw [h1, h2]

lemma s238_card_filter_split {P Q : Finset (Fin n)} (hPQ : P ⊆ Q) (p : Fin n → Prop)
    [DecidablePred p] :
    (Q.filter p).card = (P.filter p).card + ((Q \ P).filter p).card := by
  rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff), ← filter_union,
    union_sdiff_of_subset hPQ]

/-- `M` is not trivial on one of the three kinds of classes. -/
def s238_Nc (M : s238_Lab) : Prop :=
  ((∃ i, M (.d i) = true) ∧ ∃ i, M (.d i) = false) ∨
  ((∃ i, M (.e i) = true) ∧ ∃ i, M (.e i) = false) ∨
  ((∃ i, M (.k i) = true) ∧ ∃ i, M (.k i) = false)

/-- `s(M)` takes each value with probability at most `2/w`, for `M` not trivial. -/
lemma s238_pr_sG_le (hc : s238_Cf D0 E0 r c b) {Ks : Finset (Fin n)}
    (hKs : Ks ⊆ s238_T D0 E0 r c b) {w : ℕ} (hw : 0 < w) (hD : 16 * w ^ 2 ≤ D0.card)
    (hE : 16 * w ^ 2 ≤ E0.card) (hK : 16 * w ^ 2 ≤ Ks.card) (M : s238_Lab) (s : ℕ) :
    pr (1 / 2) (fun x : s234_St n => s238_Nc M ∧
      s238_sG (s238_Q D0 E0 r c b Ks) (s238_cls D0 E0 r c b Ks x) M = s) ≤ 2 / w := by
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  by_cases hM : s238_Nc M
  swap
  · rw [pr_congr fun x => (by simp [hM] : (s238_Nc M ∧
      s238_sG (s238_Q D0 E0 r c b Ks) (s238_cls D0 E0 r c b Ks x) M = s) ↔ False), pr_false]
    positivity
  -- the general step for a set `P ⊆ Q` whose points have the class `g (pat)`
  have key : ∀ (P : Finset (Fin n)) (g : Bool × Bool → s238_C),
      P ⊆ s238_Q D0 E0 r c b Ks →
      (∀ (x : s234_St n), ∀ u ∈ P, s238_cls D0 E0 r c b Ks x u = g (s230_pat r b x u)) →
      16 * w ^ 2 ≤ P.card → (∃ i, M (g i) = true) → (∃ i, M (g i) = false) →
      pr (1 / 2) (fun x : s234_St n =>
        s238_sG (s238_Q D0 E0 r c b Ks) (s238_cls D0 E0 r c b Ks x) M = s) ≤ 2 / w := by
    intro P g hPQ hcl hP h1 h0
    have h := s238_ac_sum hc.hrb P (fun p => M (g p)) h1 h0 hw hP
      (fun x => ((s238_Q D0 E0 r c b Ks \ P).filter fun q =>
        M (s238_cls D0 E0 r c b Ks x q) = true).card)
      (fun x x' hx => by
        congr 1
        refine filter_congr fun q hq => ?_
        have hqP : q ∉ P := (mem_sdiff.1 hq).2
        rw [s238_cls_congr (hx (q, r) hqP) (hx (q, b) hqP)]) s
    refine le_trans (le_of_eq (pr_congr fun x => ?_)) h
    unfold s238_sG
    rw [s238_card_filter_split hPQ]
    have : (P.filter fun q => M (s238_cls D0 E0 r c b Ks x q) = true) =
        P.filter fun u => M (g (s230_pat r b x u)) = true :=
      filter_congr fun u hu => by rw [hcl x u hu]
    rw [this]
  have hpr : ∀ x : s234_St n, (s238_Nc M ∧
      s238_sG (s238_Q D0 E0 r c b Ks) (s238_cls D0 E0 r c b Ks x) M = s) ↔
      s238_sG (s238_Q D0 E0 r c b Ks) (s238_cls D0 E0 r c b Ks x) M = s := fun x => by
    simp [hM]
  rw [pr_congr hpr]
  rcases hM with ⟨h1, h0⟩ | ⟨h1, h0⟩ | ⟨h1, h0⟩
  · exact key D0 .d (fun u hu => s238_mem_Q.2 (Or.inl hu))
      (fun x u hu => s238_cls_D hc hu) hD h1 h0
  · exact key E0 .e (fun u hu => s238_mem_Q.2 (Or.inr (Or.inl hu)))
      (fun x u hu => s238_cls_E hc hu) hE h1 h0
  · exact key Ks .k (fun u hu => mem_union_right _ hu)
      (fun x u hu => s238_cls_K hKs hu) hK h1 h0

/-- **The classes are good with probability near 1**, for a fixed set of `K`-points. -/
theorem s238_pr_notConcF (hc : s238_Cf D0 E0 r c b) {Ks : Finset (Fin n)}
    (hKs : Ks ⊆ s238_T D0 E0 r c b) {w smin h1 s0 s1 : ℕ} (hw : 0 < w)
    (hD : 16 * w ^ 2 ≤ D0.card) (hE : 16 * w ^ 2 ≤ (E0 \ Em).card)
    (hK : 16 * w ^ 2 ≤ Ks.card) (hK1 : Ks.card ≤ h1) (hKs1 : s1 ≤ Ks.card) (hs0 : 3 ≤ s0)
    (hsmin : 1 ≤ smin) :
    pr (1 / 2) (fun x : s234_St n => ¬ s238_ConcF D0 E0 Em r c b smin h1 s0 s1 Ks x) ≤
      (12 * (smin : ℝ) + 32768 * ((s1 - s0 : ℕ) : ℝ)) * (2 / w) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  have hE' : 16 * w ^ 2 ≤ E0.card := hE.trans (card_le_card sdiff_subset)
  set Q := s238_Q D0 E0 r c b Ks with hQ
  have hsplit : ∀ x : s234_St n, ¬ s238_ConcF D0 E0 Em r c b smin h1 s0 s1 Ks x →
      ((∃ i ∈ (univ : Finset (Bool × Bool)), ∃ j ∈ range smin,
          ((E0 \ Em).filter fun u => s230_pat r b x u = i).card = j) ∨
        (∃ i ∈ (univ : Finset (Bool × Bool)), ∃ j ∈ range smin,
          (D0.filter fun u => s230_pat r b x u = i).card = j) ∨
        (∃ i ∈ (univ : Finset (Bool × Bool)), ∃ j ∈ range smin,
          (Ks.filter fun u => s230_pat r b x u = i).card = j)) ∨
      ∃ M ∈ (univ : Finset s238_Lab), ∃ s ∈ Ioo s0 s1,
        s238_Nc M ∧ s238_sG Q (s238_cls D0 E0 r c b Ks x) M = s := by
    intro x hx
    by_cases hE1 : ∀ i, smin ≤ ((E0 \ Em).filter fun e => s230_pat r b x e = i).card
    swap
    · push Not at hE1
      obtain ⟨i, hi⟩ := hE1
      exact Or.inl (Or.inl ⟨i, mem_univ _, _, mem_range.2 hi, rfl⟩)
    by_cases hD1 : ∀ i, smin ≤ (D0.filter fun e => s230_pat r b x e = i).card
    swap
    · push Not at hD1
      obtain ⟨i, hi⟩ := hD1
      exact Or.inl (Or.inr (Or.inl ⟨i, mem_univ _, _, mem_range.2 hi, rfl⟩))
    by_cases hK1' : ∀ i, smin ≤ (Ks.filter fun e => s230_pat r b x e = i).card
    swap
    · push Not at hK1'
      obtain ⟨i, hi⟩ := hK1'
      exact Or.inl (Or.inr (Or.inr ⟨i, mem_univ _, _, mem_range.2 hi, rfl⟩))
    right
    have hKG : ¬ s238_KG Q (s238_cls D0 E0 r c b Ks x) s0 s1 :=
      fun h => hx ⟨hE1, hD1, hK1', hK1, h⟩
    -- the classes are non-empty
    have hwit : ∀ (P : Finset (Fin n)) (i : Bool × Bool),
        smin ≤ (P.filter fun e => s230_pat r b x e = i).card →
        ∃ u ∈ P, s230_pat r b x u = i := by
      intro P i h
      have : 0 < (P.filter fun e => s230_pat r b x e = i).card := by omega
      obtain ⟨u, hu⟩ := card_pos.1 this
      exact ⟨u, (mem_filter.1 hu).1, (mem_filter.1 hu).2⟩
    have hne : ∀ i, ∃ d ∈ Q, s238_cls D0 E0 r c b Ks x d = i := by
      rintro (_ | _ | _ | i | i | i)
      · exact ⟨r, s238_mem_Q.2 (by simp), s238_cls_r⟩
      · exact ⟨c, s238_mem_Q.2 (by simp), s238_cls_c hc⟩
      · exact ⟨b, s238_mem_Q.2 (by simp), s238_cls_b hc⟩
      · obtain ⟨u, hu, hi⟩ := hwit D0 i (hD1 i)
        exact ⟨u, s238_mem_Q.2 (Or.inl hu), by rw [s238_cls_D hc hu, hi]⟩
      · obtain ⟨u, hu, hi⟩ := hwit (E0 \ Em) i (hE1 i)
        have hu' := (mem_sdiff.1 hu).1
        exact ⟨u, s238_mem_Q.2 (Or.inr (Or.inl hu')), by rw [s238_cls_E hc hu', hi]⟩
      · obtain ⟨u, hu, hi⟩ := hwit Ks i (hK1' i)
        exact ⟨u, mem_union_right _ hu, by rw [s238_cls_K hKs hu, hi]⟩
    have h3 : ¬ ∀ M, s238_admL M → s238_sG Q (s238_cls D0 E0 r c b Ks x) M ≤ s0 ∨
        s1 ≤ s238_sG Q (s238_cls D0 E0 r c b Ks x) M := fun h3 => hKG ⟨hne, h3⟩
    push Not at h3
    obtain ⟨M, hadm, hs0', hs1'⟩ := h3
    refine ⟨M, mem_univ _, _, mem_Ioo.2 ⟨hs0', hs1'⟩, ?_, rfl⟩
    by_contra hnc
    unfold s238_Nc at hnc
    push Not at hnc
    obtain ⟨hd, he, hk⟩ := hnc
    have hMd : ∀ i, M (.d i) = false := fun i => by
      by_contra hi
      obtain ⟨i0, hi0⟩ := hadm.1
      exact absurd hi0 (by simpa using hd ⟨i, by simpa using hi⟩ i0)
    have hMe : ∀ i, M (.e i) = false := fun i => by
      by_contra hi
      obtain ⟨i0, hi0⟩ := hadm.2
      exact absurd hi0 (by simpa using he ⟨i, by simpa using hi⟩ i0)
    by_cases hMk : ∃ i, M (.k i) = true
    · -- `M` contains all `K`-classes
      have hall : ∀ i, M (.k i) = true := fun i => by simpa using hk hMk i
      have hsub : Ks ⊆ Q.filter fun d => M (s238_cls D0 E0 r c b Ks x d) = true := fun u hu =>
        mem_filter.2 ⟨mem_union_right _ hu, by rw [s238_cls_K hKs hu]; exact hall _⟩
      have := card_le_card hsub
      unfold s238_sG at hs1'
      omega
    · -- `M` contains no class but single points
      push Not at hMk
      have hsub : (Q.filter fun d => M (s238_cls D0 E0 r c b Ks x d) = true) ⊆ {r, c, b} := by
        intro u hu
        obtain ⟨huQ, hMu⟩ := mem_filter.1 hu
        rcases s238_mem_Q.1 huQ with h | h | h | h | h | h
        · rw [s238_cls_D hc h, hMd] at hMu; cases hMu
        · rw [s238_cls_E hc h, hMe] at hMu; cases hMu
        · simp [h]
        · simp [h]
        · simp [h]
        · rw [s238_cls_K hKs h] at hMu
          exact absurd hMu (by simpa using hMk _)
      have h1 := card_le_card hsub
      have h2 : ({r, c, b} : Finset (Fin n)).card ≤ 3 := card_le_three
      unfold s238_sG at hs0'
      omega
  refine (pr_mono hp hp1 hsplit).trans ((pr_or_le hp hp1 _ _).trans ?_)
  have hsize : ∀ (P : Finset (Fin n)), 16 * w ^ 2 ≤ P.card →
      pr (1 / 2) (fun x : s234_St n => ∃ i ∈ (univ : Finset (Bool × Bool)), ∃ j ∈ range smin,
        (P.filter fun u => s230_pat r b x u = i).card = j) ≤ 4 * (smin : ℝ) * (2 / w) := by
    intro P hP
    refine (pr_exists_le hp hp1 _ _).trans ?_
    have h1 : ∀ i ∈ (univ : Finset (Bool × Bool)),
        pr (1 / 2) (fun x : s234_St n => ∃ j ∈ range smin,
          (P.filter fun u => s230_pat r b x u = i).card = j) ≤ (smin : ℝ) * (2 / w) := by
      intro i _
      refine (pr_exists_le hp hp1 _ _).trans ?_
      refine (Finset.sum_le_sum fun j _ => s238_ac_class hc.hrb P i hw hP j).trans (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul, card_range]
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have : ((univ : Finset (Bool × Bool)).card : ℝ) = 4 := by simp [Finset.card_univ]
    rw [this]; ring
  have hwin : pr (1 / 2) (fun x : s234_St n => ∃ M ∈ (univ : Finset s238_Lab),
      ∃ s ∈ Ioo s0 s1, s238_Nc M ∧ s238_sG Q (s238_cls D0 E0 r c b Ks x) M = s) ≤
      32768 * ((s1 - s0 : ℕ) : ℝ) * (2 / w) := by
    refine (pr_exists_le hp hp1 _ _).trans ?_
    have hM : ∀ M ∈ (univ : Finset s238_Lab),
        pr (1 / 2) (fun x : s234_St n => ∃ s ∈ Ioo s0 s1,
          s238_Nc M ∧ s238_sG Q (s238_cls D0 E0 r c b Ks x) M = s) ≤
          ((s1 - s0 : ℕ) : ℝ) * (2 / w) := by
      intro M _
      refine (pr_exists_le hp hp1 _ _).trans ?_
      refine (Finset.sum_le_sum fun s _ => s238_pr_sG_le hc hKs hw hD hE' hK M s).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioo]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (by omega : s1 - s0 - 1 ≤ s1 - s0)
    refine (Finset.sum_le_sum hM).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, s238_card_lab]
    push_cast; ring
  have h3 := (pr_or_le hp hp1 _ _).trans (add_le_add (hsize (E0 \ Em) hE)
    ((pr_or_le hp hp1 _ _).trans (add_le_add (hsize D0 hD) (hsize Ks hK))))
  refine (add_le_add h3 hwin).trans (le_of_eq ?_)
  ring

end Modal.S238
