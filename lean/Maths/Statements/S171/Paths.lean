import Maths.Statements.S171.Main
import Maths.Random.PathStages

/-!
# S171: the frames `P_k` are present (note, Theorem "paths"; monograph S85(a) for paths)

The frame `P_k` (`Pk k` on `Option (Fin k)`, `none` the central point `x`, `some i` the point
`u_{i+1}`) has all arrows except `u_i → u_{i+1}`. **Theorem** (`Pk_present`): for `0 < p < 1` and
`k ≥ 1` the random frame maps onto `P_k` with probability tending to `1`.

## The proof (the note's staged construction)

Split `Fin n` by residues mod `k + 1` into parts `W_0, …, W_k` (`part`), each with at least
`n/(2(k+1))` points. With `missed a W x` the points of `W` that receive no arrow from `a`, put
`Q_0 = ∅` and, for `i = 1, …, k` (`chain`):
* if `i < k`, `Q_i` is a `ρ_i`-subset of `D_i = missed Q_{i-1} W_i` that every point outside
  `Q_{i-1}` hits (chosen when one exists, `pick`);
* `Q_k = D_k`.
The block of `x` is the rest, `A`. It contains `W_0`, so (P1) for `A` holds once every point has
an arrow into `W_0`; and (P2) for `Q_i` holds once stage `i` succeeds, since `Q_i ⊆ D_i` receives
no arrow from `Q_{i-1}` (`mapsOnto_of_stages`).

Stage `i` looks only at arrows ending in `W_i`, and `Q_{i-1}` is determined by arrows ending in
`W_1, …, W_{i-1}` (`chain_congr`). So by `pr_condition` the probability that stage `i` fails
although `|Q_{i-1}| = ρ_{i-1}` is at most its largest value for a fixed set `a` of that size
(`pr_stage_le`), which `stage_cover` (`i < k`) and `stage_last` (`i = k`) bound by `2/L + ε` and
`2/L + 1/n`. A union bound over the `k` stages and the event for `W_0` gives
`Pr(no surjective p-morphism) ≤ n q^{|W_0|} + k (2/L + ε + 1/n)` (`prob_not_maps_le`).

## Constants

With `q = 1 - p`, `L = log_{1/q} n`, `c = 16(k+1)` (so `c σ = 8` for `σ = 1/(2(k+1))`):
`g_0 = c`, `g_{j+1} = c κ_j`, `κ_j = e^{(g_j + 2)/q}` (`gm`, `kp`); stage `i < k` uses
`γ_i = g_{k-1-i}` and `κ_i = κ_{k-1-i}`, as in the note. Then `σ γ_{i-1} = 8 κ_i` for `2 ≤ i < k`
and `σ γ_{k-1} = 8`, which is what the lower tail of `|D_i|` needs
(`2⌈κ_i L⌉ ≤ |W_i| q^{ρ_{i-1}}`). The note's Chernoff bound is replaced by Chebyshev
(`pr_card_missed_lt`), and its `D_i` of size between `2κ_iL` and `L²` by a subset of size
`⌈κ_i L⌉` of `D_i` (inside `stage_cover`).
-/

namespace Modal.Paths

open Modal Modal.Random Finset Filter Topology

/-! ## The construction -/

/-- The part `W_i`: the points with residue `i` mod `k + 1`. -/
def part (k n i : ℕ) : Finset (Fin n) := univ.filter fun v => v.val % (k + 1) = i

lemma mem_part {k n i : ℕ} {v : Fin n} : v ∈ part k n i ↔ v.val % (k + 1) = i := by
  simp [part]

open Classical in
/-- A set with property `P`, if there is one (otherwise `∅`). -/
noncomputable def pick {α : Type*} (P : Finset α → Prop) : Finset α :=
  if h : ∃ Q, P Q then h.choose else ∅

lemma pick_spec {α : Type*} {P : Finset α → Prop} (h : ∃ Q, P Q) : P (pick P) := by
  unfold pick
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

lemma pick_or {α : Type*} (P : Finset α → Prop) : P (pick P) ∨ pick P = ∅ := by
  by_cases h : ∃ Q, P Q
  · exact Or.inl (pick_spec h)
  · right; unfold pick; split_ifs; rfl

variable {k n : ℕ}

/-- `Q` is a good next set after `a`: inside `D`, of size `ρ`, hit by every point outside `a`. -/
def Good (a D : Finset (Fin n)) (ρ : ℕ) (x : Fin n × Fin n → Bool) (Q : Finset (Fin n)) :
    Prop :=
  Q ⊆ D ∧ Q.card = ρ ∧ ∀ s ∉ a, ∃ v ∈ Q, x (s, v) = true

/-- The sets `Q_0 = ∅, Q_1, …, Q_k`. -/
noncomputable def chain (k n : ℕ) (ρs : ℕ → ℕ) (x : Fin n × Fin n → Bool) : ℕ → Finset (Fin n)
  | 0 => ∅
  | i + 1 =>
    if i + 1 < k then
      pick (Good (chain k n ρs x i) (missed (chain k n ρs x i) (part k n (i + 1)) x)
        (ρs (i + 1)) x)
    else missed (chain k n ρs x i) (part k n (i + 1)) x

/-- Stage `i` fails, starting from `a`. -/
def Fail (k n : ℕ) (ρs : ℕ → ℕ) (i : ℕ) (a : Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    Prop :=
  if i < k then ¬ ∃ Q, Good a (missed a (part k n i) x) (ρs i) x Q
  else ¬ ∀ s ∉ a, ∃ v ∈ missed a (part k n i) x, x (s, v) = true

variable {ρs : ℕ → ℕ} {x : Fin n × Fin n → Bool}

@[simp] lemma chain_zero : chain k n ρs x 0 = ∅ := rfl

lemma chain_succ_lt {i : ℕ} (h : i + 1 < k) :
    chain k n ρs x (i + 1) =
      pick (Good (chain k n ρs x i) (missed (chain k n ρs x i) (part k n (i + 1)) x)
        (ρs (i + 1)) x) := by
  rw [chain, ite_eq_left_of_eq_true _ _ (eq_true h)]

lemma chain_succ_ge {i : ℕ} (h : ¬ i + 1 < k) :
    chain k n ρs x (i + 1) = missed (chain k n ρs x i) (part k n (i + 1)) x := by
  rw [chain, ite_eq_right_of_eq_false _ _ (eq_false h)]

lemma chain_subset_missed (i : ℕ) :
    chain k n ρs x (i + 1) ⊆ missed (chain k n ρs x i) (part k n (i + 1)) x := by
  by_cases h : i + 1 < k
  · rw [chain_succ_lt h]
    rcases pick_or (Good (chain k n ρs x i) (missed (chain k n ρs x i) (part k n (i + 1)) x)
      (ρs (i + 1)) x) with hg | he
    · exact hg.1
    · rw [he]; exact Finset.empty_subset _
  · rw [chain_succ_ge h]

lemma chain_subset_part (i : ℕ) : chain k n ρs x (i + 1) ⊆ part k n (i + 1) :=
  (chain_subset_missed i).trans (missed_subset _ _ _)

/-- No arrow from `Q_i` into `Q_{i+1}`. -/
lemma chain_no_arrow {i : ℕ} {u v : Fin n} (hu : u ∈ chain k n ρs x i)
    (hv : v ∈ chain k n ρs x (i + 1)) : x (u, v) = false := by
  have := chain_subset_missed i hv
  simp only [missed, Finset.mem_filter] at this
  exact this.2 u hu

/-- The stages succeed: every `Q_{i-1}` has its size, and every point outside `Q_{i-1}` hits
`Q_i`. -/
lemma chain_hits (h0 : ρs 0 = 0)
    (hst : ∀ i ∈ Icc 1 k, ¬ ((chain k n ρs x (i - 1)).card = ρs (i - 1) ∧
      Fail k n ρs i (chain k n ρs x (i - 1)) x)) :
    ∀ j, j + 1 ≤ k → (chain k n ρs x j).card = ρs j ∧
      ∀ s ∉ chain k n ρs x j, ∃ v ∈ chain k n ρs x (j + 1), x (s, v) = true := by
  have hstep : ∀ j, j + 1 ≤ k → (chain k n ρs x j).card = ρs j →
      ((j + 1 < k → (chain k n ρs x (j + 1)).card = ρs (j + 1)) ∧
      ∀ s ∉ chain k n ρs x j, ∃ v ∈ chain k n ρs x (j + 1), x (s, v) = true) := by
    intro j hj hc
    have hnf := hst (j + 1) (Finset.mem_Icc.2 ⟨by omega, hj⟩)
    simp only [Nat.add_sub_cancel] at hnf
    have hnf' : ¬ Fail k n ρs (j + 1) (chain k n ρs x j) x := fun h => hnf ⟨hc, h⟩
    by_cases hlt : j + 1 < k
    · rw [Fail, ite_eq_left_of_eq_true _ _ (eq_true hlt), not_not] at hnf'
      have hg := pick_spec hnf'
      rw [← chain_succ_lt hlt] at hg
      exact ⟨fun _ => hg.2.1, hg.2.2⟩
    · rw [Fail, ite_eq_right_of_eq_false _ _ (eq_false hlt), not_not] at hnf'
      refine ⟨fun h => absurd h hlt, fun s hs => ?_⟩
      obtain ⟨v, hv, hx⟩ := hnf' s hs
      exact ⟨v, by rw [chain_succ_ge hlt]; exact hv, hx⟩
  intro j
  induction j with
  | zero => intro hj; exact ⟨by simp [h0], (hstep 0 hj (by simp [h0])).2⟩
  | succ j ih =>
    intro hj
    have hc := (hstep j (by omega) (ih (by omega)).1).1 (by omega)
    exact ⟨hc, (hstep (j + 1) hj hc).2⟩

/-! ## The p-morphism -/

/-- The map onto `P_k`: `Q_{i+1} ↦ some i`, the rest to `none`. -/
noncomputable def toPk (k n : ℕ) (ρs : ℕ → ℕ) (x : Fin n × Fin n → Bool) (v : Fin n) :
    Option (Fin k) :=
  open Classical in
  if h : 1 ≤ v.val % (k + 1) ∧ v ∈ chain k n ρs x (v.val % (k + 1)) then
    some ⟨v.val % (k + 1) - 1, by have := Nat.mod_lt v.val (by omega : 0 < k + 1); omega⟩
  else none

lemma toPk_eq_some {v : Fin n} {j : Fin k} :
    toPk k n ρs x v = some j ↔ v ∈ chain k n ρs x (j.val + 1) := by
  unfold toPk
  constructor
  · intro h
    split_ifs at h with hc
    · simp only [Option.some.injEq, Fin.ext_iff] at h
      rw [← h, Nat.sub_add_cancel hc.1]
      exact hc.2
  · intro hv
    have hp := mem_part.1 (chain_subset_part _ hv)
    rw [dite_eq_left_of_eq_true (eq_true ⟨by omega, by rw [hp]; exact hv⟩)]
    simp only [Option.some.injEq, Fin.ext_iff]
    omega

lemma toPk_eq_none {v : Fin n} (hv : v ∈ part k n 0) : toPk k n ρs x v = none := by
  unfold toPk
  rw [dite_eq_right_of_eq_false (eq_false ?_)]
  rw [mem_part.1 hv]
  omega

/-- **The deterministic step**: if every point has an arrow into `W_0` and no stage fails, then
`toPk` is a surjective p-morphism onto `P_k`. -/
theorem mapsOnto_of_stages (hn : 0 < n) (h0 : ρs 0 = 0)
    (hA : ∀ s, ∃ v ∈ part k n 0, x (s, v) = true)
    (hst : ∀ i ∈ Icc 1 k, ¬ ((chain k n ρs x (i - 1)).card = ρs (i - 1) ∧
      Fail k n ρs i (chain k n ρs x (i - 1)) x)) :
    MapsOnto (rel fun u v => x (u, v)) (Pk k) := by
  have hh := chain_hits h0 hst
  have hz : (⟨0, hn⟩ : Fin n) ∈ part k n 0 := mem_part.2 (by simp)
  -- the point `0` lies in no `Q_j`
  have hz' : ∀ j : Fin k, (⟨0, hn⟩ : Fin n) ∉ chain k n ρs x j.val := by
    intro j hj
    rcases Nat.eq_zero_or_pos j.val with h | h
    · rw [h] at hj; simp at hj
    · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
      rw [hi] at hj
      have := mem_part.1 (chain_subset_part _ hj)
      simp at this
  refine ⟨toPk k n ρs x, fun t => ?_, ⟨fun u v huv => ?_, fun u t ht => ?_⟩⟩
  · -- surjective
    rcases t with _ | j
    · exact ⟨⟨0, hn⟩, toPk_eq_none hz⟩
    · obtain ⟨v, hv, _⟩ := (hh j.val (by omega)).2 ⟨0, hn⟩ (hz' j)
      exact ⟨v, toPk_eq_some.2 hv⟩
  · -- forth
    rcases hfu : toPk k n ρs x u with _ | i
    · simp [Pk]
    rcases hfv : toPk k n ρs x v with _ | j
    · simp [Pk]
    simp only [Pk]
    intro hji
    have hu := toPk_eq_some.1 hfu
    have hv := toPk_eq_some.1 hfv
    rw [hji] at hv
    have := chain_no_arrow hu hv
    simp only [rel] at huv
    rw [huv] at this
    exact Bool.noConfusion this
  · -- back
    rcases t with _ | j
    · obtain ⟨v, hv, hx⟩ := hA u
      exact ⟨v, hx, toPk_eq_none hv⟩
    · have hu : u ∉ chain k n ρs x j.val := by
        intro hu
        rcases Nat.eq_zero_or_pos j.val with h | h
        · rw [h] at hu; simp at hu
        · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
          have hi' : i < k := by omega
          have hfu : toPk k n ρs x u = some ⟨i, hi'⟩ :=
            toPk_eq_some.2 (by rw [show i + 1 = j.val by omega]; exact hu)
          rw [hfu] at ht
          simp only [Pk] at ht
          exact ht (by omega)
      obtain ⟨v, hv, hx⟩ := (hh j.val (by omega)).2 u hu
      exact ⟨v, hx, toPk_eq_some.2 hv⟩

/-! ## Which arrows each stage looks at -/

lemma good_congr {a D : Finset (Fin n)} {ρ : ℕ} {x y : Fin n × Fin n → Bool}
    (h : ∀ s, ∀ v ∈ D, x (s, v) = y (s, v)) (Q : Finset (Fin n)) :
    Good a D ρ x Q ↔ Good a D ρ y Q := by
  unfold Good
  refine and_congr_right fun hQ => and_congr_right fun _ => forall₂_congr fun s _ =>
    exists_congr fun v => and_congr_right fun hv => ?_
  rw [h s v (hQ hv)]

/-- `Q_i` is determined by the arrows ending in `W_1, …, W_i`. -/
lemma chain_congr (i : ℕ) {x y : Fin n × Fin n → Bool}
    (h : ∀ c : Fin n × Fin n, 1 ≤ c.2.val % (k + 1) → c.2.val % (k + 1) ≤ i → x c = y c) :
    chain k n ρs x i = chain k n ρs y i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hi := ih fun c h1 h2 => h c h1 (by omega)
    have hW : ∀ s, ∀ v ∈ part k n (i + 1), x (s, v) = y (s, v) := fun s v hv => by
      have := mem_part.1 hv
      exact h (s, v) (by simp only; omega) (by simp only; omega)
    have hD : missed (chain k n ρs x i) (part k n (i + 1)) x =
        missed (chain k n ρs y i) (part k n (i + 1)) y := by
      rw [hi]; exact missed_congr _ _ fun u _ v hv => hW u v hv
    have hG : Good (chain k n ρs x i) (missed (chain k n ρs x i) (part k n (i + 1)) x)
        (ρs (i + 1)) x = Good (chain k n ρs y i)
          (missed (chain k n ρs y i) (part k n (i + 1)) y) (ρs (i + 1)) y := by
      rw [hD, hi]
      funext Q
      exact propext (good_congr (fun s v hv => hW s v (missed_subset _ _ _ hv)) Q)
    by_cases hlt : i + 1 < k
    · rw [chain_succ_lt hlt, chain_succ_lt hlt, hG]
    · rw [chain_succ_ge hlt, chain_succ_ge hlt, hD]

/-- Stage `i` looks only at the arrows ending in `W_i`. -/
lemma fail_dependsOn (i : ℕ) (a : Finset (Fin n)) :
    Random.DependsOn (Fail k n ρs i a) {c | c.2.val % (k + 1) = i} := by
  intro x y h
  have hW : ∀ s, ∀ v ∈ part k n i, x (s, v) = y (s, v) := fun s v hv =>
    h (s, v) (mem_part.1 hv)
  have hD : missed a (part k n i) x = missed a (part k n i) y :=
    missed_congr _ _ fun u _ v hv => hW u v hv
  unfold Fail
  split_ifs
  · rw [hD]
    exact not_congr (exists_congr fun Q =>
      good_congr (fun s v hv => hW s v (missed_subset _ _ _ hv)) Q)
  · rw [hD]
    exact not_congr (forall₂_congr fun s _ => exists_congr fun v => and_congr_right fun hv => by
      rw [hW s v (missed_subset _ _ _ hv)])

/-! ## Probabilities -/

section Prob

variable {p : ℝ}

/-- Stage `i` fails after a correct stage `i - 1` with probability at most the largest failure
probability from a fixed set `a` of size `ρ_{i-1}` (`pr_condition`). -/
lemma pr_stage_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (i : ℕ) (hi : 1 ≤ i) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ a : Finset (Fin n), a.card = ρs (i - 1) → pr p (Fail k n ρs i a) ≤ ε) :
    pr p (fun x => (chain k n ρs x (i - 1)).card = ρs (i - 1) ∧
      Fail k n ρs i (chain k n ρs x (i - 1)) x) ≤ ε :=
  pr_condition hp hp1
    (K := {c : Fin n × Fin n | 1 ≤ c.2.val % (k + 1) ∧ c.2.val % (k + 1) ≤ i - 1})
    (fun x => chain k n ρs x (i - 1))
    (fun x y hxy => chain_congr (i - 1) fun c h1 h2 => hxy c ⟨h1, h2⟩)
    (fun a => a.card = ρs (i - 1)) (fun a x => Fail k n ρs i a x)
    (fun a => (fail_dependsOn i a).mono fun c hc hK => by
      simp only [Set.mem_ofPred_eq] at hc hK
      omega) hε h

lemma pr_row_allFalse (s : Fin n) (d : Finset (Fin n)) :
    pr p (fun x : Fin n × Fin n → Bool => ∀ v ∈ d, x (s, v) = false) = (1 - p) ^ d.card := by
  have hinj : Function.Injective (fun v : Fin n => (s, v)) := fun v v' h => by
    simpa using congrArg Prod.snd h
  rw [← Finset.card_image_of_injective d hinj, ← pr_allFalse]
  exact pr_congr fun x => by simp

/-- **The union bound over the stages.** -/
theorem prob_not_maps_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (hn : 0 < n) (h0 : ρs 0 = 0)
    (εs : ℕ → ℝ) (hεs : ∀ i ∈ Icc 1 k, 0 ≤ εs i)
    (hb : ∀ i ∈ Icc 1 k, ∀ a : Finset (Fin n), a.card = ρs (i - 1) →
      pr p (Fail k n ρs i a) ≤ εs i) :
    prob p (fun E : Config n => ¬ MapsOnto (rel E) (Pk k)) ≤
      n * (1 - p) ^ (part k n 0).card + ∑ i ∈ Icc 1 k, εs i := by
  rw [prob_eq_pr]
  calc pr p (fun x : Fin n × Fin n → Bool => ¬ MapsOnto (rel fun u v => x (u, v)) (Pk k))
      ≤ pr p (fun x => (∃ s ∈ (univ : Finset (Fin n)), ∀ v ∈ part k n 0, x (s, v) = false) ∨
          ∃ i ∈ Icc 1 k, ((chain k n ρs x (i - 1)).card = ρs (i - 1) ∧
            Fail k n ρs i (chain k n ρs x (i - 1)) x)) := pr_mono hp hp1 fun x hx => by
        by_contra hc
        rcases not_or.1 hc with ⟨h1, h2⟩
        refine hx (mapsOnto_of_stages hn h0 (fun s => ?_) (fun i hi hpf => h2 ⟨i, hi, hpf⟩))
        by_contra hs
        push Not at hs
        exact h1 ⟨s, mem_univ _, fun v hv => by simpa using hs v hv⟩
    _ ≤ pr p (fun x => ∃ s ∈ (univ : Finset (Fin n)), ∀ v ∈ part k n 0, x (s, v) = false) +
        pr p (fun x => ∃ i ∈ Icc 1 k, ((chain k n ρs x (i - 1)).card = ρs (i - 1) ∧
            Fail k n ρs i (chain k n ρs x (i - 1)) x)) := pr_or_le hp hp1 _ _
    _ ≤ _ := by
        refine add_le_add ?_ ?_
        · refine (pr_exists_le hp hp1 _ _).trans (le_of_eq ?_)
          simp only [pr_row_allFalse, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        · refine (pr_exists_le hp hp1 _ _).trans (Finset.sum_le_sum fun i hi => ?_)
          exact pr_stage_le hp hp1 i (Finset.mem_Icc.1 hi).1 (hεs i hi) (hb i hi)

end Prob

/-! ## Sizes of the parts -/

lemma card_part_ge {i : ℕ} (hi : i ≤ k) : n / (k + 1) ≤ (part k n i).card := by
  have hk : 0 < k + 1 := Nat.succ_pos k
  let f : Fin (n / (k + 1)) → Fin n := fun t => ⟨t.val * (k + 1) + i, by
    have h1 : (t.val + 1) * (k + 1) ≤ n / (k + 1) * (k + 1) := Nat.mul_le_mul_right _ t.isLt
    have h2 := Nat.div_mul_le_self n (k + 1)
    rw [Nat.add_mul, one_mul] at h1
    linarith⟩
  have hf : Function.Injective f := fun t t' h => by
    have : t.val * (k + 1) + i = t'.val * (k + 1) + i := congrArg Fin.val h
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hk (by omega))
  calc n / (k + 1) = (univ.map ⟨f, hf⟩).card := by simp
    _ ≤ _ := Finset.card_le_card fun v hv => by
        obtain ⟨t, _, rfl⟩ := Finset.mem_map.1 hv
        refine mem_part.2 ?_
        show (t.val * (k + 1) + i) % (k + 1) = i
        rw [Nat.mul_add_mod_self_right]
        exact Nat.mod_eq_of_lt (by omega)

/-- Each part has at least `σ n = n/(2(k+1))` points once `n ≥ k + 1`. -/
lemma sigma_le_card_part {i : ℕ} (hi : i ≤ k) (hn : k + 1 ≤ n) :
    (n : ℝ) / (2 * (k + 1)) ≤ (part k n i).card := by
  have hk : 0 < k + 1 := Nat.succ_pos k
  have h1 := Nat.lt_div_mul_add (a := n) hk
  have hM : 1 ≤ n / (k + 1) := Nat.div_pos hn hk
  have h2 : k + 1 ≤ n / (k + 1) * (k + 1) := by nlinarith
  have h3 : n ≤ 2 * (n / (k + 1) * (k + 1)) := by omega
  have h4 : (n : ℝ) ≤ 2 * ((n / (k + 1) : ℕ) * ((k : ℝ) + 1)) := by exact_mod_cast h3
  have h5 : ((n / (k + 1) : ℕ) : ℝ) ≤ (part k n i).card := by exact_mod_cast card_part_ge hi
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- `n q^{n/(k+1)} → 0`. -/
lemma eventually_nq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) * (1 - p) ^ (n / (k + 1)) ≤ ε := by
  have hq : |1 - p| < 1 := by rw [abs_of_pos (by linarith)]; linarith
  have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 hq
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : (0 : ℝ) ≤ 1 - p)
    (by linarith : 1 - p < 1)
  have h3 : Tendsto (fun M : ℕ => ((k : ℝ) + 1) * ((M : ℝ) ^ 1 * (1 - p) ^ M + (1 - p) ^ M))
      atTop (𝓝 (((k : ℝ) + 1) * (0 + 0))) := (h1.add h2).const_mul _
  rw [add_zero, mul_zero] at h3
  obtain ⟨M0, hM0⟩ := eventually_atTop.1 ((tendsto_order.1 h3).2 ε hε)
  filter_upwards [eventually_ge_atTop (M0 * (k + 1))] with n hn
  have hM : M0 ≤ n / (k + 1) := (Nat.le_div_iff_mul_le (Nat.succ_pos k)).2 hn
  have h4 := Nat.lt_div_mul_add (a := n) (Nat.succ_pos k)
  have h5 : (n : ℝ) ≤ ((n / (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1) + ((k : ℝ) + 1) := by
    exact_mod_cast h4.le
  have h6 := hM0 _ hM
  have hq0 : (0 : ℝ) ≤ (1 - p) ^ (n / (k + 1)) := pow_nonneg (by linarith) _
  simp only [pow_one] at h6
  nlinarith

/-! ## Constants -/

/-- `g_j` (`γ_{k-1-j}` of the note, up to the constant): `g_0 = 16(k+1)`, `g_{j+1} = 16(k+1)κ_j`.
-/
noncomputable def gm (p : ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => 16 * (k + 1)
  | j + 1 => 16 * (k + 1) * Real.exp ((gm p k j + 2) / (1 - p))

/-- `κ_j = e^{(g_j + 2)/q}`. -/
noncomputable def kp (p : ℝ) (k j : ℕ) : ℝ := Real.exp ((gm p k j + 2) / (1 - p))

/-- The sizes: `ρ_0 = 0`, and `ρ_i` for `γ_i = g_{k-1-i}`. -/
noncomputable def rhos (p : ℝ) (k n : ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 0 else rhoN p (gm p k (k - 1 - i)) n

/-- The size factor of stage `i`: `κ_i = κ_{k-1-i}` for `i < k`, and `2` for the last stage. -/
noncomputable def tgt (p : ℝ) (k i : ℕ) : ℝ := if i < k then kp p k (k - 1 - i) else 2

section Constants

variable {p : ℝ} (hq : 0 < 1 - p)
include hq

omit hq in
lemma gm_pos (j : ℕ) : 0 < gm p k j := by
  cases j with
  | zero => simp only [gm]; positivity
  | succ j => simp only [gm]; positivity

lemma one_le_kp (j : ℕ) : 1 ≤ kp p k j :=
  Real.one_le_exp (div_nonneg (by linarith [gm_pos (p := p) (k := k) j]) hq.le)

lemma exp_lt_kp (j : ℕ) : Real.exp ((gm p k j + 1) / (1 - p)) < kp p k j :=
  Real.exp_lt_exp.2 (div_lt_div_of_pos_right (by linarith) hq)

lemma one_le_tgt (i : ℕ) : 1 ≤ tgt p k i := by
  unfold tgt
  split_ifs
  · exact one_le_kp hq _
  · norm_num

omit hq in
/-- `4 T_i ≤ σ γ_{i-1}` for `2 ≤ i ≤ k`. -/
lemma tgt_le {i : ℕ} (h2 : 2 ≤ i) (hik : i ≤ k) :
    4 * tgt p k i ≤ gm p k (k - 1 - (i - 1)) / (2 * (k + 1)) := by
  have hk : (0 : ℝ) < 2 * (k + 1) := by positivity
  rw [le_div_iff₀ hk]
  unfold tgt
  split_ifs with hlt
  · rw [show k - 1 - (i - 1) = (k - 1 - i) + 1 by omega]
    simp only [gm, kp]
    have := Real.exp_pos ((gm p k (k - 1 - i) + 2) / (1 - p))
    nlinarith
  · rw [show k - 1 - (i - 1) = 0 by omega]
    simp only [gm]
    nlinarith

end Constants

/-- The arithmetic behind the lower tail of `|D_i|`: `2⌈TL⌉ ≤ Y` from `σ X ≤ Y`, `γ L < X`,
`4T ≤ σγ`. -/
lemma two_ceil_le {T L X Y σ γ : ℝ} (hT : 1 ≤ T) (hL : 1 ≤ L) (hσ : 0 < σ) (hXY : σ * X ≤ Y)
    (hγX : γ * L < X) (hTγ : 4 * T ≤ σ * γ) : 2 * (⌈T * L⌉₊ : ℝ) ≤ Y := by
  have hTL : 1 ≤ T * L := by nlinarith
  have h1 : (⌈T * L⌉₊ : ℝ) < T * L + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2 : σ * (γ * L) < σ * X := mul_lt_mul_of_pos_left hγX hσ
  have h3 : 4 * T * L ≤ σ * γ * L := mul_le_mul_of_nonneg_right hTγ (by linarith)
  nlinarith

/-! ## The theorem -/

/-- For every `ε > 0`, eventually `Pr(𝒢_n has no surjective p-morphism onto P_k) ≤ ε`. -/
theorem eventually_not_maps_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (hk : 1 ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, prob p (fun E : Config n => ¬ MapsOnto (rel E) (Pk k)) ≤ ε := by
  have hp : 0 ≤ p := hp0.le
  have hp1' : p ≤ 1 := hp1.le
  have hq : 0 < 1 - p := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set σ : ℝ := 1 / (2 * (k + 1)) with hσ
  have hσ0 : 0 < σ := by positivity
  set δ : ℝ := ε / (4 * k) with hδ
  have hδ0 : 0 < δ := by positivity
  -- the cover stages, uniformly
  have hcov : ∀ i ∈ Finset.Ico 1 k, ∀ᶠ n : ℕ in atTop, ∀ (a W : Finset (Fin n)) (ρ : ℕ),
      1 ≤ coverL p n →
      2 * (⌈kp p k (k - 1 - i) * coverL p n⌉₊ : ℝ) ≤ W.card * (1 - p) ^ a.card →
      gm p k (k - 1 - i) * coverL p n < n * (1 - p) ^ ρ →
      (n : ℝ) * (1 - p) ^ ρ ≤ gm p k (k - 1 - i) * coverL p n / (1 - p) →
      pr p (fun x => ¬ ∃ Q, Q ⊆ missed a W x ∧ Q.card = ρ ∧
        ∀ s ∉ a, ∃ v ∈ Q, x (s, v) = true) ≤ 2 / coverL p n + δ := by
    intro i _
    obtain ⟨N, hN⟩ := stage_cover hp0 hp1 _ _ (gm_pos (k := k) _) (exp_lt_kp hq _)
      (one_le_kp hq _) δ hδ0
    exact eventually_atTop.2 ⟨N, hN⟩
  have hrho : ∀ i ∈ Finset.Ico 1 k, ∀ᶠ n : ℕ in atTop,
      gm p k (k - 1 - i) / (1 - p) * coverL p n + 1 ≤ 1 * n :=
    fun i _ => eventually_coverL_le hp0 hp1 _ 1 1 one_pos
  have hst1 : ∀ i ∈ Finset.Icc 1 k, ∀ᶠ n : ℕ in atTop,
      2 * tgt p k i * coverL p n + 2 ≤ σ * n :=
    fun i _ => eventually_coverL_le hp0 hp1 _ 2 σ hσ0
  have hLt := tendsto_coverL hp0 hp1
  filter_upwards [(eventually_all_finset _).2 hcov, (eventually_all_finset _).2 hrho,
    (eventually_all_finset _).2 hst1, hLt.eventually_ge_atTop 1,
    hLt.eventually_ge_atTop (2 / δ), eventually_ge_atTop (k + 1),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / δ),
    eventually_nq hp0 hp1 k (by positivity : 0 < ε / 4)]
    with n hcovn hrhon hst1n hL hL2 hnk hn1 hnq
  set L := coverL p n with hLdef
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  -- the brackets `γ_i L < n q^{ρ_i} ≤ γ_i L / q`
  have hbr : ∀ i ∈ Finset.Ico 1 k, gm p k (k - 1 - i) * L < n * (1 - p) ^ rhos p k n i ∧
      (n : ℝ) * (1 - p) ^ rhos p k n i ≤ gm p k (k - 1 - i) * L / (1 - p) := by
    intro i hi
    have hi0 : i ≠ 0 := by have := (Finset.mem_Ico.1 hi).1; omega
    simp only [rhos, hi0, ↓reduceIte]
    have hg := gm_pos (p := p) (k := k) (k - 1 - i)
    refine rhoN_spec hp0 hp1 (by positivity) ?_
    have := hrhon i hi
    have e : gm p k (k - 1 - i) * L / (1 - p) = gm p k (k - 1 - i) / (1 - p) * L := by ring
    rw [e]; linarith
  -- the lower tails of the `|D_i|` apply
  have hpre : ∀ i ∈ Finset.Icc 1 k, ∀ a : Finset (Fin n), a.card = rhos p k n (i - 1) →
      2 * (⌈tgt p k i * L⌉₊ : ℝ) ≤ (part k n i).card * (1 - p) ^ a.card := by
    intro i hi a ha
    obtain ⟨hi1, hik⟩ := Finset.mem_Icc.1 hi
    have hcard := sigma_le_card_part (n := n) hik hnk
    have hσn : (n : ℝ) / (2 * (k + 1)) = σ * n := by rw [hσ]; ring
    rw [hσn] at hcard
    rcases Nat.lt_or_ge i 2 with h | h
    · have hi' : i = 1 := by omega
      subst hi'
      have : a.card = 0 := by simpa [rhos] using ha
      rw [this, pow_zero, mul_one]
      have hT := one_le_tgt (k := k) hq 1
      have h1 : (⌈tgt p k 1 * L⌉₊ : ℝ) < tgt p k 1 * L + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have := hst1n 1 hi
      linarith
    · have hmem : i - 1 ∈ Finset.Ico 1 k := Finset.mem_Ico.2 ⟨by omega, by omega⟩
      have hb := (hbr (i - 1) hmem).1
      rw [← ha] at hb
      have hXY := mul_le_mul_of_nonneg_right hcard (pow_nonneg hq.le a.card)
      refine two_ceil_le (one_le_tgt hq i) hL hσ0 (by linarith) hb ?_
      have := tgt_le (p := p) h hik
      calc 4 * tgt p k i ≤ gm p k (k - 1 - (i - 1)) / (2 * (k + 1)) := this
        _ = σ * gm p k (k - 1 - (i - 1)) := by rw [hσ]; ring
  -- each stage
  have h2L0 : 0 ≤ 2 / L := div_nonneg (by norm_num) (by linarith)
  have hb : ∀ i ∈ Finset.Icc 1 k, ∀ a : Finset (Fin n), a.card = rhos p k n (i - 1) →
      pr p (Fail k n (rhos p k n) i a) ≤ 2 / L + δ + 1 / n := by
    intro i hi a ha
    have hpr := hpre i hi a ha
    obtain ⟨hi1, hik⟩ := Finset.mem_Icc.1 hi
    have hn' : (0 : ℝ) ≤ 1 / n := by positivity
    by_cases hlt : i < k
    · have hmem : i ∈ Finset.Ico 1 k := Finset.mem_Ico.2 ⟨hi1, hlt⟩
      have heq : pr p (Fail k n (rhos p k n) i a) = pr p (fun x => ¬ ∃ Q, Q ⊆ missed a
          (part k n i) x ∧ Q.card = rhos p k n i ∧ ∀ s ∉ a, ∃ v ∈ Q, x (s, v) = true) :=
        pr_congr fun x => by simp only [Fail, hlt, ↓reduceIte, Good]
      simp only [tgt, hlt, ↓reduceIte] at hpr
      rw [heq]
      have := hcovn i hmem a (part k n i) (rhos p k n i) hL hpr (hbr i hmem).1 (hbr i hmem).2
      linarith
    · have heq : pr p (Fail k n (rhos p k n) i a) = pr p (fun x =>
          ¬ ∀ s ∉ a, ∃ v ∈ missed a (part k n i) x, x (s, v) = true) :=
        pr_congr fun x => by simp only [Fail, hlt, ↓reduceIte]
      simp only [tgt, hlt, ↓reduceIte] at hpr
      rw [heq]
      have := stage_last hp0 hp1 a (part k n i) hL hpr
      linarith
  have hmain := prob_not_maps_le (k := k) (ρs := rhos p k n) hp hp1' hn0 (by simp [rhos])
    (fun _ => 2 / L + δ + 1 / n) (fun i _ => by positivity) hb
  have hW0 : (n : ℝ) * (1 - p) ^ (part k n 0).card ≤ ε / 4 :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le (by linarith)
      (card_part_ge (Nat.zero_le k))) hnR.le) hnq
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel] at hmain
  have h2L : 2 / L ≤ δ := by
    rw [div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ hδ0] at hL2
    linarith
  have h1n : 1 / (n : ℝ) ≤ δ := by
    rw [div_le_iff₀ hnR]
    rw [div_le_iff₀ hδ0] at hn1
    linarith
  have hkδ : (k : ℝ) * δ = ε / 4 := by rw [hδ]; field_simp
  have : (k : ℝ) * (2 / L + δ + 1 / n) ≤ 3 * (ε / 4) := by
    have := mul_le_mul_of_nonneg_left (show 2 / L + δ + 1 / n ≤ 3 * δ by linarith) hk0.le
    linarith
  linarith

end Modal.Paths

namespace Modal

open Modal.Random Modal.Paths Filter Topology

/-- **Theorem "paths" of the note** (monograph S85(a) for paths): for `0 < p < 1` and `k ≥ 1`, the
frame `P_k` is present. -/
theorem Pk_present {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (hk : 1 ≤ k) :
    Present p (Pk k) := by
  unfold Present
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha =>
    Eventually.of_forall fun n => (prob_le_one hp0.le hp1.le _).trans_lt ha⟩
  filter_upwards [eventually_not_maps_le hp0 hp1 k hk (by linarith : 0 < (1 - a) / 2)] with n hn
  have := prob_add_not (p := p) (fun E : Config n => MapsOnto (rel E) (Pk k))
  linarith

end Modal
