import Maths.Statements.S199cE3
import Maths.Statements.S201E4

/-!
# S199(c), condition (E4) (monograph Theorem 10.41(c))

With the notation of `Maths/Statements/S199cOmega.lean`, `S199cConf.lean` and `S199cE3.lean`.
The bad event of (E4) (`s199cBad4`): there is a non-empty set `B ⊆ C_2` without arrows inside it
such that every point of `C_2 ∖ B` that receives an arrow from `B` has an arrow into `B` (the
book's `B'`; `C_2 = s199cCset e 1`, the points of `W₀` without arrow to `u_1`).

* `s199c_Cset_A`: in `Ω_c` the set `C_{i+1}` is given by the configuration `c`.
* `s199c_pr_bad4`: for a good configuration with `κ₀ ≥ 2^30`, `pr(Ω_c ∧ bad (E4)) ≤ pr(Ω_c)/10`;
  `s199c_pr_bad4_avg`: `pr(Ω ∧ good ∧ bad (E4)) ≤ pr(Ω)/10`.

**Proof.** The book's: in `Ω_c` the set `C_2` is fixed and has at least `κ₀` points (it contains
the points with `a 0 = 0`, `a 1 = 1`), the arrows among its points are free, so the event is
independent of `Ω_c` (`s199c_pr_A_and`) and has probability at most `E*(|C_2|) ≤ 1/10` by Lemma
201(a) (`S201a_E4`, read on `C_2` through `pr_comp`).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Modal.Random

variable {k s h : ℕ} {cvB : ℕ → Fin h → Bool}

/-- The bad event of (E4), for a set `C` in place of `C_2`. -/
def s199cNK (C : Finset (Fin k)) (e : Fin k × Fin k → Bool) : Prop :=
  ∃ B : Finset (Fin k), B ⊆ C ∧ B.Nonempty ∧ (∀ a ∈ B, ∀ b ∈ B, e (a, b) = false) ∧
    ∀ v ∈ C, v ∉ B → (∃ a ∈ B, e (a, v) = true) → ∃ b ∈ B, e (v, b) = true

/-- The bad event of (E4). -/
def s199cBad4 (s : ℕ) (cvB : ℕ → Fin h → Bool) (hk : h ≤ k) (e : Fin k × Fin k → Bool) :
    Prop :=
  s199cNK (s199cCset s cvB hk e 1) e

open Classical in
/-- In `Ω_c` the sets `C_{i+1}` are given by `c`. -/
lemma s199c_Cset_A (hk : h ≤ k) {c : Fin k → Fin h → Bool} {e : Fin k × Fin k → Bool}
    (he : s199cA s cvB hk c e) (i : ℕ) :
    s199cCset s cvB hk e i = (s199cW0 s).filter fun w => s199cIn h cvB i (c w) := by
  unfold s199cCset
  refine filter_congr fun w hw => ?_
  rw [← s199cConf_pat hk e (mem_filter.1 hw).2, he.1]

/-- For a fixed set `C`, the event of (E4) has probability at most `E*(|C|)`, hence at most
`1/10` if `|C| ≥ 2^30`. -/
lemma s199c_pr_NK (C : Finset (Fin k)) (hC : 2 ^ 30 ≤ C.card) :
    pr (1 / 2) (s199cNK C) ≤ 1 / 10 := by
  classical
  let V := {w // w ∈ C}
  let emb : V × V → Fin k × Fin k := fun q => (q.1.1, q.2.1)
  have hemb : Function.Injective emb := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [emb, Prod.mk.injEq] at h
    rw [Subtype.ext h.1, Subtype.ext h.2]
  have hV : 2 ^ 30 ≤ Fintype.card V := by rw [Fintype.card_coe]; exact hC
  refine le_trans ?_ ((pr_comp (p := (1 / 2 : ℝ)) hemb (fun e' : V × V → Bool =>
    ∃ B ∈ (univ : Finset (Finset V)).filter Finset.Nonempty, s201NK B e')).trans_le
    (S201a_E4 hV))
  refine pr_mono (by norm_num) (by norm_num) fun e ⟨B, hBC, hBne, hin, hout⟩ => ?_
  refine ⟨B.subtype (· ∈ C), mem_filter.2 ⟨mem_univ _, ?_⟩, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := hBne
    exact ⟨⟨b, hBC hb⟩, mem_subtype.2 hb⟩
  · intro q hq
    obtain ⟨h1, h2⟩ := mem_product.1 hq
    exact hin _ (mem_subtype.1 h1) _ (mem_subtype.1 h2)
  · intro v hv ⟨⟨a, ha, hav⟩, hvb⟩
    have hvB : v.1 ∉ B := fun h => (mem_sdiff.1 hv).2 (mem_subtype.2 h)
    obtain ⟨b, hb, hvb'⟩ := hout v.1 v.2 hvB ⟨a.1, mem_subtype.1 ha, hav⟩
    have := hvb ⟨b, hBC hb⟩ (mem_subtype.2 hb)
    change e (v.1, b) = false at this
    rw [hvb'] at this
    exact Bool.noConfusion this

open Classical in
/-- **(E4) fails rarely, given a good configuration with `κ₀ ≥ 2^30`**:
`pr(Ω_c ∧ bad (E4)) ≤ pr(Ω_c)/10`. -/
theorem s199c_pr_bad4 (hk : h ≤ k) (hhs : h < s) (hh : 2 ≤ h) {m₀ κ₀ : ℕ} (hκ : 2 ^ 30 ≤ κ₀)
    {c : Fin k → Fin h → Bool} (hc : s199cGood s hh m₀ κ₀ c) :
    pr (1 / 2) (fun e => s199cA s cvB hk c e ∧ s199cBad4 s cvB hk e) ≤
      1 / 10 * pr (1 / 2) (s199cA s cvB hk c) := by
  let C := (s199cW0 (k := k) s).filter fun w => s199cIn h cvB 1 (c w)
  have hCc : κ₀ ≤ C.card := by
    refine hc.2.trans (card_le_card fun w hw => ?_)
    obtain ⟨hwW, h0, -⟩ := mem_filter.1 hw
    refine mem_filter.2 ⟨hwW, ?_⟩
    unfold s199cIn
    rw [ite_eq_left (by omega)]
    intro t ht
    have : t = ⟨0, by omega⟩ := Fin.ext (by simp only; omega)
    rw [this]; exact h0
  have hCW : C ⊆ s199cW0 s := filter_subset _ _
  rw [pr_congr (B := fun e => s199cA s cvB hk c e ∧ s199cNK C e) fun e =>
    ⟨fun ⟨he, hb⟩ => ⟨he, by unfold s199cBad4 at hb; rwa [s199c_Cset_A hk he] at hb⟩,
     fun ⟨he, hb⟩ => ⟨he, by unfold s199cBad4; rwa [s199c_Cset_A hk he]⟩⟩]
  rw [s199c_pr_A_and hk c (K' := {q | q.1 ∈ C ∧ q.2 ∈ C}), mul_comm]
  · exact mul_le_mul_of_nonneg_right (s199c_pr_NK C (hκ.trans hCc))
      (pr_nonneg (by norm_num) (by norm_num) _)
  · intro e e' he
    unfold s199cNK
    refine exists_congr fun B => and_congr_right fun hB => and_congr_right fun _ => ?_
    refine and_congr ?_ ?_
    · refine forall₂_congr fun a ha => forall₂_congr fun b hb => ?_
      rw [he _ ⟨hB ha, hB hb⟩]
    · refine forall₂_congr fun v hv => imp_congr_right fun _ => imp_congr ?_ ?_
      · exact exists_congr fun a => and_congr_right fun ha => by rw [he _ ⟨hB ha, hv⟩]
      · exact exists_congr fun b => and_congr_right fun hb => by rw [he _ ⟨hv, hB hb⟩]
  · rw [Set.disjoint_left]
    rintro q hq ⟨hq1, hq2⟩
    have h1 : s ≤ q.1.val := (mem_filter.1 (hCW hq1)).2
    have h2 : s ≤ q.2.val := (mem_filter.1 (hCW hq2)).2
    rcases hq with ((hq | hq) | hq) | hq
    · have : q.1.val = 0 := hq; omega
    · have : q.2.val = 0 := hq.2.2; omega
    · have : q.2.val < h := hq.2; omega
    · have : q.1.val < s := hq.2.1; omega

open Classical in
/-- **(E4), averaged**: `pr(Ω ∧ good ∧ bad (E4)) ≤ pr(Ω)/10` for `κ₀ ≥ 2^30`. -/
theorem s199c_pr_bad4_avg (hk : h ≤ k) (hhs : h < s) (hh : 2 ≤ h) (m₀ κ₀ : ℕ)
    (hκ : 2 ^ 30 ≤ κ₀) :
    pr (1 / 2) (fun e => s199cΩ s cvB hk e ∧ s199cGood s hh m₀ κ₀ (s199cConf s hk e) ∧
      s199cBad4 s cvB hk e) ≤ 1 / 10 * pr (1 / 2) (s199cΩ s cvB hk) :=
  s199c_cond_bound hk _ _ (by norm_num) fun _ hc => s199c_pr_bad4 hk hhs hh hκ hc

end Modal
