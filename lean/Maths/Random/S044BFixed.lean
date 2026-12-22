import Maths.Random.S044BRest

/-!
# S44 (monograph Theorem 7.10) for frame `48623`: the bound for fixed `n`

`s044b_front_le` is the **front end of Theorem 44 for any frame**: for any back end `Bk S T C`
that looks only at arrows ending outside `V* ∪ T` and fails with probability at most `ε₂` for
every candidate `S`, every `T` of `ks` points outside `V*` and every `C` in the window, and any
property `Q` that follows from a successful candidate `S`, `T = Z(S)` and `s044b_Front`,

`Pr(¬Q) ≤ Pr(no candidate is successful) + (M kr + ks) q^ks + 400/μ_C + ε₂`.

So the general Theorem 44 is reduced to a back end: the construction of Lemma 43 for the frame
without `r` and `t`, with `c` as a seed point whose cluster `C = Z(T)` is given (not verified
here). For frame `48623` the back end is `s044b_Good2`:

`s044b_pr_not_maps_le`: with `M` candidates of `kr` points, target size `ks` for the cluster of
`t`, the window `[cl, ch]` for the cluster of `c` and the least size `m` of the last clusters,

`Pr(no 48623-partition) ≤ Pr(no candidate is successful) + (M kr + ks) q^ks + 400/μ_C
  + (kr + ks + ch) q^cl + 1/m + 2 n q^m`,

where `μ_C = (n - M kr - ks) q^ks`. The first successful candidate `S` and `T = Z(S)` are read
off the arrows that end in `V*` (`s059_stage` with `K = {arrows ending in V*}`); the stages of
`s044b_Good1` look only at arrows that end outside `V*`.
-/

namespace Modal.S044B

open Modal Modal.Random Finset

variable {n : ℕ} {p : ℝ}

/-- The least element of a set of indices (`0` for the empty set). -/
noncomputable def s044b_first (s : Finset ℕ) : ℕ := if h : s.Nonempty then s.min' h else 0

lemma s044b_first_mem {s : Finset ℕ} (h : s.Nonempty) : s044b_first s ∈ s := by
  unfold s044b_first
  simp only [h, ↓reduceDIte]
  exact Finset.min'_mem s h

/-- **The front end of Theorem 44**, for fixed `n`, any back end `Bk` and any property `Q`. -/
theorem s044b_front_le (hp0 : 0 < p) (hp1 : p < 1) {kr M ks cl ch : ℕ} (hM : M * kr ≤ n)
    (hlo : (cl : ℝ) ≤ 19 / 20 * (((n - M * kr - ks : ℕ) : ℝ) * (1 - p) ^ ks))
    (hhi : 21 / 20 * (((n - M * kr - ks : ℕ) : ℝ) * (1 - p) ^ ks) ≤ ch)
    (hμ0 : 0 < ((n - M * kr - ks : ℕ) : ℝ) * (1 - p) ^ ks)
    (Bk : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → (Fin n × Fin n → Bool) → Prop)
    (hdep : ∀ j < M, ∀ T ⊆ s044b_W (n := n) kr M, ∀ C ⊆ s044b_W (n := n) kr M \ T,
      Random.DependsOn (Bk (s044b_S kr j) T C)
        ({i | i.2 ∈ s044b_W (n := n) kr M \ T} : Set (Fin n × Fin n)))
    {ε₂ : ℝ} (hε0 : 0 ≤ ε₂)
    (hε : ∀ j < M, ∀ T ⊆ s044b_W (n := n) kr M, T.card = ks →
      ∀ C ⊆ s044b_W (n := n) kr M \ T, cl ≤ C.card → C.card ≤ ch →
      pr p (fun x => ¬ Bk (s044b_S kr j) T C x) ≤ ε₂)
    (Q : (Fin n × Fin n → Bool) → Prop)
    (hQ : ∀ x, ∀ j < M, s044b_Succ (n := n) kr M ks j x →
      s044b_Front cl ch (Bk (s044b_S kr j) (s044b_Z (s044b_S kr j) (s044b_W kr M) x))
        (s044b_V kr M) (s044b_Z (s044b_S kr j) (s044b_W kr M) x)
        (s044b_W kr M \ s044b_Z (s044b_S kr j) (s044b_W kr M) x) x → Q x) :
    pr p (fun x => ¬ Q x) ≤
      pr p (fun x => ∀ j ∈ range M, ¬ s044b_Succ (n := n) kr M ks j x) +
        ((((M * kr : ℕ) : ℝ) + ks) * (1 - p) ^ ks +
          400 / (((n - M * kr - ks : ℕ) : ℝ) * (1 - p) ^ ks) + ε₂) := by
  classical
  have hp : 0 ≤ p := hp0.le
  have hp1' : p ≤ 1 := hp1.le
  have hq0 : 0 < 1 - p := by linarith
  set V : Finset (Fin n) := s044b_V kr M with hV
  set W : Finset (Fin n) := s044b_W kr M with hW
  let J : (Fin n × Fin n → Bool) → Finset ℕ := fun x =>
    (range M).filter fun j => s044b_Succ (n := n) kr M ks j x
  let g : (Fin n × Fin n → Bool) → Finset ℕ × Finset (Fin n) := fun x =>
    (J x, s044b_Z (s044b_S kr (s044b_first (J x)) ∩ V) W x)
  let G : Finset ℕ × Finset (Fin n) → Prop := fun a =>
    a.1.Nonempty ∧ a.1 ⊆ range M ∧ a.2 ⊆ W ∧ a.2.card = ks
  let F : Finset ℕ × Finset (Fin n) → (Fin n × Fin n → Bool) → Prop := fun a x =>
    ¬ s044b_Front cl ch (Bk (s044b_S kr (s044b_first a.1)) a.2) V a.2 (W \ a.2) x
  set ε₁ : ℝ := (((M * kr : ℕ) : ℝ) + ks) * (1 - p) ^ ks +
          400 / (((n - M * kr - ks : ℕ) : ℝ) * (1 - p) ^ ks) + ε₂ with hε₁
  have hε10 : 0 ≤ ε₁ := by positivity
  have hstage : pr p (fun x => G (g x) ∧ F (g x) x) ≤ ε₁ := by
    refine s059_stage hp hp1' (K := {i | i.2 ∈ V}) g (fun x y h => ?_) G F
      (fun a ha => ?_) hε10 (fun a ha => ?_)
    · have hJ : J x = J y := by
        refine Finset.filter_congr fun j hj => ?_
        exact s044b_succ_dependsOn kr M ks j x y fun i hi =>
          h i (s044b_S_subset_V (Finset.mem_range.1 hj) hi)
      change (J x, _) = (J y, _)
      rw [hJ]
      congr 1
      exact s044b_Z_congr fun u _ v hv => h (u, v) (Finset.mem_inter.1 hv).2
    · obtain ⟨hne, hsub, hTW, -⟩ := ha
      have hj : s044b_first a.1 < M := Finset.mem_range.1 (hsub (s044b_first_mem hne))
      refine Random.DependsOn.not fun x y h => ?_
      refine s044b_front_congr (fun C hC => hdep _ hj a.2 hTW C hC) fun u v hv => h (u, v) ?_
      have hvW : v ∈ W := by
        rcases Finset.mem_union.1 hv with h1 | h1
        · exact hTW h1
        · exact (Finset.mem_sdiff.1 h1).1
      change ¬ v ∈ V
      exact fun hvV => Finset.disjoint_left.1 (s044b_V_disj_W kr M) hvV hvW
    · obtain ⟨hne, hsub, hTW, hTc⟩ := ha
      have hj : s044b_first a.1 < M := Finset.mem_range.1 (hsub (s044b_first_mem hne))
      have hW1 : (W \ a.2).card = n - M * kr - ks := by
        rw [Finset.card_sdiff_of_subset hTW, hTc, hW, s044b_card_W]
      have hVT : (((V ∪ a.2).card : ℕ) : ℝ) ≤ ((M * kr : ℕ) : ℝ) + ks := by
        have h1 : (V ∪ a.2).card ≤ M * kr + ks := by
          refine (Finset.card_union_le _ _).trans ?_
          rw [hV, s044b_card_V hM, hTc]
        exact_mod_cast h1
      have := s044b_pr_not_front_le (p := p) hp0 hp1 (cl := cl) (ch := ch)
        (Bk (s044b_S kr (s044b_first a.1)) a.2) V a.2 (W \ a.2) Finset.disjoint_sdiff
        (fun C hC => hdep _ hj a.2 hTW C hC)
        (by rw [hW1, hTc]; exact hμ0) (by rw [hW1, hTc]; exact hlo)
        (by rw [hW1, hTc]; exact hhi) hε0 (fun C hC h1 h2 => hε _ hj a.2 hTW hTc C hC h1 h2)
      rw [hW1, hTc] at this
      refine this.trans ?_
      rw [hε₁]
      have : ((V ∪ a.2).card : ℝ) * (1 - p) ^ ks ≤ (((M * kr : ℕ) : ℝ) + ks) * (1 - p) ^ ks :=
        mul_le_mul_of_nonneg_right hVT (pow_nonneg hq0.le _)
      linarith
  refine le_trans (pr_mono hp hp1' fun x h => ?_) ((pr_or_le hp hp1' _ _).trans
    (add_le_add le_rfl hstage))
  by_cases hJ : (J x).Nonempty
  · right
    have hmem := s044b_first_mem hJ
    set j := s044b_first (J x) with hjdef
    obtain ⟨hjr, hsucc⟩ := Finset.mem_filter.1 hmem
    have hjM : j < M := Finset.mem_range.1 hjr
    have hSV : s044b_S (n := n) kr j ⊆ V := s044b_S_subset_V hjM
    have hinter : s044b_S (n := n) kr j ∩ V = s044b_S kr j := Finset.inter_eq_left.2 hSV
    have hTc : (s044b_Z (s044b_S kr j ∩ V) W x).card = ks := by rw [hinter]; exact hsucc.2
    refine ⟨⟨hJ, Finset.filter_subset _ _, s044b_Z_subset _ _ _, hTc⟩, fun hgood => h ?_⟩
    change s044b_Front cl ch (Bk (s044b_S kr j) (s044b_Z (s044b_S kr j ∩ V) W x)) V
      (s044b_Z (s044b_S kr j ∩ V) W x) (W \ s044b_Z (s044b_S kr j ∩ V) W x) x at hgood
    rw [hinter] at hgood
    exact hQ x j hjM hsucc hgood
  · left
    intro j hj hs
    exact hJ ⟨j, Finset.mem_filter.2 ⟨hj, hs⟩⟩

/-- **The bound for frame `48623`**, for fixed `n`. -/
theorem s044b_pr_not_maps_le (hp0 : 0 < p) (hp1 : p < 1) {kr M ks m cl ch : ℕ} (hkr : 1 ≤ kr)
    (hks : 1 ≤ ks) (hm : 1 ≤ m) (hcl : 1 ≤ cl) (hM : M * kr ≤ n)
    (hlo : (cl : ℝ) ≤ 19 / 20 * (((n - M * kr - ks : ℕ) : ℝ) * (1 - p) ^ ks))
    (hhi : 21 / 20 * (((n - M * kr - ks : ℕ) : ℝ) * (1 - p) ^ ks) ≤ ch)
    (hq : (1 - p) ^ cl ≤ 1 / 2)
    (hD : 4 * (m : ℝ) ≤ (((n - M * kr - ks : ℕ) : ℝ) - ch) * (1 - p) ^ ch) :
    pr p (fun x : Fin n × Fin n → Bool =>
        ¬ MapsOnto (fun u v : Fin n => x (u, v) = true) (s017codeFrame 4 48623)) ≤
      pr p (fun x => ∀ j ∈ range M, ¬ s044b_Succ (n := n) kr M ks j x) +
        ((((M * kr : ℕ) : ℝ) + ks) * (1 - p) ^ ks +
          400 / (((n - M * kr - ks : ℕ) : ℝ) * (1 - p) ^ ks) +
          (((kr : ℝ) + ks + ch) * (1 - p) ^ cl + 1 / m +
            (n * (1 - p) ^ m + n * (1 - p) ^ m))) := by
  have hclR : (1 : ℝ) ≤ cl := by exact_mod_cast hcl
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hq0 : 0 < 1 - p := by linarith
  have hμ0 : 0 < ((n - M * kr - ks : ℕ) : ℝ) * (1 - p) ^ ks := by linarith
  refine s044b_front_le hp0 hp1 hM hlo hhi hμ0
    (fun S T C => s044b_Good2 m S T (s044b_W kr M \ T) C)
    (fun j _ T _ C hC => s044b_good2_dependsOn m _ T _ C hC) (by positivity)
    (fun j hj T hTW hTc C hC h1 h2 => ?_) _ (fun x j hj hsucc hfront => ?_)
  · have hSc : (s044b_S (n := n) kr j).card = kr :=
      s044b_card_S ((Nat.mul_le_mul_right kr hj).trans hM)
    have hW1 : (s044b_W (n := n) kr M \ T).card = n - M * kr - ks := by
      rw [Finset.card_sdiff_of_subset hTW, hTc, s044b_card_W]
    have := s044b_pr_not_good2_le' (p := p) hp0 hp1 (m := m) (cl := cl) (ch := ch) hm
      (s044b_S kr j) T (s044b_W kr M \ T) C hcl hq (by rw [hW1]; exact hD) hC h1 h2
    rw [hSc, hTc] at this
    exact this
  · have hSc : (s044b_S (n := n) kr j).card = kr :=
      s044b_card_S ((Nat.mul_le_mul_right kr hj).trans hM)
    exact s044b_mapsOnto (s044b_V_union_W kr M) (s044b_V_disj_W kr M) (s044b_S_subset_V hj)
      (Finset.card_pos.1 (by rw [hSc]; exact hkr)) rfl
      (Finset.card_pos.1 (by rw [hsucc.2]; exact hks)) hsucc.1 hcl hfront

end Modal.S044B
