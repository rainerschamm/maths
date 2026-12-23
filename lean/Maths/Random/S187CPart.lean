import Maths.Random.S187BProb

/-!
# S187C, part 4: the partition and the uniform events (a tiny-hosted point with a source)

Theorem 187, "The partition", when `t` has a source `Y`. Here `P_t = B` is a cluster of the
configuration (any set of `j` points, disjoint from the other clusters `X c`), not a fixed block:
so the events about the hosts' clusters and the central cluster are asked **for every set `P` of
`j` points** (the book's uniform property, in the form of Theorem 187 without a source):

* `s187cEvB`: for every `j`-set `P`, every point `v` and every residue `l < r`, `v` has a
  successor `≡ l (mod r)` outside `P` that sends no arrow into `P` (the hosts' clusters are the
  points outside `P` that send no arrow into `P`, split by their index mod `r`);
* `s187cEvC`: for every `j`-set `P` and every point `v`, more than `M` successors of `v` outside
  `P` send an arrow into `P` (so one of them is central).

`s187c_prB`, `s187c_prC`: the union bounds over the `C(n, j) ≤ n^j` sets (the per-set bounds are
those of `S187BProb`). `s187c_mapsOnto_abs`: the partition (the book's, with the hosts' clusters
split by index mod `r` instead of into consecutive parts; no set `D` is needed since the parts
are of all of `Z(P_t)` minus `P_t`, and a central successor is found among more than `M ≥ |U|`
candidates).
-/

namespace Modal.Random

open Finset Filter Topology

variable {n : ℕ}

/-- **Event B** for all `j`-sets. -/
def s187cEvB (j r : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ P ∈ powersetCard j (univ : Finset (Fin n)), ∀ v : Fin n, ∀ l < r, ∃ w : Fin n,
    w.val % r = l ∧ w ∉ P ∧ (∀ w' ∈ P, x (w, w') = false) ∧ x (v, w) = true

/-- **Event C** for all `j`-sets. -/
def s187cEvC (j M : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ P ∈ powersetCard j (univ : Finset (Fin n)), ∀ v : Fin n,
    M + 1 ≤ (s147pool (univ \ P) (fun w => s187bCen P v w) x).card

/-- The two events. -/
def s187cEv (j M r : ℕ) (x : Fin n × Fin n → Bool) : Prop := s187cEvB j r x ∧ s187cEvC j M x

/-- **Event B fails rarely.** -/
theorem s187c_prB (j : ℕ) {r : ℕ} (hr : 0 < r) (hn : 0 < n) :
    pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ s187cEvB j r x) ≤
      (n : ℝ) ^ j * n * r * (1 - (1 / 2 : ℝ) ^ (j + 1)) ^ (n / r - j) := by
  classical
  set S := powersetCard j (univ : Finset (Fin n)) ×ˢ ((univ : Finset (Fin n)) ×ˢ range r) with hS
  set W : Finset (Fin n) × (Fin n × ℕ) → Finset (Fin n) := fun t =>
    (univ : Finset (Fin n)).filter fun w => w.val % r = t.2.2 ∧ w ∉ t.1 with hW
  have hsub : ∀ x : Fin n × Fin n → Bool, ¬ s187cEvB j r x →
      ∃ t ∈ S, ∀ w ∈ W t, ¬ s187bEB t.1 t.2.1 w x := by
    intro x hx
    simp only [s187cEvB, not_forall, not_exists, not_and] at hx
    obtain ⟨P, hP, v, l, hl, h⟩ := hx
    refine ⟨(P, (v, l)), by simp [hS, hl, (mem_powersetCard.1 hP).2], fun w hw hE => ?_⟩
    simp only [hW, mem_filter, mem_univ, true_and] at hw
    exact h w hw.1 hw.2 hE.1 hE.2
  have hq0 : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ (j + 1) := by
    have : (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hq1 : 1 - (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := by
    have : (0 : ℝ) ≤ (1 / 2) ^ (j + 1) := by positivity
    linarith
  have hterm : ∀ t ∈ S, pr (1 / 2) (fun x => ∀ w ∈ W t, ¬ s187bEB t.1 t.2.1 w x) ≤
      (1 - (1 / 2 : ℝ) ^ (j + 1)) ^ (n / r - j) := by
    intro t ht
    simp only [hS, mem_product, mem_range, mem_univ, true_and] at ht
    have hB : t.1.card = j := (mem_powersetCard.1 ht.1).2
    have hWB : ∀ w ∈ W t, w ∉ t.1 := fun w hw => by
      simp only [hW, mem_filter] at hw; exact hw.2.2
    rw [pr_forall_finset (W t) (fun w x => ¬ s187bEB t.1 t.2.1 w x)
      (fun w => ↑({w} ×ˢ t.1) ∪ {(t.2.1, w)})
      (fun w _ => (s187b_dep_EB _ _ _).not)
      (fun w hw w' hw' h => s187b_disj_units (hWB w hw) (hWB w' hw') h)]
    have hcard : n / r - j ≤ (W t).card := by
      have h1 := s187b_card_mod hn hr ht.2
      have h2 : ((univ : Finset (Fin n)).filter fun w => w.val % r = t.2.2) ⊆ W t ∪ t.1 :=
        fun w hw => by
          simp only [mem_filter, mem_univ, true_and] at hw
          by_cases hb : w ∈ t.1
          · exact mem_union_right _ hb
          · exact mem_union_left _ (by simp [hW, hw, hb])
      have h3 := (card_le_card h2).trans (card_union_le _ _)
      rw [hB] at h3
      omega
    calc ∏ w ∈ W t, pr (1 / 2) (fun x => ¬ s187bEB t.1 t.2.1 w x)
        = ∏ _w ∈ W t, (1 - (1 / 2 : ℝ) ^ (j + 1)) := by
          refine Finset.prod_congr rfl fun w hw => ?_
          have h1 := pr_add_not (p := (1 / 2 : ℝ)) (s187bEB t.1 t.2.1 w)
          rw [s187b_pr_EB hB _ (hWB w hw)] at h1
          linarith
      _ = (1 - (1 / 2 : ℝ) ^ (j + 1)) ^ (W t).card := prod_const _
      _ ≤ _ := pow_le_pow_of_le_one hq0 hq1 hcard
  refine (pr_mono (by norm_num) (by norm_num) hsub).trans
    ((pr_exists_le (by norm_num) (by norm_num) _ _).trans ?_)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0 _)
  rw [hS, card_product, card_product, card_powersetCard, card_range, card_univ,
    Fintype.card_fin]
  push_cast
  have : ((n.choose j : ℕ) : ℝ) ≤ (n : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow n j
  have h0 : (0 : ℝ) ≤ n * r := by positivity
  nlinarith

/-- **Event C fails rarely.** -/
theorem s187c_prC {j : ℕ} (hj : 1 ≤ j) (M : ℕ) :
    pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ s187cEvC j M x) ≤
      (n : ℝ) ^ j * n * 2 ^ (M + 1) * (7 / 8 : ℝ) ^ (n - j) := by
  classical
  set S := powersetCard j (univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin n)) with hS
  have hsub : ∀ x : Fin n × Fin n → Bool, ¬ s187cEvC j M x →
      ∃ t ∈ S, (s147pool (univ \ t.1) (fun w => s187bCen t.1 t.2 w) x).card < M + 1 := by
    intro x hx
    simp only [s187cEvC, not_forall, not_le] at hx
    obtain ⟨P, hP, v, h⟩ := hx
    exact ⟨(P, v), by simp [hS, (mem_powersetCard.1 hP).2], h⟩
  have hterm : ∀ t ∈ S, pr (1 / 2) (fun x => (s147pool (univ \ t.1)
      (fun w => s187bCen t.1 t.2 w) x).card < M + 1) ≤
      2 ^ (M + 1) * (7 / 8 : ℝ) ^ (n - j) := by
    intro t ht
    simp only [hS, mem_product, mem_univ, and_true] at ht
    have hB : t.1.card = j := (mem_powersetCard.1 ht).2
    set q : ℝ := (1 - (1 / 2 : ℝ) ^ j) * (1 / 2) with hq
    have hj2 : (1 / 2 : ℝ) ^ j ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ j ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
        _ = 1 / 2 := pow_one _
    have hj0 : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
    have h := s081_tail (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      (O := univ \ t.1) (E := fun w => s187bCen t.1 t.2 w)
      (K := fun w => ↑({w} ×ˢ t.1) ∪ {(t.2, w)})
      (fun w _ => s187b_dep_Cen _ _ _)
      (fun w hw w' hw' h => s187b_disj_units (Finset.mem_sdiff.1 hw).2
        (Finset.mem_sdiff.1 hw').2 h)
      (q := q) (by rw [hq]; nlinarith) (by rw [hq]; nlinarith)
      (fun w hw => s187b_pr_Cen hB _ (Finset.mem_sdiff.1 hw).2) (z := 1 / 2) (by norm_num)
      (by norm_num) (M + 1)
    refine h.trans ?_
    have hO : (univ \ t.1).card = n - j := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hB]
    rw [hO]
    have e1 : ((1 / 2 : ℝ) ^ (M + 1))⁻¹ = 2 ^ (M + 1) := by rw [one_div, inv_pow, inv_inv]
    rw [e1]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ _) (by positivity)
    · rw [hq]; nlinarith
    · rw [hq]; nlinarith
  refine (pr_mono (by norm_num) (by norm_num) hsub).trans
    ((pr_exists_le (by norm_num) (by norm_num) _ _).trans ?_)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [sum_const, nsmul_eq_mul]
  rw [hS, card_product, card_powersetCard, card_univ, Fintype.card_fin]
  push_cast
  have : ((n.choose j : ℕ) : ℝ) ≤ (n : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow n j
  have h0 : (0 : ℝ) ≤ n * 2 ^ (M + 1) * (7 / 8 : ℝ) ^ (n - j) := by positivity
  nlinarith

/-! ## The partition -/

section part

variable {m k r : ℕ} {RG : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RG]

/-- **The partition** (Theorem 187 with a source): clusters `X` of the points of
`ℱ \ {t, hosts}` and a cluster `B` of `t` (disjoint from them), with no arrow where the frame has
none (`hforth`, `hforthB`, `hBB`), the arrows into the clusters that (R2) asks for (`hback`),
every point of the clusters sending an arrow into `B` (`hhits`, and the points of `B` if `t` has
a loop), and the two events at `B`; then the random frame maps onto `ℱ`. -/
theorem s187c_mapsOnto_abs {t : Fin m} (hs : Fin r → Fin m) (e : Fin k → Fin m)
    (hc : ∀ a, RG none a ∧ RG a none)
    (hcov : ∀ u, u = t ∨ (∃ l, hs l = u) ∨ ∃ i, e i = u)
    (hhost : ∀ l, ¬ RG (some (hs l)) (some t) ∧ (∀ u, u ≠ t → RG (some (hs l)) (some u)) ∧
      ∀ u, RG (some u) (some (hs l)))
    (he : ∀ i, e i ≠ t ∧ RG (some (e i)) (some t))
    {X : Fin k → Finset (Fin n)} (hX : ∀ a b, a ≠ b → Disjoint (X a) (X b))
    (hXne : ∀ a, (X a).Nonempty) {B : Finset (Fin n)} (hBne : B.Nonempty)
    (hBU : Disjoint B (s062U X)) {M : ℕ} (hUM : (s062U X).card ≤ M)
    {x : Fin n × Fin n → Bool}
    (hforth : ∀ a b u v, u ∈ X a → v ∈ X b → ¬ s187bRed RG e (some a) (some b) →
      x (u, v) = false)
    (hforthB : ∀ b u v, u ∈ B → v ∈ X b → ¬ RG (some t) (some (e b)) → x (u, v) = false)
    (hBB : ¬ RG (some t) (some t) → ∀ u ∈ B, ∀ v ∈ B, x (u, v) = false)
    (hback : ∀ u c, (∀ a, u ∈ X a → s187bRed RG e (some a) (some c)) →
      (u ∈ B → RG (some t) (some (e c))) → ∃ w ∈ X c, x (u, w) = true)
    (hhits : ∀ u ∈ s062U X, ∃ w ∈ B, x (u, w) = true)
    (hloop : RG (some t) (some t) → ∀ u ∈ B, ∃ w ∈ B, x (u, w) = true)
    (hB : ∀ v : Fin n, ∀ l < r, ∃ w : Fin n, w.val % r = l ∧ w ∉ B ∧
      (∀ w' ∈ B, x (w, w') = false) ∧ x (v, w) = true)
    (hC : ∀ v : Fin n, M + 1 ≤ (s147pool (univ \ B) (fun w => s187bCen B v w) x).card)
    (hr : 0 < r) :
    Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RG := by
  classical
  set U := s062U X with hUdef
  set Z := s187bZ B x with hZdef
  -- the clusters
  let f : Fin n → Option (Fin m) := fun v =>
    if v ∈ B then some t else if v ∈ Z then some (hs ⟨v.val % r, Nat.mod_lt _ hr⟩)
    else (s059toF X v).map e
  have hZU : ∀ v ∈ U, v ∉ Z := fun v hv hz => by
    obtain ⟨w, hw, hx⟩ := hhits v hv
    rw [s187b_mem_Z.1 hz |>.2 w hw] at hx; exact Bool.false_ne_true hx
  have hBU' : ∀ v ∈ U, v ∉ B := fun v hv hb => Finset.disjoint_left.1 hBU hb hv
  have fB : ∀ v ∈ B, f v = some t := fun v hv => by simp only [f, hv, ↓reduceIte]
  have fZ : ∀ v ∈ Z, f v = some (hs ⟨v.val % r, Nat.mod_lt _ hr⟩) := fun v hv => by
    have : v ∉ B := (s187b_mem_Z.1 hv).1
    simp only [f, this, hv, ↓reduceIte]
  have fω : ∀ c, ∀ v ∈ X c, f v = some (e c) := fun c v hv => by
    have hU : v ∈ U := s062_sub_U X c hv
    simp only [f, hBU' v hU, hZU v hU, ↓reduceIte, s059toF_some hX hv, Option.map_some]
  have fnone : ∀ v, v ∉ B → v ∉ Z → v ∉ U → f v = none := fun v h1 h2 h3 => by
    have : s059toF X v = none := s059toF_none fun c hc => h3 (s062_sub_U X c hc)
    simp only [f, h1, h2, ↓reduceIte, this, Option.map_none]
  have hcls : ∀ v, (v ∈ B ∧ f v = some t) ∨ (v ∈ Z ∧ ∃ l, f v = some (hs l)) ∨
      (∃ c, v ∈ X c ∧ f v = some (e c)) ∨ (v ∉ B ∧ v ∉ Z ∧ v ∉ U ∧ f v = none) := by
    intro v
    by_cases h1 : v ∈ B
    · exact Or.inl ⟨h1, fB v h1⟩
    by_cases h2 : v ∈ Z
    · exact Or.inr (Or.inl ⟨h2, _, fZ v h2⟩)
    by_cases h3 : v ∈ U
    · obtain ⟨c, hc⟩ := s062_mem_U.1 h3
      exact Or.inr (Or.inr (Or.inl ⟨c, hc, fω c v hc⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, fnone v h1 h2 h3⟩))
  -- a central successor
  have hcen : ∀ u, ∃ w, x (u, w) = true ∧ f w = none := by
    intro u
    obtain ⟨w, hw, hwU⟩ : ∃ w ∈ s147pool (univ \ B) (fun w => s187bCen B u w) x, w ∉ U := by
      by_contra hno
      push Not at hno
      have := card_le_card (show s147pool (univ \ B) (fun w => s187bCen B u w) x ⊆ U from hno)
      have := hC u
      omega
    simp only [s147pool, mem_filter, Finset.mem_sdiff, mem_univ, true_and] at hw
    obtain ⟨hwB, ⟨w', hw', hx'⟩, hx⟩ := hw
    have hwZ : w ∉ Z := fun hz => by
      rw [(s187b_mem_Z.1 hz).2 w' hw'] at hx'; exact Bool.false_ne_true hx'
    exact ⟨w, hx, fnone w hwB hwZ hwU⟩
  -- a successor in each host's part
  have hhs : ∀ u (l : Fin r), ∃ w, x (u, w) = true ∧ f w = some (hs l) := by
    intro u l
    obtain ⟨w, hwl, hwB, hwz, hx⟩ := hB u l.val l.isLt
    have hz : w ∈ Z := s187b_mem_Z.2 ⟨hwB, hwz⟩
    refine ⟨w, hx, ?_⟩
    rw [fZ w hz]
    congr 2
    exact Fin.ext hwl
  have hne_ht : ∀ l, hs l ≠ t := by
    intro l h
    have h1 := (hhost l).2.2 (hs l)
    have h2 := (hhost l).1
    rw [h] at h1 h2
    exact h2 h1
  refine ⟨f, ?_, ⟨fun u v huv => ?_, fun u τ hτ => ?_⟩⟩
  · -- surjective
    intro τ
    rcases τ with _ | u
    · obtain ⟨v, -⟩ := hBne
      obtain ⟨w, -, hw⟩ := hcen v
      exact ⟨w, hw⟩
    rcases hcov u with rfl | ⟨l, rfl⟩ | ⟨c, rfl⟩
    · obtain ⟨v, hv⟩ := hBne
      exact ⟨v, fB v hv⟩
    · obtain ⟨v, -⟩ := hBne
      obtain ⟨w, -, hw⟩ := hhs v l
      exact ⟨w, hw⟩
    · obtain ⟨v, hv⟩ := hXne c
      exact ⟨v, fω c v hv⟩
  · -- forth
    rcases hcls u with ⟨hu, fu⟩ | ⟨hu, l, fu⟩ | ⟨a, hu, fu⟩ | ⟨-, -, -, fu⟩ <;>
    rcases hcls v with ⟨hv, fv⟩ | ⟨hv, l', fv⟩ | ⟨b, hv, fv⟩ | ⟨-, -, -, fv⟩ <;>
    rw [fu, fv] <;> try exact (hc _).1
    all_goals try exact (hc _).2
    · by_contra hl
      rw [hBB hl u hu v hv] at huv; exact Bool.false_ne_true huv
    · exact (hhost l').2.2 _
    · by_contra hl
      rw [hforthB b u v hu hv hl] at huv; exact Bool.false_ne_true huv
    · rw [(s187b_mem_Z.1 hu).2 v hv] at huv; exact (Bool.false_ne_true huv).elim
    · exact (hhost l).2.1 _ (hne_ht l')
    · exact (hhost l).2.1 _ (he b).1
    · exact (he a).2
    · exact (hhost l').2.2 _
    · by_contra hab
      rw [hforth a b u v hu hv hab] at huv; exact Bool.false_ne_true huv
  · -- back
    rcases τ with _ | τ
    · obtain ⟨w, hx, hw⟩ := hcen u
      exact ⟨w, hx, hw⟩
    rcases hcov τ with rfl | ⟨l, rfl⟩ | ⟨c, rfl⟩
    · -- into `P_t`
      rcases hcls u with ⟨hu, fu⟩ | ⟨hu, l, fu⟩ | ⟨a, hu, fu⟩ | ⟨hu, hz, hU, fu⟩
      · rw [fu] at hτ
        obtain ⟨w, hw, hx⟩ := hloop hτ u hu
        exact ⟨w, hx, fB w hw⟩
      · rw [fu] at hτ; exact absurd hτ (hhost l).1
      · obtain ⟨w, hw, hx⟩ := hhits u (s062_sub_U X a hu)
        exact ⟨w, hx, fB w hw⟩
      · have : ¬ (∀ w ∈ B, x (u, w) = false) := fun h => hz (s187b_mem_Z.2 ⟨hu, h⟩)
        push Not at this
        obtain ⟨w, hw, hx⟩ := this
        exact ⟨w, by simpa using hx, fB w hw⟩
    · obtain ⟨w, hx, hw⟩ := hhs u l
      exact ⟨w, hx, hw⟩
    · -- into a small cluster
      have hu : ∀ a, u ∈ X a → s187bRed RG e (some a) (some c) := by
        intro a ha
        rcases hcls u with ⟨hu, -⟩ | ⟨hu, -⟩ | ⟨a', ha', fu⟩ | ⟨-, -, hU, -⟩
        · exact absurd hu (hBU' u (s062_sub_U X a ha))
        · exact absurd hu (hZU u (s062_sub_U X a ha))
        · have : a = a' := by
            by_contra hne; exact Finset.disjoint_left.1 (hX a a' hne) ha ha'
          subst this
          rw [fu] at hτ; exact hτ
        · exact absurd (s062_sub_U X a ha) hU
      have huB : u ∈ B → RG (some t) (some (e c)) := by
        intro hb
        rw [fB u hb] at hτ; exact hτ
      obtain ⟨w, hw, hx⟩ := hback u c hu huB
      exact ⟨w, hx, fω c w hw⟩

end part

end Modal.Random
