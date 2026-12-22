import Maths.Random.S044BCand
import Maths.Statements.S017

/-!
# S44 (monograph Theorem 7.10) for frame `48623`: the chain after a successful candidate

Frame `48623` lacks the arrows `y₂ → y₁`, `y₃ → y₂`, `y₄ → y₃`: the root `r = y₁` (with a loop),
its only child `t = y₂`, the only child `c = y₃` of `t`, and the leaf `d = y₄` under `c`.

For a candidate `S ⊆ V*` and the set `T = Z(S)` of the points outside `V*` that send no arrow
into `S` (the book's `P_t`):

* `s044b_Good1`: every point of `V* ∪ T` sends an arrow into `T`; the set `C` of the other
  points outside `V*` that send no arrow into `T` (the book's `P_c`) has between `cl` and `ch`
  points; and `s044b_Good2` holds for `C`.
* `s044b_Good2`: every point of `S ∪ T ∪ C` sends an arrow into `C`; the set `D'` of the points
  outside `V* ∪ T ∪ C` that send no arrow into `C` and the rest have at least `m` points; and
  `s044b_Good3`: every point sends an arrow into `D'` and into the rest outside `V*`.
* `s044b_mapsOnto`: then the clusters `S`, `T`, `C`, `D = Z(C)` (with its points in `V*`) and
  the rest form a `48623`-partition (Lemma 38, `s059_mapsOnto`).
* `s044b_Front`: the first two items of `s044b_Good1` with any event `Bk C` in place of
  `s044b_Good2` (a back end); `s044b_pr_not_front_le`: it fails with probability at most
  `|V* ∪ T| q^{|T|} + 400/μ_C + ε₂` if `Bk C` looks only at arrows that end in `W1` and fails
  with probability at most `ε₂` for every `C` in the window.
* `s044b_pr_not_good2_le'`: the back end of frame `48623` (stages 2 and 3); each stage is
  conditioned on the arrows that end in the set fixed before (`s059_stage`), and no stage looks
  at an arrow that ends in `V*`.
-/

namespace Modal.S044B

open Modal Modal.Random Finset

variable {n : ℕ} {p : ℝ}

/-! ## The events -/

/-- Stage 3: every point sends an arrow into `d` and into `W2 \ d`. -/
def s044b_Good3 (W2 d : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  s044b_Hit univ d x ∧ s044b_Hit univ (W2 \ d) x

/-- Stage 2, for a given cluster `C` of `c`. -/
def s044b_Good2 (m : ℕ) (S T W1 C : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  s044b_Hit (S ∪ T ∪ C) C x ∧ m ≤ (s044b_Z C (W1 \ C) x).card ∧
    m ≤ ((W1 \ C) \ s044b_Z C (W1 \ C) x).card ∧
    s044b_Good3 (W1 \ C) (s044b_Z C (W1 \ C) x) x

/-- Stage 1, for a given cluster `T` of `t`. -/
def s044b_Good1 (m cl ch : ℕ) (V S T W1 : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  s044b_Hit (V ∪ T) T x ∧ cl ≤ (s044b_Z T W1 x).card ∧ (s044b_Z T W1 x).card ≤ ch ∧
    s044b_Good2 m S T W1 (s044b_Z T W1 x) x

lemma s044b_good3_congr {W2 d : Finset (Fin n)} {x y : Fin n × Fin n → Bool} (hd : d ⊆ W2)
    (h : ∀ u, ∀ v ∈ W2, x (u, v) = y (u, v)) : s044b_Good3 W2 d x ↔ s044b_Good3 W2 d y := by
  unfold s044b_Good3
  rw [s044b_Hit_congr (x := x) (y := y) fun u _ v hv => h u v (hd hv),
    s044b_Hit_congr (x := x) (y := y) fun u _ v hv => h u v (mem_sdiff.1 hv).1]

lemma s044b_good2_congr {m : ℕ} {S T W1 C : Finset (Fin n)} {x y : Fin n × Fin n → Bool}
    (hC : C ⊆ W1) (h : ∀ u, ∀ v ∈ W1, x (u, v) = y (u, v)) :
    s044b_Good2 m S T W1 C x ↔ s044b_Good2 m S T W1 C y := by
  unfold s044b_Good2
  have hZ : s044b_Z C (W1 \ C) x = s044b_Z C (W1 \ C) y :=
    s044b_Z_congr fun u _ v hv => h u v (hC hv)
  rw [s044b_Hit_congr (x := x) (y := y) fun u _ v hv => h u v (hC hv), hZ,
    s044b_good3_congr (x := x) (y := y) (s044b_Z_subset _ _ _)
      fun u v hv => h u v (mem_sdiff.1 hv).1]

lemma s044b_good1_congr {m cl ch : ℕ} {V S T W1 : Finset (Fin n)}
    {x y : Fin n × Fin n → Bool} (h : ∀ u, ∀ v ∈ T ∪ W1, x (u, v) = y (u, v)) :
    s044b_Good1 m cl ch V S T W1 x ↔ s044b_Good1 m cl ch V S T W1 y := by
  unfold s044b_Good1
  have hZ : s044b_Z T W1 x = s044b_Z T W1 y :=
    s044b_Z_congr fun u _ v hv => h u v (mem_union_left _ hv)
  rw [s044b_Hit_congr (x := x) (y := y) fun u _ v hv => h u v (mem_union_left _ hv), hZ,
    s044b_good2_congr (x := x) (y := y) (s044b_Z_subset _ _ _)
      fun u v hv => h u v (mem_union_right _ hv)]

/-- **The front end** for a given cluster `T` of `t` and any back end `Bk`: every point of
`V ∪ T` sends an arrow into `T`, the set `C` of the points of `W1` that send no arrow into `T`
has between `cl` and `ch` points, and the back end holds for `C`. -/
def s044b_Front (cl ch : ℕ) (Bk : Finset (Fin n) → (Fin n × Fin n → Bool) → Prop)
    (V T W1 : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  s044b_Hit (V ∪ T) T x ∧ cl ≤ (s044b_Z T W1 x).card ∧ (s044b_Z T W1 x).card ≤ ch ∧
    Bk (s044b_Z T W1 x) x

lemma s044b_good1_iff_front {m cl ch : ℕ} {V S T W1 : Finset (Fin n)}
    {x : Fin n × Fin n → Bool} :
    s044b_Good1 m cl ch V S T W1 x ↔ s044b_Front cl ch (s044b_Good2 m S T W1) V T W1 x :=
  Iff.rfl

lemma s044b_front_congr {cl ch : ℕ} {Bk : Finset (Fin n) → (Fin n × Fin n → Bool) → Prop}
    {V T W1 : Finset (Fin n)}
    (hdep : ∀ C, C ⊆ W1 → Random.DependsOn (Bk C) ({i | i.2 ∈ W1} : Set (Fin n × Fin n)))
    {x y : Fin n × Fin n → Bool} (h : ∀ u, ∀ v ∈ T ∪ W1, x (u, v) = y (u, v)) :
    s044b_Front cl ch Bk V T W1 x ↔ s044b_Front cl ch Bk V T W1 y := by
  unfold s044b_Front
  have hZ : s044b_Z T W1 x = s044b_Z T W1 y :=
    s044b_Z_congr fun u _ v hv => h u v (mem_union_left _ hv)
  rw [s044b_Hit_congr (x := x) (y := y) fun u _ v hv => h u v (mem_union_left _ hv), hZ,
    hdep _ (s044b_Z_subset _ _ _) x y fun i hi => h i.1 i.2 (mem_union_right _ hi)]

/-- The back end of frame `48623` looks only at arrows that end in `W1`. -/
lemma s044b_good2_dependsOn (m : ℕ) (S T W1 : Finset (Fin n)) (C : Finset (Fin n))
    (hC : C ⊆ W1) :
    Random.DependsOn (s044b_Good2 m S T W1 C) ({i | i.2 ∈ W1} : Set (Fin n × Fin n)) :=
  fun _ _ h => s044b_good2_congr hC fun u v hv => h (u, v) hv

/-! ## The partition -/

/-- The map of four clusters; the rest goes to the central point. -/
def s044b_f (A B C D : Finset (Fin n)) (v : Fin n) : Option (Fin 4) :=
  if v ∈ A then some 0 else if v ∈ B then some 1 else if v ∈ C then some 2
  else if v ∈ D then some 3 else none

lemma s044b_f0 {A B C D : Finset (Fin n)} {v : Fin n} :
    s044b_f A B C D v = some 0 ↔ v ∈ A := by
  unfold s044b_f; split_ifs <;> simp_all

lemma s044b_f1 {A B C D : Finset (Fin n)} {v : Fin n} :
    s044b_f A B C D v = some 1 ↔ v ∉ A ∧ v ∈ B := by
  unfold s044b_f; split_ifs <;> simp_all

lemma s044b_f2 {A B C D : Finset (Fin n)} {v : Fin n} :
    s044b_f A B C D v = some 2 ↔ v ∉ A ∧ v ∉ B ∧ v ∈ C := by
  unfold s044b_f; split_ifs <;> simp_all

lemma s044b_f3 {A B C D : Finset (Fin n)} {v : Fin n} :
    s044b_f A B C D v = some 3 ↔ v ∉ A ∧ v ∉ B ∧ v ∉ C ∧ v ∈ D := by
  unfold s044b_f; split_ifs <;> simp_all

lemma s044b_fnone {A B C D : Finset (Fin n)} {v : Fin n} :
    s044b_f A B C D v = none ↔ v ∉ A ∧ v ∉ B ∧ v ∉ C ∧ v ∉ D := by
  unfold s044b_f; split_ifs <;> simp_all

/-- The absent arrows of frame `48623`. -/
lemma s044b_absent : ∀ a b : Option (Fin 4), ¬ s017codeFrame 4 48623 a b →
    (a = some 1 ∧ b = some 0) ∨ (a = some 2 ∧ b = some 1) ∨ (a = some 3 ∧ b = some 2) := by
  decide

lemma s044b_present : ∀ a : Option (Fin 4),
    (s017codeFrame 4 48623 a (some 0) → a ≠ some 1) ∧
    (s017codeFrame 4 48623 a (some 1) → a ≠ some 2) ∧
    (s017codeFrame 4 48623 a (some 2) → a ≠ some 3) := by
  decide

/-- **The partition**: a successful candidate `S` with `T = Z(S)` and `Good1` give a
`48623`-partition. -/
theorem s044b_mapsOnto {m cl ch : ℕ} {V W S T : Finset (Fin n)} {x : Fin n × Fin n → Bool}
    (hVW : ∀ v, v ∈ V ∨ v ∈ W) (hdisj : Disjoint V W) (hSV : S ⊆ V) (hS : S.Nonempty)
    (hT : T = s044b_Z S W x) (hTne : T.Nonempty) (hHit : s044b_Hit V S x) (hcl : 1 ≤ cl)
    (hG : s044b_Good1 m cl ch V S T (W \ T) x) :
    MapsOnto (fun u v : Fin n => x (u, v) = true) (s017codeFrame 4 48623) := by
  classical
  obtain ⟨hH1, hc1, -, hH2, -, -, hH3, hH4⟩ := hG
  set C := s044b_Z T (W \ T) x with hC
  set D' := s044b_Z C ((W \ T) \ C) x with hD'
  set D := s044b_Z C (univ \ (S ∪ T ∪ C)) x with hD
  have hTW : T ⊆ W := hT ▸ s044b_Z_subset _ _ _
  have hWS : ∀ v ∈ W, v ∉ S := fun v hv hs => Finset.disjoint_left.1 hdisj (hSV hs) hv
  have hCW : ∀ v ∈ C, v ∈ W ∧ v ∉ T := fun v hv => mem_sdiff.1 (s044b_Z_subset _ _ _ hv)
  have hDm : ∀ v, v ∈ D ↔ (v ∉ S ∧ v ∉ T ∧ v ∉ C) ∧ ∀ w ∈ C, x (v, w) = false := by
    intro v
    rw [hD, s044b_mem_Z]
    simp only [mem_sdiff, mem_univ, true_and, mem_union, not_or, and_assoc]
  have hD'm : ∀ v, v ∈ D' ↔ ((v ∈ W ∧ v ∉ T) ∧ v ∉ C) ∧ ∀ w ∈ C, x (v, w) = false := by
    intro v
    rw [hD', s044b_mem_Z]
    simp only [mem_sdiff]
  have hCne : C.Nonempty := Finset.card_pos.1 (lt_of_lt_of_le hcl hc1)
  set f := s044b_f S T C D with hf
  have f0 : ∀ v, v ∈ S → f v = some 0 := fun v hv => s044b_f0.2 hv
  have f1 : ∀ v, v ∈ T → f v = some 1 := fun v hv => s044b_f1.2 ⟨hWS v (hTW hv), hv⟩
  have f2 : ∀ v, v ∈ C → f v = some 2 := fun v hv =>
    s044b_f2.2 ⟨hWS v (hCW v hv).1, (hCW v hv).2, hv⟩
  have f3 : ∀ v, v ∈ D' → f v = some 3 := fun v hv => by
    obtain ⟨⟨⟨hw, ht⟩, hc⟩, hx⟩ := (hD'm v).1 hv
    exact s044b_f3.2 ⟨hWS v hw, ht, hc, (hDm v).2 ⟨⟨hWS v hw, ht, hc⟩, hx⟩⟩
  have fn : ∀ v, v ∈ ((W \ T) \ C) \ D' → f v = none := fun v hv => by
    obtain ⟨hv1, hv2⟩ := mem_sdiff.1 hv
    obtain ⟨hv3, hc⟩ := mem_sdiff.1 hv1
    obtain ⟨hw, ht⟩ := mem_sdiff.1 hv3
    refine s044b_fnone.2 ⟨hWS v hw, ht, hc, fun hd => hv2 ?_⟩
    exact (hD'm v).2 ⟨⟨⟨hw, ht⟩, hc⟩, ((hDm v).1 hd).2⟩
  obtain ⟨s0, hs0⟩ := hS
  refine s059_mapsOnto _ x f (fun t => univ.filter fun v => f v = t) (fun v t => by simp)
    (fun t => ?_) (fun a b hab u hu v hv => ?_) (fun a b hab u hu => ?_)
  · -- the clusters are not empty
    rcases t with _ | i
    · obtain ⟨v, hv, -⟩ := hH4 s0 (mem_univ _)
      exact ⟨v, by simp [fn v hv]⟩
    · fin_cases i
      · exact ⟨s0, by simp [f0 s0 hs0]⟩
      · obtain ⟨v, hv⟩ := hTne; exact ⟨v, by simp [f1 v hv]⟩
      · obtain ⟨v, hv⟩ := hCne; exact ⟨v, by simp [f2 v hv]⟩
      · obtain ⟨v, hv, -⟩ := hH3 s0 (mem_univ _)
        exact ⟨v, by simp [f3 v hv]⟩
  · -- no arrow where the frame has none
    have hu' : f u = a := by simpa using hu
    have hv' : f v = b := by simpa using hv
    rcases s044b_absent a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have huT : u ∈ T := (s044b_f1.1 hu').2
      rw [hT] at huT
      exact (s044b_mem_Z.1 huT).2 v (s044b_f0.1 hv')
    · have huC : u ∈ C := (s044b_f2.1 hu').2.2
      exact (s044b_mem_Z.1 huC).2 v (s044b_f1.1 hv').2
    · have huD : u ∈ D := (s044b_f3.1 hu').2.2.2
      exact ((hDm u).1 huD).2 v (s044b_f2.1 hv').2.2
  · -- an arrow into every cluster the frame asks for
    have hu' : f u = a := by simpa using hu
    obtain ⟨p0, p1, p2⟩ := s044b_present a
    rcases b with _ | i
    · obtain ⟨v, hv, hx⟩ := hH4 u (mem_univ _)
      exact ⟨v, by simp [fn v hv], hx⟩
    · fin_cases i
      · -- into `S`
        have hne : f u ≠ some 1 := hu' ▸ p0 hab
        have : ∃ v ∈ S, x (u, v) = true := by
          rcases hVW u with huV | huW
          · exact hHit u huV
          · refine s044b_hit_of_not_mem_Z huW fun hz => hne ?_
            exact f1 u (hT ▸ hz)
        obtain ⟨v, hv, hx⟩ := this
        exact ⟨v, by simp [f0 v hv], hx⟩
      · -- into `T`
        have hne : f u ≠ some 2 := hu' ▸ p1 hab
        have : ∃ v ∈ T, x (u, v) = true := by
          by_cases huVT : u ∈ V ∪ T
          · exact hH1 u huVT
          · rw [mem_union, not_or] at huVT
            have huW : u ∈ W := (hVW u).resolve_left huVT.1
            refine s044b_hit_of_not_mem_Z (R := W \ T) (mem_sdiff.2 ⟨huW, huVT.2⟩)
              fun hz => hne (f2 u hz)
        obtain ⟨v, hv, hx⟩ := this
        exact ⟨v, by simp [f1 v hv], hx⟩
      · -- into `C`
        have hne : f u ≠ some 3 := hu' ▸ p2 hab
        have : ∃ v ∈ C, x (u, v) = true := by
          by_cases huS : u ∈ S ∪ T ∪ C
          · exact hH2 u huS
          · refine s044b_hit_of_not_mem_Z (R := univ \ (S ∪ T ∪ C))
              (mem_sdiff.2 ⟨mem_univ _, huS⟩) fun hz => hne ?_
            simp only [mem_union, not_or] at huS
            exact s044b_f3.2 ⟨huS.1.1, huS.1.2, huS.2, hz⟩
        obtain ⟨v, hv, hx⟩ := this
        exact ⟨v, by simp [f2 v hv], hx⟩
      · -- into `D`
        obtain ⟨v, hv, hx⟩ := hH3 u (mem_univ _)
        exact ⟨v, by simp [f3 v hv], hx⟩

/-! ## The probabilities of the stages -/

lemma s044b_pr_not_good3_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (W2 d : Finset (Fin n)) :
    pr p (fun x => ¬ s044b_Good3 W2 d x) ≤
      n * (1 - p) ^ d.card + n * (1 - p) ^ (W2 \ d).card := by
  have h1 := s044b_pr_not_hit_le (p := p) hp hp1 (univ : Finset (Fin n)) d
  have h2 := s044b_pr_not_hit_le (p := p) hp hp1 (univ : Finset (Fin n)) (W2 \ d)
  rw [Finset.card_univ, Fintype.card_fin] at h1 h2
  refine le_trans (pr_mono hp hp1 fun x h => ?_) ((pr_or_le hp hp1 _ _).trans (add_le_add h1 h2))
  unfold s044b_Good3 at h
  by_cases h' : s044b_Hit univ d x
  · exact Or.inr fun h'' => h ⟨h', h''⟩
  · exact Or.inl h'

/-- Stage 2 for a fixed `C ⊆ W1`: the mean `μ` of `|D'|` with `2m ≤ μ` and
`3μ/2 + m ≤ |W1 \ C|`. -/
theorem s044b_pr_not_good2_le (hp0 : 0 < p) (hp1 : p < 1) {m : ℕ} (hm : 1 ≤ m)
    (S T W1 C : Finset (Fin n))
    (hμ : 2 * (m : ℝ) ≤ (W1 \ C).card * (1 - p) ^ C.card)
    (hup : 3 / 2 * ((W1 \ C).card * (1 - p) ^ C.card) + m ≤ (W1 \ C).card) :
    pr p (fun x => ¬ s044b_Good2 m S T W1 C x) ≤
      (S ∪ T ∪ C).card * (1 - p) ^ C.card + 4 / ((W1 \ C).card * (1 - p) ^ C.card) +
        (n * (1 - p) ^ m + n * (1 - p) ^ m) := by
  classical
  have hp : 0 ≤ p := hp0.le
  have hp1' : p ≤ 1 := hp1.le
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  set W2 := W1 \ C with hW2
  set μ : ℝ := W2.card * (1 - p) ^ C.card with hμdef
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hμ0 : 0 < μ := by linarith
  let g : (Fin n × Fin n → Bool) → Finset (Fin n) := fun x => s044b_Z C W2 x
  let G : Finset (Fin n) → Prop := fun d => d ⊆ W2 ∧ m ≤ d.card ∧ m ≤ (W2 \ d).card
  have hA := s044b_pr_not_hit_le (p := p) hp hp1' (S ∪ T ∪ C) C
  have hB : pr p (fun x => 1 / 2 * μ ≤ |((g x).card : ℝ) - μ|) ≤ 4 / μ := by
    have := s059_dev_rows (p := p) hp hp1' W2 C (δ := 1 / 2) (by norm_num) hμ0
    have e : 1 / ((1 / 2 : ℝ) ^ 2 * μ) = 4 / μ := by field_simp; norm_num
    rw [← e]; exact this
  have hCs : pr p (fun x => G (g x) ∧ ¬ s044b_Good3 W2 (g x) x) ≤
      n * (1 - p) ^ m + n * (1 - p) ^ m := by
    refine s059_stage hp hp1' (K := {i | i.2 ∈ C}) g
      (fun x y h => s044b_Z_congr fun u _ v hv => h (u, v) hv) G
      (fun d x => ¬ s044b_Good3 W2 d x) (fun d hd => ?_) (by positivity) (fun d hd => ?_)
    · refine Random.DependsOn.not fun x y h => ?_
      exact s044b_good3_congr hd.1 fun u v hv => h (u, v) (by
        change ¬ v ∈ C
        exact (mem_sdiff.1 hv).2)
    · refine (s044b_pr_not_good3_le hp hp1' W2 d).trans (add_le_add ?_ ?_)
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1 hd.2.1)
          (Nat.cast_nonneg n)
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1 hd.2.2)
          (Nat.cast_nonneg n)
  refine le_trans (pr_mono hp hp1' fun x h => ?_) ((pr_or_le hp hp1' _ _).trans
    (add_le_add ((pr_or_le hp hp1' _ _).trans (add_le_add hA hB)) hCs))
  by_cases h1 : s044b_Hit (S ∪ T ∪ C) C x
  swap
  · exact Or.inl (Or.inl h1)
  by_cases h2 : 1 / 2 * μ ≤ |((g x).card : ℝ) - μ|
  · exact Or.inl (Or.inr h2)
  right
  obtain ⟨h3, h4⟩ := s059_dev_le h2
  have hsub : g x ⊆ W2 := s044b_Z_subset _ _ _
  have hc1 : m ≤ (g x).card := by
    have : (m : ℝ) < (g x).card := by linarith
    exact_mod_cast this.le
  have hc2 : m ≤ (W2 \ g x).card := by
    have e : ((W2 \ g x).card : ℝ) = W2.card - (g x).card := by
      rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    have : (m : ℝ) ≤ (W2 \ g x).card := by rw [e]; linarith
    exact_mod_cast this
  refine ⟨⟨hsub, hc1, hc2⟩, fun h5 => h ⟨h1, hc1, hc2, h5⟩⟩

/-- **Stage 1 for a fixed `T`, with any back end** `Bk C` that looks only at arrows ending in
`W1`, given a bound `ε₂` for it uniform in `C`. -/
theorem s044b_pr_not_front_le (hp0 : 0 < p) (hp1 : p < 1) {cl ch : ℕ}
    (Bk : Finset (Fin n) → (Fin n × Fin n → Bool) → Prop)
    (V T W1 : Finset (Fin n)) (hTW : Disjoint T W1)
    (hdep : ∀ C, C ⊆ W1 → Random.DependsOn (Bk C) ({i | i.2 ∈ W1} : Set (Fin n × Fin n)))
    (hμ0 : 0 < (W1.card : ℝ) * (1 - p) ^ T.card)
    (hlo : (cl : ℝ) ≤ 19 / 20 * (W1.card * (1 - p) ^ T.card))
    (hhi : 21 / 20 * ((W1.card : ℝ) * (1 - p) ^ T.card) ≤ ch) {ε₂ : ℝ} (hε0 : 0 ≤ ε₂)
    (hε : ∀ C : Finset (Fin n), C ⊆ W1 → cl ≤ C.card → C.card ≤ ch →
      pr p (fun x => ¬ Bk C x) ≤ ε₂) :
    pr p (fun x => ¬ s044b_Front cl ch Bk V T W1 x) ≤
      (V ∪ T).card * (1 - p) ^ T.card + 400 / (W1.card * (1 - p) ^ T.card) + ε₂ := by
  classical
  have hp : 0 ≤ p := hp0.le
  have hp1' : p ≤ 1 := hp1.le
  set μ : ℝ := W1.card * (1 - p) ^ T.card with hμdef
  let g : (Fin n × Fin n → Bool) → Finset (Fin n) := fun x => s044b_Z T W1 x
  let G : Finset (Fin n) → Prop := fun C => C ⊆ W1 ∧ cl ≤ C.card ∧ C.card ≤ ch
  have hA := s044b_pr_not_hit_le (p := p) hp hp1' (V ∪ T) T
  have hB : pr p (fun x => 1 / 20 * μ ≤ |((g x).card : ℝ) - μ|) ≤ 400 / μ := by
    have := s059_dev_rows (p := p) hp hp1' W1 T (δ := 1 / 20) (by norm_num) hμ0
    have e : 1 / ((1 / 20 : ℝ) ^ 2 * μ) = 400 / μ := by field_simp; norm_num
    rw [← e]; exact this
  have hCs : pr p (fun x => G (g x) ∧ ¬ Bk (g x) x) ≤ ε₂ := by
    refine s059_stage hp hp1' (K := {i | i.2 ∈ T}) g
      (fun x y h => s044b_Z_congr fun u _ v hv => h (u, v) hv) G
      (fun C x => ¬ Bk C x) (fun C hC => ?_) hε0
      (fun C hC => hε C hC.1 hC.2.1 hC.2.2)
    have hsub : ({i | i.2 ∈ W1} : Set (Fin n × Fin n)) ⊆ ({i | i.2 ∈ T} : Set _)ᶜ :=
      fun i hi hiT => Finset.disjoint_left.1 hTW hiT hi
    exact ((hdep C hC.1).mono hsub).not
  refine le_trans (pr_mono hp hp1' fun x h => ?_) ((pr_or_le hp hp1' _ _).trans
    (add_le_add ((pr_or_le hp hp1' _ _).trans (add_le_add hA hB)) hCs))
  by_cases h1 : s044b_Hit (V ∪ T) T x
  swap
  · exact Or.inl (Or.inl h1)
  by_cases h2 : 1 / 20 * μ ≤ |((g x).card : ℝ) - μ|
  · exact Or.inl (Or.inr h2)
  right
  obtain ⟨h3, h4⟩ := s059_dev_le h2
  have hc1 : cl ≤ (g x).card := by
    have : (cl : ℝ) < (g x).card := by linarith
    exact_mod_cast this.le
  have hc2 : (g x).card ≤ ch := by
    have : ((g x).card : ℝ) < ch := by linarith
    exact_mod_cast this.le
  exact ⟨⟨s044b_Z_subset _ _ _, hc1, hc2⟩, fun h5 => h ⟨h1, hc1, hc2, h5⟩⟩

/-- Stages 2 and 3 for a fixed `C` in the window, with bounds uniform in `C`. -/
theorem s044b_pr_not_good2_le' (hp0 : 0 < p) (hp1 : p < 1) {m cl ch : ℕ} (hm : 1 ≤ m)
    (S T W1 C : Finset (Fin n)) (hcl : 1 ≤ cl) (hq : (1 - p) ^ cl ≤ 1 / 2)
    (hD : 4 * (m : ℝ) ≤ ((W1.card : ℝ) - ch) * (1 - p) ^ ch)
    (hC : C ⊆ W1) (hc1 : cl ≤ C.card) (hc2 : C.card ≤ ch) :
    pr p (fun x => ¬ s044b_Good2 m S T W1 C x) ≤
      ((S.card : ℝ) + T.card + ch) * (1 - p) ^ cl + 1 / m +
        (n * (1 - p) ^ m + n * (1 - p) ^ m) := by
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hclR : (1 : ℝ) ≤ cl := by exact_mod_cast hcl
  have hch0 : 0 < (W1.card : ℝ) - ch := by
    by_contra h
    rw [not_lt] at h
    have : ((W1.card : ℝ) - ch) * (1 - p) ^ ch ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h (pow_nonneg hq0.le _)
    linarith
  have hc2R : (C.card : ℝ) ≤ ch := by exact_mod_cast hc2
  have hW2 : ((W1 \ C).card : ℝ) = W1.card - C.card := by
    rw [Finset.card_sdiff_of_subset hC, Nat.cast_sub (Finset.card_le_card hC)]
  have hW2ge : (W1.card : ℝ) - ch ≤ (W1 \ C).card := by rw [hW2]; linarith
  have hW2pos : (0 : ℝ) < (W1 \ C).card := by linarith
  have hqC1 : (1 - p) ^ ch ≤ (1 - p) ^ C.card := pow_le_pow_of_le_one hq0.le hq1 hc2
  have hqC2 : (1 - p) ^ C.card ≤ (1 - p) ^ cl := pow_le_pow_of_le_one hq0.le hq1 hc1
  have hqC0 : 0 < (1 - p) ^ C.card := pow_pos hq0 _
  have hμge : 4 * (m : ℝ) ≤ (W1 \ C).card * (1 - p) ^ C.card :=
    hD.trans (mul_le_mul hW2ge hqC1 (pow_nonneg hq0.le _) hW2pos.le)
  have hμle : ((W1 \ C).card : ℝ) * (1 - p) ^ C.card ≤ (W1 \ C).card * (1 / 2) :=
    mul_le_mul_of_nonneg_left (hqC2.trans hq) hW2pos.le
  have hbig : 4 * (m : ℝ) ≤ (W1 \ C).card := by
    have : ((W1 \ C).card : ℝ) * (1 - p) ^ C.card ≤ (W1 \ C).card * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ hq0.le hq1) hW2pos.le
    linarith
  refine (s044b_pr_not_good2_le hp0 hp1 hm S T W1 C (by linarith) (by linarith)).trans ?_
  have hcard : ((S ∪ T ∪ C).card : ℝ) ≤ (S.card : ℝ) + T.card + ch := by
    have h1 : (S ∪ T ∪ C).card ≤ S.card + T.card + C.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have h2 : ((S ∪ T ∪ C).card : ℝ) ≤ (S.card : ℝ) + T.card + C.card := by exact_mod_cast h1
    linarith
  have ht1 : ((S ∪ T ∪ C).card : ℝ) * (1 - p) ^ C.card ≤
      ((S.card : ℝ) + T.card + ch) * (1 - p) ^ cl :=
    mul_le_mul hcard hqC2 hqC0.le (by positivity)
  have ht2 : 4 / (((W1 \ C).card : ℝ) * (1 - p) ^ C.card) ≤ 1 / m := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  linarith

end Modal.S044B
