import Maths.Statements.S171.Defs
import Maths.Modal.Congruence
import Maths.Modal.Preservation
import Mathlib.Data.Fintype.Powerset

/-!
# S171: the two lemmas on the frames `Z_k`

Source: the note `thesis/note/ml-as-not-finitely-axiomatisable.tex` of the companion repository,
section "The frames `Z_k` and two lemmas" and the proof of the main theorem.

Points are `Option (Fin k)`: `none` is the central point `x`, `some i` is `y_{i+1}`. Fix a
valuation `V` of `r` variables on `Z_k`.

* `zpred k j`: the index of `y_{j-1}` (indices mod `k`).
* `ZkPlus k j`: `Z_k` with the arrow `y_{j-1} → y_j` added.
* `IsSingular k V m j`: `{y_j}` is the extension of a formula of depth at most `m` in `(Z_k, V)`.
* `invisible` (Lemma "invisible"): if `y_j` is not `(d-1)`-singular, formulae of depth `≤ d`
  have the same truth values in `(Z_k, V)` and `(Z_k⁺, V)`.
* `card_singular_le` (Lemma "singular"): at most `(m+1)·2^r` points are `m`-singular. The proof
  avoids Boolean algebras: with `T_0 = ∅`, `T_{m+1} = {y_{i-1} : y_i ∈ S_m}`, two points outside
  `T_m` in the same cell satisfy the same formulae of depth `≤ m` (`sat_eq_of_cell`), so an
  `m`-singular point outside `T_m` is determined by its cell; hence `|S_m| ≤ |T_m| + 2^r` and
  `|T_{m+1}| ≤ |S_m|`.
* `ZkPlus_iso_Pk`: `Z_k⁺ ≅ P_k` (relabel `u_i = y_{j+i-1}`); `Zk_central`, `Pk_central`.
-/

namespace Modal

open Formula

/-- The index of `y_{j-1}`: `(j + k - 1) mod k`. -/
def zpred (k : ℕ) (j : Fin k) : Fin k :=
  ⟨(j.val + k - 1) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩

/-- `Z_k` with the arrow `y_{j-1} → y_j` added. -/
def ZkPlus (k : ℕ) (j : Fin k) (u v : Option (Fin k)) : Prop :=
  Zk k u v ∨ (u = some (zpred k j) ∧ v = some j)

/-- `y_j` is `m`-singular: `{y_j}` is the extension of a formula of depth at most `m`. -/
def IsSingular {r : ℕ} (k : ℕ) (V : Fin r → Set (Option (Fin k))) (m : ℕ) (j : Fin k) : Prop :=
  ∃ φ : Formula (Fin r), φ.depth ≤ m ∧ ∀ w, Sat (Zk k) V φ w ↔ w = some j

/-! ## Arithmetic mod `k` -/

lemma mod_two_cases (x k : ℕ) (h : x < 2 * k) :
    (x < k ∧ x % k = x) ∨ (k ≤ x ∧ x % k = x - k) := by
  by_cases hx : x < k
  · exact Or.inl ⟨hx, Nat.mod_eq_of_lt hx⟩
  · refine Or.inr ⟨by omega, ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

lemma succ_zpred {k : ℕ} (j : Fin k) : ((zpred k j).val + 1) % k = j.val := by
  have hj := j.isLt
  simp only [zpred]
  rcases mod_two_cases (j.val + k - 1) k (by omega) with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rw [h1]
  · rcases mod_two_cases (j.val + k - 1 + 1) k (by omega) with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;>
      omega
  · rcases mod_two_cases (j.val + k - 1 - k + 1) k (by omega) with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
      rw [h2] <;> omega

lemma zpred_eq_of_succ {k : ℕ} (a b : Fin k) (h : b.val = (a.val + 1) % k) : zpred k b = a := by
  have ha := a.isLt
  apply Fin.ext
  simp only [zpred]
  rcases mod_two_cases (a.val + 1) k (by omega) with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rw [h1] at h <;>
  rcases mod_two_cases (b.val + k - 1) k (by omega) with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> omega

/-! ## One added arrow -/

variable {k r : ℕ}

/-- A point `y_a` sees every point except `y_{a+1}`. -/
lemma zk_of_ne {a b : Fin k} (hb : b.val = (a.val + 1) % k) {v : Option (Fin k)}
    (hv : v ≠ some b) : Zk k (some a) v := by
  cases v with
  | none => trivial
  | some c =>
    show c.val ≠ (a.val + 1) % k
    intro h
    exact hv (congrArg some (Fin.ext (h.trans hb.symm)))

/-- In `Z_k`, `◇X` holds at `w` iff `X ≠ ∅`, unless `X = {y_i}` and `w = y_{i-1}`. -/
lemma exists_zk_iff (P : Option (Fin k) → Prop) (w : Option (Fin k))
    (h : ∀ i, (∀ v, P v ↔ v = some i) → w ≠ some (zpred k i)) :
    (∃ v, Zk k w v ∧ P v) ↔ ∃ v, P v := by
  refine ⟨fun ⟨v, _, hv⟩ => ⟨v, hv⟩, fun ⟨v, hv⟩ => ?_⟩
  by_cases hz : Zk k w v
  · exact ⟨v, hz, hv⟩
  rcases w with _ | a
  · exact absurd trivial hz
  rcases v with _ | b
  · exact absurd trivial hz
  have hb : b.val = (a.val + 1) % k := not_not.1 hz
  by_cases hu : ∀ v', P v' ↔ v' = some b
  · exact absurd (by rw [zpred_eq_of_succ a b hb]) (h b hu)
  push Not at hu
  obtain ⟨v', hv'⟩ := hu
  rcases hv' with ⟨hp, hne⟩ | ⟨hnp, rfl⟩
  · exact ⟨v', zk_of_ne hb hne, hp⟩
  · exact absurd hv hnp

/-- The `□` form of `exists_zk_iff`. -/
lemma forall_zk_iff (P : Option (Fin k) → Prop) (w : Option (Fin k))
    (h : ∀ i, (∀ v, ¬ P v ↔ v = some i) → w ≠ some (zpred k i)) :
    (∀ v, Zk k w v → P v) ↔ ∀ v, P v := by
  have key := exists_zk_iff (fun v => ¬ P v) w h
  refine ⟨fun H v => ?_, fun H v _ => H v⟩
  by_contra hv
  obtain ⟨v', hz, hv'⟩ := key.2 ⟨v, hv⟩
  exact hv' (H v' hz)

/-- Adding `y_{j-1} → y_j` changes `◇X` only if `X = {y_j}`. -/
lemma exists_zkPlus_iff (j : Fin k) (P : Option (Fin k) → Prop) (w : Option (Fin k))
    (hP : ¬ ∀ v, P v ↔ v = some j) :
    (∃ v, ZkPlus k j w v ∧ P v) ↔ ∃ v, Zk k w v ∧ P v := by
  refine ⟨?_, fun ⟨v, hz, hv⟩ => ⟨v, Or.inl hz, hv⟩⟩
  rintro ⟨v, hz | ⟨rfl, rfl⟩, hv⟩
  · exact ⟨v, hz, hv⟩
  push Not at hP
  obtain ⟨v', hv'⟩ := hP
  rcases hv' with ⟨hp, hne⟩ | ⟨hnp, rfl⟩
  · exact ⟨v', zk_of_ne (succ_zpred j).symm hne, hp⟩
  · exact absurd hv hnp

/-- The `□` form of `exists_zkPlus_iff`. -/
lemma forall_zkPlus_iff (j : Fin k) (P : Option (Fin k) → Prop) (w : Option (Fin k))
    (hP : ¬ ∀ v, ¬ P v ↔ v = some j) :
    (∀ v, ZkPlus k j w v → P v) ↔ ∀ v, Zk k w v → P v := by
  have key := exists_zkPlus_iff j (fun v => ¬ P v) w hP
  refine ⟨fun H v hz => H v (Or.inl hz), fun H v hz => ?_⟩
  by_contra hv
  obtain ⟨v', hz', hv'⟩ := key.1 ⟨v, hz, hv⟩
  exact hv' (H v' hz')

/-- **Lemma "invisible"**: if `y_j` is not `(d-1)`-singular, every formula of depth `≤ d` has
the same truth value at every point of `(Z_k, V)` and of `(Z_k⁺, V)`. (The hypotheses `2 ≤ k`
and `1 ≤ d` of the note are not needed.) -/
theorem invisible (_hk : 2 ≤ k) (V : Fin r → Set (Option (Fin k))) (d : ℕ) (_hd : 1 ≤ d)
    (j : Fin k) (hj : ¬ IsSingular k V (d - 1) j) (φ : Formula (Fin r)) (hφ : φ.depth ≤ d)
    (w : Option (Fin k)) : Sat (Zk k) V φ w ↔ Sat (ZkPlus k j) V φ w := by
  induction φ generalizing w with
  | var a => exact Iff.rfl
  | falsum => exact Iff.rfl
  | neg φ ih =>
    simp only [sat_neg]
    rw [ih (by simpa [Formula.depth] using hφ)]
  | conj φ ψ ih1 ih2 =>
    simp only [Formula.depth, max_le_iff] at hφ
    simp only [sat_conj]
    rw [ih1 hφ.1, ih2 hφ.2]
  | disj φ ψ ih1 ih2 =>
    simp only [Formula.depth, max_le_iff] at hφ
    simp only [sat_disj]
    rw [ih1 hφ.1, ih2 hφ.2]
  | imp φ ψ ih1 ih2 =>
    simp only [Formula.depth, max_le_iff] at hφ
    simp only [sat_imp]
    rw [ih1 hφ.1, ih2 hφ.2]
  | box β ih =>
    simp only [Formula.depth] at hφ
    have ih' := ih (by omega)
    simp only [sat_box]
    simp_rw [← ih']
    refine (forall_zkPlus_iff j _ w fun h => hj ?_).symm
    exact ⟨β.neg, by simp only [Formula.depth]; omega, fun v => h v⟩
  | dia β ih =>
    simp only [Formula.depth] at hφ
    have ih' := ih (by omega)
    simp only [sat_dia]
    simp_rw [← ih']
    refine (exists_zkPlus_iff j _ w fun h => hj ?_).symm
    exact ⟨β, by omega, fun v => h v⟩

/-! ## Counting the singular points -/

open Classical in
/-- `S_m`: the `m`-singular points. -/
noncomputable def singSet (V : Fin r → Set (Option (Fin k))) (m : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun j => IsSingular k V m j

/-- `T_0 = ∅`, `T_{m+1} = {y_{i-1} : y_i ∈ S_m}`. -/
noncomputable def predSet (V : Fin r → Set (Option (Fin k))) : ℕ → Finset (Fin k)
  | 0 => ∅
  | m + 1 => (singSet V m).image (zpred k)

/-- Two points outside `T_m` on which all variables agree satisfy the same formulae of depth
at most `m`. -/
lemma sat_eq_of_cell (V : Fin r → Set (Option (Fin k))) (m : ℕ) (φ : Formula (Fin r))
    (hφ : φ.depth ≤ m) (u v : Option (Fin k)) (huv : ∀ a, u ∈ V a ↔ v ∈ V a)
    (hu : ∀ i, u = some i → i ∉ predSet V m) (hv : ∀ i, v = some i → i ∉ predSet V m) :
    Sat (Zk k) V φ u ↔ Sat (Zk k) V φ v := by
  induction φ with
  | var a => exact huv a
  | falsum => exact Iff.rfl
  | neg φ ih =>
    simp only [sat_neg]
    rw [ih (by simpa [Formula.depth] using hφ)]
  | conj φ ψ ih1 ih2 =>
    simp only [Formula.depth, max_le_iff] at hφ
    simp only [sat_conj]
    rw [ih1 hφ.1, ih2 hφ.2]
  | disj φ ψ ih1 ih2 =>
    simp only [Formula.depth, max_le_iff] at hφ
    simp only [sat_disj]
    rw [ih1 hφ.1, ih2 hφ.2]
  | imp φ ψ ih1 ih2 =>
    simp only [Formula.depth, max_le_iff] at hφ
    simp only [sat_imp]
    rw [ih1 hφ.1, ih2 hφ.2]
  | box β _ =>
    simp only [Formula.depth] at hφ
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have key : ∀ w : Option (Fin k), (∀ i, w = some i → i ∉ predSet V (m' + 1)) →
        ((∀ x, Zk k w x → Sat (Zk k) V β x) ↔ ∀ x, Sat (Zk k) V β x) := by
      intro w hw
      refine forall_zk_iff _ w fun i hi hwi => hw _ hwi ?_
      simp only [predSet, singSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨i, ⟨β.neg, by simp only [Formula.depth]; omega, fun x => hi x⟩, rfl⟩
    simp only [sat_box]
    rw [key u hu, key v hv]
  | dia β _ =>
    simp only [Formula.depth] at hφ
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have key : ∀ w : Option (Fin k), (∀ i, w = some i → i ∉ predSet V (m' + 1)) →
        ((∃ x, Zk k w x ∧ Sat (Zk k) V β x) ↔ ∃ x, Sat (Zk k) V β x) := by
      intro w hw
      refine exists_zk_iff _ w fun i hi hwi => hw _ hwi ?_
      simp only [predSet, singSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨i, ⟨β, by omega, fun x => hi x⟩, rfl⟩
    simp only [sat_dia]
    rw [key u hu, key v hv]

/-- `|S_m| ≤ |T_m| + 2^r`: an `m`-singular point outside `T_m` is determined by its cell. -/
lemma card_singSet_le (V : Fin r → Set (Option (Fin k))) (m : ℕ) :
    (singSet V m).card ≤ (predSet V m).card + 2 ^ r := by
  have h1 := Finset.card_le_card_sdiff_add_card (s := singSet V m) (t := predSet V m)
  have h2 : (singSet V m \ predSet V m).card ≤ 2 ^ r := by
    classical
    let cell : Fin k → Finset (Fin r) := fun j => Finset.univ.filter fun a => some j ∈ V a
    calc (singSet V m \ predSet V m).card
        ≤ (Finset.univ : Finset (Finset (Fin r))).card := by
          refine Finset.card_le_card_of_injOn cell (fun _ _ => Finset.mem_coe.2
            (Finset.mem_univ _)) ?_
          intro i hi j hj hij
          simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, singSet,
            Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
          obtain ⟨⟨φ, hφ, hφi⟩, hiT⟩ := hi
          have hcell : ∀ a, some i ∈ V a ↔ some j ∈ V a := by
            intro a
            have := congrArg (a ∈ ·) hij
            simpa [cell] using this
          have hsat := sat_eq_of_cell V m φ hφ (some i) (some j) hcell
            (by intro i' h; cases h; exact hiT) (by intro j' h; cases h; exact hj.2)
          have h3 := (hφi (some j)).1 (hsat.1 ((hφi (some i)).2 rfl))
          exact (Option.some_injective _ h3).symm
      _ = 2 ^ r := by simp [Finset.card_univ]
  omega

open Classical in
/-- **Lemma "singular"**: at most `(m+1)·2^r` of the points `y_1, …, y_k` are `m`-singular.
(The hypothesis `2 ≤ k` of the note is not needed.) -/
theorem card_singular_le (_hk : 2 ≤ k) (V : Fin r → Set (Option (Fin k))) (m : ℕ) :
    (Finset.univ.filter fun j : Fin k => IsSingular k V m j).card ≤ (m + 1) * 2 ^ r := by
  have hT : ∀ m, (predSet V m).card ≤ m * 2 ^ r := by
    intro m
    induction m with
    | zero => simp [predSet]
    | succ m ih =>
      have h1 := card_singSet_le V m
      have h2 := Finset.card_image_le (s := singSet V m) (f := zpred k)
      simp only [predSet]
      rw [Nat.succ_mul]
      omega
  have h1 := card_singSet_le V m
  have h2 := hT m
  change (singSet V m).card ≤ _
  rw [Nat.succ_mul]
  omega

/-! ## `Z_k⁺ ≅ P_k` and central points -/

/-- The relabelling `y_{a+1} ↦ u_{a-j+1}` (0-based: `a ↦ (a + k - j) mod k`). -/
def rotEquiv (k : ℕ) (j : Fin k) : Fin k ≃ Fin k where
  toFun a := ⟨(a.val + k - j.val) % k, Nat.mod_lt _ (by have := a.isLt; omega)⟩
  invFun b := ⟨(b.val + j.val) % k, Nat.mod_lt _ (by have := b.isLt; omega)⟩
  left_inv a := by
    have := a.isLt
    have := j.isLt
    apply Fin.ext
    simp only
    rcases mod_two_cases (a.val + k - j.val) k (by omega) with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rw [h1]
    · rcases mod_two_cases (a.val + k - j.val + j.val) k (by omega) with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
        rw [h2] <;> omega
    · rcases mod_two_cases (a.val + k - j.val - k + j.val) k (by omega) with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
        rw [h2] <;> omega
  right_inv b := by
    have := b.isLt
    have := j.isLt
    apply Fin.ext
    simp only
    rcases mod_two_cases (b.val + j.val) k (by omega) with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rw [h1]
    · rcases mod_two_cases (b.val + j.val + k - j.val) k (by omega) with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
        rw [h2] <;> omega
    · rcases mod_two_cases (b.val + j.val - k + k - j.val) k (by omega) with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
        rw [h2] <;> omega

/-- `Z_k` with `y_{j-1} → y_j` added is isomorphic to `P_k`, by `u_i = y_{j+i-1}`. -/
theorem ZkPlus_iso_Pk (_hk : 2 ≤ k) (j : Fin k) :
    ∃ e : Option (Fin k) ≃ Option (Fin k), FrameIso (ZkPlus k j) (Pk k) e := by
  refine ⟨Equiv.optionCongr (rotEquiv k j), ?_⟩
  intro u v
  rcases u with _ | a
  · exact iff_of_true (Or.inl trivial) trivial
  rcases v with _ | b
  · exact iff_of_true (Or.inl trivial) trivial
  have ha := a.isLt
  have hb := b.isLt
  have hj := j.isLt
  show (b.val ≠ (a.val + 1) % k ∨ (some a = some (zpred k j) ∧ some b = some j)) ↔
    (b.val + k - j.val) % k ≠ (a.val + k - j.val) % k + 1
  simp only [Option.some.injEq, Fin.ext_iff, zpred]
  rcases mod_two_cases (a.val + 1) k (by omega) with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rw [h1] <;>
  rcases mod_two_cases (j.val + k - 1) k (by omega) with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;>
  rcases mod_two_cases (b.val + k - j.val) k (by omega) with ⟨_, h3⟩ | ⟨_, h3⟩ <;> rw [h3] <;>
  rcases mod_two_cases (a.val + k - j.val) k (by omega) with ⟨_, h4⟩ | ⟨_, h4⟩ <;> rw [h4] <;>
  omega

/-- `x` is central in `Z_k`. -/
theorem Zk_central : IsCentral (Zk k) none :=
  ⟨trivial, fun u => by cases u <;> exact ⟨trivial, trivial⟩⟩

/-- `x` is central in `P_k`. -/
theorem Pk_central : IsCentral (Pk k) none :=
  ⟨trivial, fun u => by cases u <;> exact ⟨trivial, trivial⟩⟩

end Modal
