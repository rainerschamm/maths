import Maths.Statements.S174

/-!
# S174(c), the necklace number (monograph Theorem 10.30(c))

**Theorem 174(c).** `N_k` is at least the number of binary necklaces of length `k`,
`N_2(k) = (1/k) ∑_{d ∣ k} φ(d) 2^{k/d} ≥ 2^k/k`.

**Formal statement.** The necklaces are the orbits of the subsets `L ⊆ Fin k` under rotation, the
action of the additive group `Fin k` on `Finset (Fin k)` by `r +ᵥ L = L.image (r + ·)`:
`s174N2 k = Nat.card (Quotient (AddAction.orbitRel (Fin k) (Finset (Fin k))))`.
* `s174_burnside`: `k · s174N2 k = ∑_{d ∣ k} φ(d) 2^{k/d}` for `k ≥ 1` (Burnside's lemma,
  `AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup`; a rotation by `r` fixes exactly
  `2^{gcd(r, k)}` subsets, `s174_card_fixed`; the sum over `r` by `Nat.totient_div_of_dvd`).
* `s174_N2_ge`: `2^k ≤ k · s174N2 k`.
* `S174c_necklaces`: for `k ≥ 3` and `0 < p < 1`, `s174N2 k` is at most the number of relabelling
  classes (`s172Cls`) of axiom frames for `p`, and at most `s195cIsoN` of the axiom frames for `p`
  (the frames `Z_k^L`, by Theorem 174(a), (b): `L ↦ [Z_k^L]` is injective on necklaces).

**Proof.** Burnside's lemma from Mathlib; a subset is fixed by the rotation by `r` iff membership
depends only on the residue modulo `g = gcd(r, k)` (one direction as `g ∣ r` and `g ∣ k`, the other
by Bézout, `Nat.exists_mul_emod_eq_gcd`), and those subsets correspond to the subsets of `Fin g`.
The book only states the formula.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Pointwise

variable {k : ℕ} [NeZero k]

/-- The number of binary necklaces of length `k`: rotation orbits of subsets of `Fin k`. -/
noncomputable def s174N2 (k : ℕ) [NeZero k] : ℕ :=
  Nat.card (Quotient (AddAction.orbitRel (Fin k) (Finset (Fin k))))

omit [NeZero k] in
lemma s174_vadd (r : Fin k) (L : Finset (Fin k)) : r +ᵥ L = L.image (· + r) := by
  rw [Finset.vadd_finset_def]
  congr 1
  funext x
  rw [vadd_eq_add, add_comm]

omit [NeZero k] in
/-- The value of `x + r`. -/
lemma s174_val_add (x r : Fin k) : (x + r).val = (x.val + r.val) % k := Fin.val_add x r

/-- Membership depends only on the residue modulo `g`. -/
def s174Res (g : ℕ) (L : Finset (Fin k)) : Prop :=
  ∀ x y : Fin k, x.val % g = y.val % g → (x ∈ L ↔ y ∈ L)

/-- Invariance under `+ r` for all multiples. -/
lemma s174_inv_nsmul {r : Fin k} {L : Finset (Fin k)} (h : ∀ x, x ∈ L ↔ x + r ∈ L) :
    ∀ (n : ℕ) (x : Fin k), x ∈ L ↔ x + n • r ∈ L := by
  intro n
  induction n with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [succ_nsmul, ← add_assoc, ih x, h (x + n • r)]

lemma s174_nsmul_val' (n : ℕ) (r : Fin k) : (n • r).val = n * r.val % k := by
  induction n with
  | zero =>
    simp only [zero_smul, Fin.val_zero, zero_mul, Nat.zero_mod]
  | succ n ih =>
    rw [succ_nsmul, Fin.val_add, ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.succ_mul]

/-- **The fixed subsets**: `r +ᵥ L = L` iff membership depends only on the residue modulo
`gcd(r, k)`. -/
lemma s174_fixed_iff (r : Fin k) (L : Finset (Fin k)) :
    r +ᵥ L = L ↔ s174Res (Nat.gcd r.val k) L := by
  have hk : 0 < k := Nat.pos_of_neZero k
  set g := Nat.gcd r.val k with hg
  have hgk : g ∣ k := Nat.gcd_dvd_right _ _
  have hgr : g ∣ r.val := Nat.gcd_dvd_left _ _
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ hk
  -- `+ r` keeps the residue
  have hres : ∀ x : Fin k, (x + r).val % g = x.val % g := by
    intro x
    obtain ⟨q, hq⟩ := hgr
    rw [s174_val_add, Nat.mod_mod_of_dvd _ hgk, hq, Nat.add_mul_mod_self_left]
  have hinv : r +ᵥ L = L ↔ ∀ x, x ∈ L ↔ x + r ∈ L := by
    rw [s174_vadd]
    constructor
    · intro h x
      constructor
      · intro hx
        rw [← h]; exact mem_image.2 ⟨x, hx, rfl⟩
      · intro hx
        rw [← h] at hx
        obtain ⟨y, hy, hyx⟩ := mem_image.1 hx
        rwa [add_right_cancel hyx] at hy
    · intro h
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
        exact (h x).1 hx
      · rw [card_image_of_injective _ (add_left_injective r)]
  rw [hinv]
  constructor
  · intro h x y hxy
    -- `y = x + n • r` for some `n`
    have key : ∃ n : ℕ, y = x + n • r := by
      by_cases hgk' : g < k
      · obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_gcd (k := k) (n := r.val) hgk'
        set d := (y.val + k - x.val) % k with hd
        have hdg : g ∣ d := by
          rw [hd, Nat.dvd_mod_iff hgk]
          have h0 : y.val + k ≡ y.val + 0 [MOD g] :=
            Nat.ModEq.add_left _ ((Nat.modEq_zero_iff_dvd).2 hgk)
          have h1 : x.val ≡ y.val + k [MOD g] :=
            (show x.val ≡ y.val [MOD g] from hxy).trans (by simpa using h0.symm)
          exact (Nat.modEq_iff_dvd' (by omega)).1 h1
        obtain ⟨q, hq⟩ := hdg
        refine ⟨q * m, Fin.ext ?_⟩
        rw [Fin.val_add, s174_nsmul_val']
        have hdk : d < k := Nat.mod_lt _ hk
        have hmq : q * m * r.val % k = d := by
          have e1 : r.val * m ≡ g [MOD k] := by
            unfold Nat.ModEq; rw [hm, ← hg, Nat.mod_eq_of_lt hgk']
          have e2 := e1.mul_left q
          unfold Nat.ModEq at e2
          rw [show q * m * r.val = q * (r.val * m) by ring, e2, mul_comm, ← hq,
            Nat.mod_eq_of_lt hdk]
        rw [hmq, hd, Nat.add_mod_mod]
        have := x.isLt
        rw [show x.val + (y.val + k - x.val) = y.val + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt y.isLt]
      · -- `g = k`: equal residues mean equal points
        have hgk2 : g = k := le_antisymm (Nat.le_of_dvd hk hgk) (not_lt.1 hgk')
        refine ⟨0, ?_⟩
        rw [zero_smul, add_zero]
        rw [hgk2, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at hxy
        exact (Fin.ext hxy).symm
    obtain ⟨n, rfl⟩ := key
    exact s174_inv_nsmul h n x
  · intro h x
    exact h x (x + r) (hres x).symm

/-- The subsets with membership depending only on the residue modulo `g ∣ k` correspond to the
subsets of `Fin g`. -/
lemma s174_card_res {g : ℕ} (hgk : g ∣ k) (hg0 : 0 < g) [DecidablePred (s174Res (k := k) g)] :
    (univ.filter fun L : Finset (Fin k) => s174Res g L).card = 2 ^ g := by
  classical
  have hk : 0 < k := Nat.pos_of_neZero k
  have hgle : g ≤ k := Nat.le_of_dvd hk hgk
  let Φ : Finset (Fin g) → Finset (Fin k) := fun S =>
    univ.filter fun x => (⟨x.val % g, Nat.mod_lt _ hg0⟩ : Fin g) ∈ S
  have hΦ : Function.Injective Φ := by
    intro S S' h
    ext i
    have := congrArg (fun L => (⟨i.val, by omega⟩ : Fin k) ∈ L) h
    simp only [Φ, mem_filter, mem_univ, true_and, Nat.mod_eq_of_lt i.isLt] at this
    simpa using this
  have himg : univ.filter (fun L : Finset (Fin k) => s174Res g L) = univ.image Φ := by
    ext L
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h
      refine ⟨univ.filter fun i : Fin g => (⟨i.val, by omega⟩ : Fin k) ∈ L, ?_⟩
      ext x
      simp only [Φ, mem_filter, mem_univ, true_and]
      exact h ⟨x.val % g, by have := Nat.mod_lt x.val hg0; omega⟩ x (by simp)
    · rintro ⟨S, rfl⟩ x y hxy
      simp only [Φ, mem_filter, mem_univ, true_and]
      rw [show (⟨x.val % g, Nat.mod_lt _ hg0⟩ : Fin g) = ⟨y.val % g, Nat.mod_lt _ hg0⟩ from
        Fin.ext hxy]
  rw [himg, card_image_of_injective _ hΦ, card_univ, Fintype.card_finset, Fintype.card_fin]

open Classical in
/-- A rotation by `r` fixes exactly `2^{gcd(r, k)}` subsets. -/
lemma s174_card_fixed (r : Fin k) :
    (univ.filter fun L : Finset (Fin k) => r +ᵥ L = L).card = 2 ^ Nat.gcd r.val k := by
  rw [← s174_card_res (Nat.gcd_dvd_right _ _) (Nat.gcd_pos_of_pos_right _
    (Nat.pos_of_neZero k))]
  congr 1
  ext L
  simp only [mem_filter, mem_univ, true_and, s174_fixed_iff]

/-- `∑_{r < k} 2^{gcd(r, k)} = ∑_{d ∣ k} φ(d) 2^{k/d}`. -/
lemma s174_sum_gcd (k : ℕ) (hk : 0 < k) :
    ∑ r ∈ range k, 2 ^ Nat.gcd r k = ∑ d ∈ k.divisors, Nat.totient d * 2 ^ (k / d) := by
  have h1 : ∑ r ∈ range k, 2 ^ Nat.gcd r k =
      ∑ e ∈ k.divisors, ∑ r ∈ (range k).filter (fun r => k.gcd r = e), 2 ^ Nat.gcd r k := by
    rw [Finset.sum_fiberwise_of_maps_to]
    intro r _
    exact Nat.mem_divisors.2 ⟨Nat.gcd_dvd_left _ _, hk.ne'⟩
  rw [h1]
  have h2 : ∀ e ∈ k.divisors, ∑ r ∈ (range k).filter (fun r => k.gcd r = e), 2 ^ Nat.gcd r k =
      Nat.totient (k / e) * 2 ^ e := by
    intro e he
    rw [Nat.totient_div_of_dvd (Nat.dvd_of_mem_divisors he)]
    rw [Finset.sum_congr rfl (g := fun _ => 2 ^ e) (fun r hr => by
      rw [Nat.gcd_comm]; exact congrArg _ (mem_filter.1 hr).2)]
    rw [sum_const, smul_eq_mul]
  rw [Finset.sum_congr rfl h2]
  rw [← Nat.sum_div_divisors k (fun d => Nat.totient d * 2 ^ (k / d))]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Nat.div_div_self (Nat.dvd_of_mem_divisors he) hk.ne']

/-- **The necklace formula** (Burnside): `k · N_2(k) = ∑_{d ∣ k} φ(d) 2^{k/d}`. -/
theorem s174_burnside :
    k * s174N2 k = ∑ d ∈ k.divisors, Nat.totient d * 2 ^ (k / d) := by
  classical
  have hk : 0 < k := Nat.pos_of_neZero k
  have hB := AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup (Fin k)
    (Finset (Fin k))
  rw [Fintype.card_fin] at hB
  unfold s174N2
  rw [Nat.card_eq_fintype_card, mul_comm, ← hB, ← s174_sum_gcd k hk]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← s174_card_fixed r, Fintype.card_subtype]
  rfl

/-- `2^k ≤ k · N_2(k)` (the term `d = 1`). -/
theorem s174_N2_ge : 2 ^ k ≤ k * s174N2 k := by
  rw [s174_burnside]
  have h1 : (1 : ℕ) ∈ k.divisors := Nat.mem_divisors.2 ⟨one_dvd _, NeZero.ne k⟩
  calc 2 ^ k = Nat.totient 1 * 2 ^ (k / 1) := by simp
    _ ≤ _ := Finset.single_le_sum (f := fun d => Nat.totient d * 2 ^ (k / d))
        (fun _ _ => Nat.zero_le _) h1

/-- Orbit-related subsets are rotations. -/
lemma s174_orbit_iff (L L' : Finset (Fin k)) :
    (AddAction.orbitRel (Fin k) (Finset (Fin k))) L L' ↔ ∃ r : Fin k, L = L'.image (· + r) := by
  rw [AddAction.orbitRel_apply, AddAction.mem_orbit_iff]
  simp only [s174_vadd, eq_comm]

/-- **Theorem 174(c), with the necklace number**: for `k ≥ 3` and `0 < p < 1`, the number of
binary necklaces of length `k` is at most the number of relabelling classes of axiom frames for
`p`, and at most the number of isomorphism classes containing an axiom frame for `p`. -/
theorem S174c_necklaces (hk : 3 ≤ k) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    s174N2 k ≤ Nat.card (Quotient (s172Cls fun e : s175L k => s168Axiom p (s198Frame e))) ∧
      s174N2 k ≤ s195cIsoN fun e : s175L k => s168Axiom p (s198Frame e) := by
  classical
  -- rotation-related ↔ isomorphic
  have hiso : ∀ L L' : Finset (Fin k), (AddAction.orbitRel (Fin k) (Finset (Fin k))) L L' ↔
      ∃ f, FrameIso (s198Frame (s174E L')) (s198Frame (s174E L)) f := by
    intro L L'
    rw [s174_orbit_iff, S174b hk]
  -- isomorphic ↔ relabelling
  have hrel : ∀ L L' : Finset (Fin k), (∃ f, FrameIso (s198Frame (s174E L'))
      (s198Frame (s174E L)) f) ↔ ∃ σ, s174E L = s175Relabel σ (s174E L') := by
    intro L L'
    constructor
    · rintro ⟨f, hf⟩
      exact s195c_iso_relabel (fun i => s174_nosink L i) hf
    · rintro ⟨σ, hσ⟩
      exact ⟨_, hσ ▸ s195c_relabel_iso σ (s174E L')⟩
  have hax : ∀ L : Finset (Fin k), s168Axiom p (s198Frame (s174E L)) :=
    fun L => S174a hk L hp0 hp1
  constructor
  · let F : Quotient (AddAction.orbitRel (Fin k) (Finset (Fin k))) →
        Quotient (s172Cls fun e : s175L k => s168Axiom p (s198Frame e)) :=
      Quotient.lift (fun L => Quotient.mk _ ⟨s174E L, hax L⟩) fun a b hab => by
        apply Quotient.sound
        obtain ⟨σ, hσ⟩ := (hrel b a).1 ((hiso b a).1 (Setoid.symm' _ hab))
        exact ⟨σ, hσ.symm⟩
    have hF : Function.Injective F := by
      intro q q'
      induction q using Quotient.ind with | _ a => ?_
      induction q' using Quotient.ind with | _ b => ?_
      intro h
      obtain ⟨σ, hσ⟩ := Quotient.exact h
      exact Quotient.sound (Setoid.symm' _ ((hiso b a).2 ((hrel b a).2 ⟨σ, hσ.symm⟩)))
    exact Nat.card_le_card_of_injective F hF
  · unfold s174N2 s195cIsoN
    let F : Quotient (AddAction.orbitRel (Fin k) (Finset (Fin k))) →
        Quotient (s175IsoSetoid k) :=
      Quotient.lift (fun L => Quotient.mk _ (s174E L)) fun a b hab =>
        Quotient.sound ((hiso b a).1 (Setoid.symm' _ hab))
    have hF : Function.Injective F := by
      intro q q'
      induction q using Quotient.ind with | _ a => ?_
      induction q' using Quotient.ind with | _ b => ?_
      intro h
      exact Quotient.sound (Setoid.symm' _ ((hiso b a).2 (Quotient.exact h)))
    have h1 := Nat.card_le_card_of_injective (β := Set.range F) (fun q => ⟨F q, q, rfl⟩)
      (fun a b h => hF (congrArg Subtype.val h))
    refine h1.trans ?_
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    refine card_le_card fun c hc => ?_
    obtain ⟨q, rfl⟩ := Set.mem_toFinset.1 hc
    induction q using Quotient.ind with
    | _ L => exact mem_image.2 ⟨s174E L, mem_filter.2 ⟨mem_univ _, hax L⟩, rfl⟩

end Modal
