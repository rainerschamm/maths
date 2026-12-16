import Maths.Statements.S167
import Maths.Statements.S012

/-!
# S168 (monograph Theorem 10.3, `thm:Zk`): `Z_k` is an axiom frame

**Statement (book).** For every `k ≥ 1` and every fixed `p ∈ (0,1)`, `Z_k` (all arrows, loops
included, except `y_i → y_{i+1}`, indices mod `k`) is an axiom frame. Every quotient of `Z_k` by
a proper congruence is a complete frame. So the formulae `χ_{Z_k}` are almost surely valid, and
each is independent of all the others together over `ML^r`.

**Formal statements.**
* General tools (used by S169, S170, S176, S202): `s168Axiom p RF` is `s167Axiom` for a frame on
  any finite type (absent, and no image on `Fin k`, `k < |W|`, is absent); `s168Axiom_fin_iff`
  (on `Fin n` it is `s167Axiom`); `s168Axiom.not_absent`; `s168_axiom_of` (S167(d') on any finite
  type: absent and no proper quotient absent ⇒ axiom frame); `s168Axiom.of_iso`;
  `s168_not_absent_of_present`; `s168_complete_present` (a complete finite frame is present, S10
  with `S = ∅`).
* `S168_complete`: for `k ≥ 1` and a congruence `θ` of `Z_k` with fewer blocks than points, the
  quotient is complete (every block sees every block). (The lower bound of two blocks is not
  needed.)
* `S168`: `s168Axiom p (Zk k)` for `k ≥ 1`, `0 < p < 1`.
* `S168_fin`: the same on `Fin (k+1)` (`ZkFin k`, relabelled by `finSuccEquiv`) as `s167Axiom`,
  and `S168_independent`: `χ_{Z_k}` is not derivable from `ML^r` and the characteristic formulae
  of the absent frames not isomorphic to `Z_k` (S12).

**Proof.** Absence is S173 (the book cites S99; S99 in Lean itself goes through S173). The
quotient argument is the book's, slightly shortened: if a block `{y_{j+1}}` is a singleton, then
any `v` in the block of `y_j` must miss `y_{j+1}` (else the congruence condition gives an arrow
from `y_j` into `{y_{j+1}}`), so `v = y_j`; going round the cycle, all blocks are singletons.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Modal.Random Filter Topology

variable {p : ℝ}

/-! ## Axiom frames on any finite type -/

section general

variable {W : Type*} {RF : W → W → Prop}

/-- An axiom frame on any type: absent, and no image on `Fin k` with fewer points is absent. -/
def s168Axiom (p : ℝ) {W : Type*} (RF : W → W → Prop) : Prop :=
  Absent p RF ∧ ∀ (k : ℕ) (G : Fin k → Fin k → Prop), k < Nat.card W → MapsOnto RF G →
    ¬ Absent p G

lemma s168Axiom_fin_iff {n : ℕ} {RF : Fin n → Fin n → Prop} :
    s168Axiom p RF ↔ s167Axiom p RF := by
  unfold s168Axiom s167Axiom
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]

/-- A present frame is not absent. -/
lemma s168_not_absent_of_present {S : Type*} {G : S → S → Prop} (h : Present p G) :
    ¬ Absent p G := fun hA => by
  have := tendsto_nhds_unique h hA
  norm_num at this

/-- An axiom frame has no absent image on any finite type with fewer points. -/
lemma s168Axiom.not_absent (h : s168Axiom p RF) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {β : Type*}
    [Finite β] {G : β → β → Prop} (hcard : Nat.card β < Nat.card W) (hon : MapsOnto RF G) :
    ¬ Absent p G := by
  intro hA
  let e := Finite.equivFin β
  let G' : Fin (Nat.card β) → Fin (Nat.card β) → Prop := fun i j => G (e.symm i) (e.symm j)
  have hiso : FrameIso G G' e := fun u v => by simp [G']
  refine h.2 _ G' hcard (hon.trans (s167_iso_mapsOnto e hiso)) ?_
  exact s097_absent_of_mapsOnto hp0 hp1 (s167_iso_mapsOnto e.symm (s167_iso_symm e hiso)) hA

/-- A complete finite non-empty frame is present (S10 with `S = ∅`). -/
lemma s168_complete_present (hp0 : 0 < p) (hp1 : p < 1) {F : Type*} [Finite F] [Nonempty F]
    {G : F → F → Prop} (h : ∀ a b, G a b) : Present p G := by
  classical
  have := Fintype.ofFinite F
  obtain ⟨c⟩ := ‹Nonempty F›
  exact Modal.S008.S010 (S := ∅) hp0 hp1
    ⟨fun a b _ _ => h a b, fun _ _ => ⟨c, by simp, by simp, by simp⟩⟩

/-- **S167(d') on any finite type**: absent, and no quotient by a proper congruence absent,
gives an axiom frame. -/
theorem s168_axiom_of [Finite W] (hp0 : 0 < p) (hp1 : p < 1) {x : W} (hx : IsCentral RF x)
    (hA : Absent p RF)
    (hq : ∀ s : Setoid W, IsCongruence RF s → 2 ≤ Nat.card (Quotient s) →
      Nat.card (Quotient s) < Nat.card W → ¬ Absent p (quotRel RF s)) :
    s168Axiom p RF := by
  refine ⟨hA, fun k G hk hon hAG => ?_⟩
  obtain ⟨f, hs, hf⟩ := hon
  have hc := hx.image hf hs
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · interval_cases k
    · exact (f x).elim0
    · have hpres := s167_one_present hp0 hp1 (G := G) (by
        rw [Subsingleton.elim (0 : Fin 1) (f x)]; exact hc.1)
      exact s168_not_absent_of_present hpres hAG
  · obtain ⟨e, he⟩ := hf.quotient_iso hs
    have hcard : Nat.card (Quotient (Setoid.ker f)) = k := by
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
    refine hq (Setoid.ker f) hf.ker_congruence (by rw [hcard]; exact hk2)
      (by rw [hcard]; exact hk) ?_
    exact s097_absent_of_mapsOnto hp0.le hp1.le (s167_iso_mapsOnto e he) hAG

/-- Axiom frames are invariant under isomorphism. -/
lemma s168Axiom.of_iso {W' : Type*} {RW' : W' → W' → Prop} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (e : W ≃ W') (he : FrameIso RF RW' e) (h : s168Axiom p RF) : s168Axiom p RW' := by
  refine ⟨s097_absent_of_mapsOnto hp0 hp1 (s167_iso_mapsOnto e.symm (s167_iso_symm e he)) h.1,
    fun k G hk hon => h.2 k G (by rwa [Nat.card_congr e]) ((s167_iso_mapsOnto e he).trans hon)⟩

end general

/-! ## The frames `Z_k` -/

section Zk

variable {k : ℕ}

/-- The successor mod `k`. -/
def s168succ (hk : 0 < k) (i : Fin k) : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩

lemma s168_Zk_some (hk : 0 < k) (i j : Fin k) :
    Zk k (some i) (some j) ↔ j ≠ s168succ hk i := by
  simp only [Zk, s168succ, ne_eq, Fin.ext_iff]

lemma s168_succ_inj (hk : 0 < k) {i j : Fin k} (h : s168succ hk i = s168succ hk j) : i = j := by
  simp only [s168succ, Fin.ext_iff] at h
  ext
  rcases Nat.lt_or_ge (i.val + 1) k with hi | hi <;>
    rcases Nat.lt_or_ge (j.val + 1) k with hj | hj
  · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h; omega
  · rw [Nat.mod_eq_of_lt hi, show j.val + 1 = k by omega, Nat.mod_self] at h; omega
  · rw [Nat.mod_eq_of_lt hj, show i.val + 1 = k by omega, Nat.mod_self] at h; omega
  · omega

/-- If the block of `y_{j+1}` is a singleton, so is the block of `y_j`. -/
lemma s168_step (hk : 0 < k) {s : Setoid (Option (Fin k))} (hc : IsCongruence (Zk k) s)
    {i : Fin k} (h : ∀ v, s v (some (s168succ hk i)) → v = some (s168succ hk i)) :
    ∀ v, s v (some i) → v = some i := by
  intro v hv
  have hnot : ¬ Zk k v (some (s168succ hk i)) := by
    intro hz
    obtain ⟨v', hv', hsv'⟩ := hc v (some i) _ hv hz
    rw [h v' (Setoid.symm hsv')] at hv'
    exact (s168_Zk_some hk i _).1 hv' rfl
  rcases v with _ | j
  · exact absurd trivial hnot
  · rw [s168_Zk_some hk, not_not] at hnot
    rw [s168_succ_inj hk hnot]

/-- In a congruence of `Z_k` whose quotient is not complete, every block is a singleton. -/
lemma s168_discrete (hk : 0 < k) {s : Setoid (Option (Fin k))} (hc : IsCongruence (Zk k) s)
    (hnc : ¬ ∀ a b, quotRel (Zk k) s a b) : ∀ u v, s u v → u = v := by
  push Not at hnc
  obtain ⟨a, b, hab⟩ := hnc
  induction a using Quotient.inductionOn with | h u => ?_
  induction b using Quotient.inductionOn with | h c => ?_
  have hmiss : ∀ c', s c' c → ¬ Zk k u c' := fun c' hc' hz =>
    hab ⟨u, c', rfl, Quotient.sound hc', hz⟩
  rcases u with _ | i
  · exact absurd trivial (hmiss c (Setoid.refl c))
  have hmem : ∀ c', s c' c → c' = some (s168succ hk i) := by
    intro c' hc'
    have := hmiss c' hc'
    rcases c' with _ | j
    · exact absurd trivial this
    · rw [s168_Zk_some hk, not_not] at this; rw [this]
  have hP0 : ∀ v, s v (some (s168succ hk i)) → v = some (s168succ hk i) := by
    intro v hv
    have hcc := hmem c (Setoid.refl c)
    rw [← hcc] at hv
    exact hmem v hv
  -- propagate round the cycle
  have hprop : ∀ t : ℕ, ∀ m : Fin k, (m.val + t) % k = (s168succ hk i).val →
      ∀ v, s v (some m) → v = some m := by
    intro t
    induction t with
    | zero =>
      intro m hm
      rw [Nat.add_zero, Nat.mod_eq_of_lt m.isLt] at hm
      rw [show m = s168succ hk i from Fin.ext hm]
      exact hP0
    | succ t ih =>
      intro m hm
      refine s168_step hk hc (ih _ ?_)
      simp only [s168succ]
      rw [Nat.mod_add_mod, show m.val + 1 + t = m.val + (t + 1) by ring]
      exact hm
  have hall : ∀ m : Fin k, ∀ v, s v (some m) → v = some m := by
    intro m
    refine hprop ((s168succ hk i).val + k - m.val) m ?_
    rw [show m.val + ((s168succ hk i).val + k - m.val) = (s168succ hk i).val + k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (s168succ hk i).isLt]
  intro u v huv
  rcases v with _ | j
  · rcases u with _ | j'
    · rfl
    · exact (Option.some_ne_none _ (hall j' none (Setoid.symm huv)).symm).elim
  · exact hall j u huv

/-- **S168**, quotients: every quotient of `Z_k` by a congruence with fewer blocks than points is
complete. -/
theorem S168_complete (hk : 1 ≤ k) {s : Setoid (Option (Fin k))} (hc : IsCongruence (Zk k) s)
    (hlt : Nat.card (Quotient s) < Nat.card (Option (Fin k))) :
    ∀ a b, quotRel (Zk k) s a b := by
  by_contra hnc
  have hd := s168_discrete hk hc hnc
  have hinj : Function.Injective (Quotient.mk s) := fun u v h => hd u v (Quotient.exact h)
  exact absurd (Nat.card_le_card_of_injective _ hinj) (not_le.2 hlt)

lemma s168_Zk_central (k : ℕ) : IsCentral (Zk k) none :=
  ⟨trivial, fun u => by cases u <;> exact ⟨trivial, trivial⟩⟩

/-- **S168 = Theorem 10.3**: `Z_k` is an axiom frame, for every `k ≥ 1` and `0 < p < 1`. -/
theorem S168 (hp0 : 0 < p) (hp1 : p < 1) (hk : 1 ≤ k) : s168Axiom p (Zk k) := by
  refine s168_axiom_of hp0 hp1 (s168_Zk_central k) (S173 hp0 hp1 hk) fun s hc _ hlt => ?_
  have : Nonempty (Quotient s) := ⟨Quotient.mk s none⟩
  exact s168_not_absent_of_present (s168_complete_present hp0 hp1 (S168_complete hk hc hlt))

/-- `Z_k` on `Fin (k+1)` (`0` is the central point). -/
def ZkFin (k : ℕ) : Fin (k + 1) → Fin (k + 1) → Prop :=
  fun i j => Zk k (finSuccEquiv k i) (finSuccEquiv k j)

lemma ZkFin_central (k : ℕ) : IsCentral (ZkFin k) 0 := by
  refine ⟨by simp [ZkFin, Zk], fun u => ?_⟩
  simp only [ZkFin, finSuccEquiv_zero]
  exact (s168_Zk_central k).2 _

/-- **S168** on `Fin (k+1)`, as `s167Axiom`. -/
theorem S168_fin (hp0 : 0 < p) (hp1 : p < 1) (hk : 1 ≤ k) : s167Axiom p (ZkFin k) := by
  rw [← s168Axiom_fin_iff]
  refine (S168 hp0 hp1 hk).of_iso hp0.le hp1.le (finSuccEquiv k).symm fun u v => ?_
  simp [ZkFin]

/-- **S168**, the independence (with S12): `χ_{Z_k}` does not follow from `ML^r` and the
characteristic formulae of the absent frames not isomorphic to `Z_k`. -/
theorem S168_independent (hp0 : 0 < p) (hp1 : p < 1) (hk : 1 ≤ k) :
    ¬ Derives (s012Others p (ZkFin k)) (chiNat (ZkFin k)) :=
  S012_axiom (ZkFin_central k) (S168_fin hp0 hp1 hk)

end Zk

end Modal
