import Maths.Random.S104Defs

/-!
# S104, part 2: the exclusion conditions, the good event and the engine data

Notation of `S104Defs.lean`. The good event of the count is `s104Good`: `G_ω` and the four
exclusion conditions `s104N1`–`s104N4` (with parameters `m₀`, `j₀`; `N1` uses `K = 4`).
`s104Data` is the data of the second-moment engine (`S062Data`, outside requirements
`(S,out), (C,out), (C,in), (P,out), (P,in), (D,out), (D,in), (E,out)`), and `s104_val` the
properties `S143Val` with multiplicity `C(b,m) C(r,d)`.

Consequences of the exclusions for two good configurations with the same seed (`s104_same_*`):
* `C' = C` and `B' = B` (determination);
* `P' = P` and `D' = D` give `ω' = ω`;
* `P' = P` gives `R' = R`, and then `1 ≤ |D \ D'| ≤ m₀` is impossible (`N3`);
* `1 ≤ |P \ P'| ≤ m₀` is impossible (`N2`);
* `|P \ P'| > m₀` and `|R ∩ R'| ≥ j₀` is impossible (`N4`).
And two good configurations with `k - 4 ≤ |S ∩ S'| < k` do not exist (`N1`).
-/

namespace Modal.S104

open Finset Modal Modal.Random Modal.S045 Modal.GenSM

variable {n : ℕ} {p : ℝ}

/-- `N1`: no `|S|`-set `S'` with `|S| - K ≤ |S ∩ S'| < |S|` is independent. -/
def s104N1 (K : ℕ) (S : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ S' ∈ powersetCard S.card (univ : Finset (Fin n)), S.card - K ≤ (S ∩ S').card →
    (S ∩ S').card < S.card → ¬ Ind S' x

/-- `N2`: every `P' ⊆ B`, `|P'| = |P|`, `1 ≤ |P \ P'| ≤ m₀`, misses an outside point. -/
def s104N2 (m₀ : ℕ) (ω : Fin 7 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ P' ∈ powersetCard (ω 2).card (ω 2 ∪ ω 3), 1 ≤ (ω 2 \ P').card → (ω 2 \ P').card ≤ m₀ →
    ∃ v ∉ s062U ω, ∀ w ∈ P', x (v, w) = false

/-- `N3`: every `D' ⊆ R`, `|D'| = |D|`, `1 ≤ |D \ D'| ≤ m₀`, misses an outside point. -/
def s104N3 (m₀ : ℕ) (ω : Fin 7 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ D' ∈ powersetCard (ω 4).card (ω 4 ∪ ω 5), 1 ≤ (ω 4 \ D').card → (ω 4 \ D').card ≤ m₀ →
    ∃ v ∉ s062U ω, ∀ w ∈ D', x (v, w) = false

/-- `N4`: for every `P' ⊆ B`, `|P'| = |P|`, `|P \ P'| > m₀`, and every `j₀`-set `J ⊆ R`, an
outside point misses `P'` or an arrow goes from `P'` into `J`. -/
def s104N4 (m₀ j₀ : ℕ) (ω : Fin 7 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ P' ∈ powersetCard (ω 2).card (ω 2 ∪ ω 3), m₀ < (ω 2 \ P').card →
    ∀ J ∈ powersetCard j₀ (ω 4 ∪ ω 5),
      (∃ v ∉ s062U ω, ∀ w ∈ P', x (v, w) = false) ∨ ∃ w ∈ P', ∃ u ∈ J, x (w, u) = true

/-- **The good event of the count.** -/
def s104Good (m₀ j₀ : ℕ) (ω : Fin 7 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  s104G ω x ∧ s104N1 4 (ω 0) x ∧ s104N2 m₀ ω x ∧ s104N3 m₀ ω x ∧ s104N4 m₀ j₀ ω x

/-- The outside requirements. -/
def s104rq : Fin 8 → Fin 7 × Bool :=
  ![(0, true), (1, true), (1, false), (2, true), (2, false), (4, true), (4, false), (6, true)]

/-- **The data of the engine.** -/
def s104Data (n k c m b d r e m₀ j₀ : ℕ) : S062Data n 7 8 where
  s := s104sz k c m b d r e
  a0 := 0
  rq := s104rq
  A := s104A
  Good := s104Good m₀ j₀

lemma s104_rq_inj : Function.Injective s104rq := by decide

lemma s104_req_X (ω : Fin 7 → Finset (Fin n)) (r : Fin 8) :
    (s104req ω r).X = ω (s104rq r).1 ∧ (s104req ω r).out = (s104rq r).2 := by
  fin_cases r <;> simp [s104req, s104rq]

lemma s104_req_O_sub (ω : Fin 7 → Finset (Fin n)) (r : Fin 8) : (s104req ω r).O ⊆ s062U ω := by
  have h := s062_sub_U ω
  fin_cases r <;> simp [s104req, h]

/-- At an outside point the specification's requirements are the engine's. -/
lemma s104_good_E {ω : Fin 7 → Finset (Fin n)} {x : Fin n × Fin n → Bool} (h : s104G ω x)
    {v : Fin n} (hv : v ∉ s062U ω) : s062E s104rq ω v x := by
  intro r
  obtain ⟨i, hi, hx⟩ := s104_req h r v (fun h' => hv (s104_req_O_sub ω r h'))
  refine ⟨i, ?_, hx⟩
  obtain ⟨e1, e2⟩ := s104_req_X ω r
  simpa [s062H, Req.H, e1, e2] using hi

/-- **The properties of the engine** with multiplicity `C(b,m) C(r,d)`. -/
theorem s104_val {k c m b d r e m₀ j₀ : ℕ} (hmb : m ≤ b) (hdr : d ≤ r) :
    S143Val (s104Data n k c m b d r e m₀ j₀) (b.choose m * r.choose d) where
  rq_inj := s104_rq_inj
  A_sub ω _ := (s104_valid ω).neg_sub
  ind_sub ω _ := fun i hi => by
    obtain ⟨u, v⟩ := i
    simp only [mem_product] at hi
    exact s104_mem_A.2 (Or.inl hi)
  good_A ω _ x h i hi := by obtain ⟨u, v⟩ := i; exact s104_neg h.1 hi
  good_E ω _ x h v hv := s104_good_E h.1 hv
  mult S x T hT := s104_mult hmb hdr S x T (fun ω hω => (hT ω hω).1)
    (fun ω hω => ⟨(hT ω hω).2.1, (hT ω hω).2.2.1⟩)
  close ω hω u hu w hw := by
    have hwu : (w, u) ∉ s104A ω := by
      intro h
      rcases s104_mem_A.1 h with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact hu h
      · exact s104_dj hω (show (0 : Fin 7) ≠ 1 by decide) hw h
      · exact s104_dj hω (show (0 : Fin 7) ≠ 1 by decide) hw h
      · exact s104_dj hω (show (0 : Fin 7) ≠ 2 by decide) hw h
      · exact s104_dj hω (show (0 : Fin 7) ≠ 4 by decide) hw h
    refine ⟨fun huU => ⟨fun h => ?_, hwu⟩, Or.inr hwu⟩
    rcases s104_mem_A.1 h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
      exact huU (s062_sub_U ω _ h)

/-! ## What the exclusions exclude -/

section same

variable {k c m b d r e m₀ j₀ : ℕ} {ω ω' : Fin 7 → Finset (Fin n)} {x : Fin n × Fin n → Bool}

/-- **Two good configurations whose seeds meet in `k - 4 ≤ i < k` points do not exist.** -/
theorem s104_N1_pair (hω : ω ∈ s062Cfg n (s104sz k c m b d r e))
    (hω' : ω' ∈ s062Cfg n (s104sz k c m b d r e)) (h1 : k - 4 ≤ (ω 0 ∩ ω' 0).card)
    (h2 : (ω 0 ∩ ω' 0).card < k) (g : s104Good m₀ j₀ ω x) (g' : s104Good m₀ j₀ ω' x) :
    False := by
  have hk0 : (ω 0).card = k := (s062_mem_cfg.1 hω).1 0
  have hk0' : (ω' 0).card = k := (s062_mem_cfg.1 hω').1 0
  refine g.2.1 (ω' 0) (mem_powersetCard.2 ⟨subset_univ _, by rw [hk0, hk0']⟩)
    (by rw [hk0]; exact h1) (by rw [hk0]; exact h2) ?_
  intro i hi
  obtain ⟨u, v⟩ := i
  simp only [mem_product] at hi
  exact (s104_facts g'.1).SS u hi.1 v hi.2

/-- Same seed: `C' = C` and `B' = B`. -/
lemma s104_same_CB (hω : ω ∈ s062Cfg n (s104sz k c m b d r e))
    (hω' : ω' ∈ s062Cfg n (s104sz k c m b d r e)) (g : s104G ω x) (g' : s104G ω' x)
    (h0 : ω 0 = ω' 0) : ω 1 = ω' 1 ∧ ω 2 ∪ ω 3 = ω' 2 ∪ ω' 3 := by
  obtain ⟨c1, b1, -⟩ := s104_determined hω g
  obtain ⟨c1', b1', -⟩ := s104_determined hω' g'
  have e1 : ω 1 = ω' 1 := by rw [c1, c1', h0]
  exact ⟨e1, by rw [b1, b1', h0, e1]⟩

/-- Same seed and `P' = P`: `R' = R`. -/
lemma s104_same_R (hω : ω ∈ s062Cfg n (s104sz k c m b d r e))
    (hω' : ω' ∈ s062Cfg n (s104sz k c m b d r e)) (g : s104G ω x) (g' : s104G ω' x)
    (h0 : ω 0 = ω' 0) (h2 : ω 2 = ω' 2) : ω 4 ∪ ω 5 = ω' 4 ∪ ω' 5 := by
  obtain ⟨c1, -, r1, -⟩ := s104_determined hω g
  obtain ⟨c1', -, r1', -⟩ := s104_determined hω' g'
  have e1 : ω 1 = ω' 1 := by rw [c1, c1', h0]
  rw [r1, r1', h0, e1, h2]

/-- `N2` excludes near choices `P'`. -/
theorem s104_N2_pair (hω : ω ∈ s062Cfg n (s104sz k c m b d r e))
    (hω' : ω' ∈ s062Cfg n (s104sz k c m b d r e)) (g : s104Good m₀ j₀ ω x)
    (g' : s104Good m₀ j₀ ω' x) (h0 : ω 0 = ω' 0) (h1 : 1 ≤ (ω 2 \ ω' 2).card)
    (h2 : (ω 2 \ ω' 2).card ≤ m₀) : False := by
  obtain ⟨eC, eB⟩ := s104_same_CB hω hω' g.1 g'.1 h0
  have hP' : ω' 2 ∈ powersetCard (ω 2).card (ω 2 ∪ ω 3) := by
    rw [mem_powersetCard, eB, (s062_mem_cfg.1 hω).1 2, (s062_mem_cfg.1 hω').1 2]
    exact ⟨subset_union_left, rfl⟩
  obtain ⟨v, hv, hno⟩ := g.2.2.1 (ω' 2) hP' h1 h2
  have hvC : v ∉ ω' 1 := fun h => hv (s062_sub_U ω 1 (eC ▸ h))
  obtain ⟨w, hw, hx⟩ := (s104_facts g'.1).g4 v hvC
  rw [hno w hw] at hx; exact Bool.noConfusion hx

/-- `N3` excludes near choices `D'` with `P' = P`. -/
theorem s104_N3_pair (hω : ω ∈ s062Cfg n (s104sz k c m b d r e))
    (hω' : ω' ∈ s062Cfg n (s104sz k c m b d r e)) (g : s104Good m₀ j₀ ω x)
    (g' : s104Good m₀ j₀ ω' x) (h0 : ω 0 = ω' 0) (h2 : ω 2 = ω' 2)
    (h1 : 1 ≤ (ω 4 \ ω' 4).card) (h3 : (ω 4 \ ω' 4).card ≤ m₀) : False := by
  have eR := s104_same_R hω hω' g.1 g'.1 h0 h2
  have hD' : ω' 4 ∈ powersetCard (ω 4).card (ω 4 ∪ ω 5) := by
    rw [mem_powersetCard, eR, (s062_mem_cfg.1 hω).1 4, (s062_mem_cfg.1 hω').1 4]
    exact ⟨subset_union_left, rfl⟩
  obtain ⟨v, hv, hno⟩ := g.2.2.2.1 (ω' 4) hD' h1 h3
  have hvP : v ∉ ω' 2 := fun h => hv (s062_sub_U ω 2 (h2 ▸ h))
  obtain ⟨w, hw, hx⟩ := (s104_facts g'.1).g6 v hvP
  rw [hno w hw] at hx; exact Bool.noConfusion hx

/-- `N4` excludes far choices `P'` whose `R'` meets `R` in at least `j₀` points. -/
theorem s104_N4_pair (hω : ω ∈ s062Cfg n (s104sz k c m b d r e))
    (hω' : ω' ∈ s062Cfg n (s104sz k c m b d r e)) (g : s104Good m₀ j₀ ω x)
    (g' : s104Good m₀ j₀ ω' x) (h0 : ω 0 = ω' 0) (h1 : m₀ < (ω 2 \ ω' 2).card)
    (hj : j₀ ≤ ((ω 4 ∪ ω 5) ∩ (ω' 4 ∪ ω' 5)).card) : False := by
  obtain ⟨eC, eB⟩ := s104_same_CB hω hω' g.1 g'.1 h0
  have hP' : ω' 2 ∈ powersetCard (ω 2).card (ω 2 ∪ ω 3) := by
    rw [mem_powersetCard, eB, (s062_mem_cfg.1 hω).1 2, (s062_mem_cfg.1 hω').1 2]
    exact ⟨subset_union_left, rfl⟩
  obtain ⟨J, hJ, hJc⟩ := exists_subset_card_eq hj
  have hJm : J ∈ powersetCard j₀ (ω 4 ∪ ω 5) :=
    mem_powersetCard.2 ⟨hJ.trans inter_subset_left, hJc⟩
  rcases g.2.2.2.2 (ω' 2) hP' h1 J hJm with ⟨v, hv, hno⟩ | ⟨w, hw, u, hu, hx⟩
  · have hvC : v ∉ ω' 1 := fun h => hv (s062_sub_U ω 1 (eC ▸ h))
    obtain ⟨w, hw, hx⟩ := (s104_facts g'.1).g4 v hvC
    rw [hno w hw] at hx; exact Bool.noConfusion hx
  · have huR : u ∈ ω' 4 ∨ u ∈ ω' 5 := by
      have := mem_union.1 (inter_subset_right (hJ hu)); exact this
    rw [(s104_facts g'.1).PR w hw u huR] at hx; exact Bool.noConfusion hx

/-- Same seed, `P' = P`, `D' = D`: `ω' = ω`. -/
theorem s104_same_eq (hω : ω ∈ s062Cfg n (s104sz k c m b d r e))
    (hω' : ω' ∈ s062Cfg n (s104sz k c m b d r e)) (g : s104G ω x) (g' : s104G ω' x)
    (h0 : ω 0 = ω' 0) (h2 : ω 2 = ω' 2) (h4 : ω 4 = ω' 4) : ω = ω' :=
  s104_unique hω hω' g g' h0 h2 h4

end same

end Modal.S104
