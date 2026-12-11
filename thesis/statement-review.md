# Review of all 238 statements: fit, role and use (11 December 2026)

*Five AI reviewers, one per group of index sections, each reading every statement file in its scope against a generated usage map (citations in proofs, classifier roots, docs, notes, Java). Not a re-refereeing of proofs. Not reviewed by a person. Sections A to E below are the reviewers' reports, unedited.*

*Status (11 December 2026): the issues below were fixed in three batches, HISTORY steps 199 (substantive), 200 (forward pointers and stale counts) and 201 (names, labels, index). The reports are kept as written, so their counts are those of the time (for example 3,414 open seven-point classes, now 3,412).*

## Summary

- **No statement is without a role, there are no duplicates, and no range of p contradicts its file.** Every statement is a foundation, a classifier rule, a step of a named later proof, an end result of a named thread, or a historical step superseded by a named later statement.
- **Usage map:** 98 statements justify classifier rules, 203 are cited in another statement's proof (regex, an over-approximation; the reviewers corrected it: 5, 7 (BESPOKE), 44 (SEED), 45 (MOMENT), 53 (with 52), 125 (behind `chainSeed15831`) are roots; 23 is a step of 22/25; 4 is not used by 14, 20, 177, 235).
- **Superseded but kept (historical steps a final document cites in passing):** 6 (by 3), 8 (by 10), 13, 14 (by 17), 32 (by 55/39), 36, 41 (by 85), 37 (by 84), 45 (by 52), 58, 61 (by 85), 60 (by 84), 64, 73 (r = 0 cases of 83), 107 (by 139), 115, 117 (by 118, 191), 140 (by 142), 105 (by 184–186 at six points), 160 (by 161), 174/175 → 181 → 189 → 193 → 194 → 195 (by 199), 221 (by 236, and 237 for every p), 222 (by 223/224), 215 (for the refutation of Conjecture 4.5, by 217 and 237; still the only proof for τ*).
- **Current best result per main thread:** Conjecture 4.8: 171 (with 168, 173, 85(a)). Conjecture 4.5: 237 for every p (216 first, 217 the elementary witness, 225 the logic L at depth 3). Finite frame property: framed by 203 and 218, open; at depth 3 with one variable decided type by type, all types without g1 classified (238). Counting axiom frames: 196 (upper), 199 with 201 (lower), 200 (not simple), 182 with 188 (embedding). No limiting probability: 74, 94 with 161 (exact 0.0860), 213/214 at depth 3. The classification: 3 to 6 points complete, seven points closed but not complete.

## The issues, by kind

**Substantive (change a count or a claim):**
1. Theorem 178 proves two seven-point classes present (33817100283, 38621150199), but it is not a classifier rule, and both are listed OPEN in seven-point-unsettled.txt, so "3,414 open" counts them. Theorem 179's class is settled by Theorem 186, which 179 does not say.
2. Proposition 205's remark "(a) does not give a zero-one law at depth 2" contradicts README, logic.md and Theorem 213, which derive that law from 205(a); the derivation holds, so the remark is stale.
3. thesis/dependencies.md overstates fragility: ROOTS attach Corollary 82 to twelve rules that run on the whole frame; the "only rule" counts ignore the later general rules (105, 103 (`sourceAdded`), `mutualPairMissed`, `mutualPairPendantMissed`, `seedClassMissed` are fully covered at six points by 184–187/191; 131, 132, 133, 143, 149 partly).
4. The bounded-image property is still called open in Corollary 97 and Theorem 171 (answered negatively by 216); 203's remark on (e) and 225's remark "Every p" do not mention 237; Proposition 98(d) has a hypothesis that 216/237 make false.
5. The finite frames of ML^r ("must have a central point") still uncorrected in Theorem 171's remark and note/ml-as-not-finitely-axiomatisable.tex line 52 (argument unaffected).

**Stale "open"/"next" remarks answered later (add a forward pointer):** 6, 12, 16 (Conjecture 4.8 now 171), 90, 92, 93 (self-contradiction "five"/"ten"), 94, 108 (7728631 settled by 110), 148, 165, 166, 187, 206, 207, 208, 209, 215, 228, 229, 232, 234, 235 (and index row 235: "frames still missing"); 172, 181, 189 point to 194 instead of 199; 196's and 197's remarks quote 195's bounds; Start here lists 181, not 199; logic.md §5 two sentences, §6 q.6, §7 q.9 and "What would finish depth 3".

**Stale counts:** 088 (604 → at least 771) and six-point-frames.md:45 (510 → 678); 184 (4,923 open → 3,414); 224, 226, 227, 234 tables "now read"; depth-three-types.md line 9 "current state"; note/characteristic-formulae-at-depth-three.tex "5,825"; 026 running count; 020 (361 vs README 370).

**Names, code, labels:** CentralFrames.java comments (Theorem 42 "or D" → 44; Corollary 94 upper limit now exactly 0.0860); code names that no longer exist in 133, 139, 140, 144; F_2 vs K_2 for the two-point kernel frame; number 101 carries a Lemma and a Theorem; index AI-check column (53, 56, 73 record two checks, 196 per README two); range-of-p labels for 152, 156, 164; "smallest open type" t0 (222) vs τ_1 (227); 073 and five-point-frames.md call 71→73 "the largest claim" (now 171, 216/217); 105 "generalises 104" (its definition excludes 16119775); 086, 057, 061 minor.

**Placement for the overview (not errors):** 202 belongs with counting; 100/101 are JOIN rules filed under patterns; 173 is an absence result filed under the logic; 217 and 237 carry the Conjecture 4.5 thread but are filed under depth-3 types and the logic.

---

# Section A: three-point and four-point frames (statements 1 to 49)

Scope as in thesis/statements/README.md: "Three-point frames" = 1–8, "Four-point frames" = 9–49. All 49 files were read in full (statement, opening line, proof outline, remarks, check notes). Citing statements were spot-checked with grep. No repository file was edited.

**Note on usage.json** (affects the caller's other sections too):
- Rules missing from "roots": 5 and 7 → BESPOKE (`status(e, bespoke)`); 44 → SEED (`seed()` returns 3/4 through `forest`, and the SEED comment names 39, 41, 42, 44); 45 → MOMENT (`secondMoment`, "frame 215 … Theorems 45 and 52").
- Regex false positives: Corollary 4 has usedin [14, 20, 177, 235], but no statement links to it (the hits are probably "Proposition 4.4" / "Conjecture 4.x").
- Regex misses: Theorem 23 shows usedin [], but Proposition 22 cites it ("Type 3 is Theorem 23"), so it is a genuine step of 22 → 25.

## Per statement

| No. | Kind, name | Role | Used by (genuine) | Flags |
|---|---|---|---|---|
| 1 | Thm, no kernels, E = O(1/√log n) | foundation | 3; 23 (inner kernel sum); 199/201 (near-kernels); Z_k chain (171, 173 via 3); logic/type statements 205–235 (random frames have no kernel). README "Already known" row (Le Bars) | none |
| 2 | Lemma, Poisson sum | foundation (technique) | 1, 6, 7, 23, 24, 27; template for the later "at most two k near the window" arguments (208 ff.) | none |
| 3 | Thm, a frame with a kernel is absent | foundation + classifier rule KERNEL (and, through images, TRANSFER) | 4, 9, 12, 15/16 (K_2 images), 97–99, 102, 168–173, 203–206, 216, 225, 229–235 | Remark: "χ_{K3}, χ_{K4} and χ_{K6} …" is fine. Notation: this file calls the two-point frame F_2; 15, 16 and later files call it K_2 (Goranko's name), see Issues |
| 4 | Cor, kernel frames give ML^as \ ML^r | side result (the logic reading of 3; general form in every absence theorem and in Prop. 95/203) | none found among statements; three-point-frames.md | usedin in usage.json is spurious |
| 5 | Thm, K5 absent, O(L³/n) | classifier rule BESPOKE (patterns 1/8). In substance also a special case of 17 (Cor. 20 says so) and of 25 case 1 / Prop. 22 type 1 | 22 (type 1 is its sum), 12, 13 (method), 177, 206 | none (the open question "follows from K3, K4?" is answered inside, by Thm 11) |
| 6 | Thm, K6 absent, O(1/log n) | superseded for absence by 3 (K6 has a kernel; its own check note says so). Kept for the rate and as the origin of Lemma 2 | no statement depends on it | The remark is still conditional: "If χ_{F_2} is almost surely valid, then: …". It is valid (Theorems 1, 3). See Issues |
| 7 | Thm, K9 absent, O(1/log n) | classifier rule BESPOKE (pattern 9); foundation for the type-2 pair count | 22 (type 2), 27 (Fact 2 extended), 75, 76, 99, 168, 171/173 (Z_2 = K9), 177 | none |
| 8 | Thm, patterns 5, 10, 11, 13, 15 present | special case of Lemma 10 (Lemma 10: "reproduces exactly the five present 3-point frames") | none genuine (10 and 17 cite it as the model) | The remark "By Lemma 3.26, a frame of diameter 2 (which almost every finite frame is) fails …" uses the thesis hypothesis that Cor. 4, Thm 11 and logic.md §0 correct to 2-step completeness. See Issues |
| 9 | Lemma, transfer down | foundation + classifier rule TRANSFER (`hasAbsentImage`) | 12, 99, 102, 166, 177, 202, 208, 210, 222, 224; Java | none |
| 10 | Lemma, anchor construction | foundation + classifier rule ANCHOR | 16(1), 58, 100, 167–169, 174–176, 205, 206, 219; generalises 8 | none |
| 11 | Thm, χ_F not implied by non-images (Goranko Prop. 4.4) | foundation (logic) | 5, 7, 12, 16 | Cites "README, section 5"; that section exists and fits |
| 12 | Cor, minimal absent = independent axioms | foundation (axiom programme) | 13, 20, 26, 28, 97, 106, 144, 145, 151, 167–170, 172, 174, 175; axioms.md, classification.md | (a) "This also answers the question left open in Theorem 5 and Theorem 7": 5 and 7 now answer it themselves through Thm 11. (b) The heading "What is still unproved" leads into a paragraph that only lists what the result rests on. (c) The table stops at 5 points plus C_p; it has no row for 31,403 at six points and does not mention Thm 168 (an axiom at every size). Counts 2/22/408 agree with classification.md and axioms.md |
| 13 | Thm, frame 20 absent | superseded: special case of 17 (Cor. 20; README says so) | none (cited in 12's table and in 16(2) as χ_20) | none; its earlier wrong consequence was corrected in place |
| 14 | Thm, cycle frames / loopless oriented graphs absent | superseded for absence by 17 (says so itself); kept for the first-moment bound and as the base of 16 | 16; mentioned in 85, 97, 98, 168, 174 | none |
| 15 | Thm, images of C_m | step for 16 | 16 (97 by way of 16) | Uses K_2 for F_2 |
| 16 | Cor, odd prime cycles: infinitely many independent axioms | end result (axiom thread: unbounded minimal absent frames; the correct form of Goranko's Prop. 4.7) | 97; README §3 and §5; mentioned in 168, 174 | (a) Remark: "It supports Conjecture 4.8 … it does not prove the conjecture". Conjecture 4.8 is now proved by Thm 171 (via Z_k), and the file does not say so. (b) Remark: "A second proved axiom from four points. … next to frame 20". All 22 four-point axioms are now proved (Cor. 20, 26, 28). See Issues |
| 17 | Thm, sparse-frame theorem | classifier rule SPARSE (subset form in Thm 50) + foundation | 50, 99, 169, 170, 177, 202; generalises 5, 13, 14 | none. "Frames 93 and 107 (slow decay with a tiny cluster)" could add "absent by Thm 25", but this is not wrong |
| 18 | Lemma, a cluster of a point without a host is not small | foundation | 17, 27, 50, 69, 177; Z_k (171/173 rely on E_A being frame-independent) | none |
| 19 | Lemma, not all clusters large | step for 17 (and 50) | 17, 50 | none |
| 20 | Cor, eighteen independent axioms from four points | end result (four-point axioms) | none; four-point-frames.md | Its table counts 361 five-point frames "sparse and not already absent by kernel/transfer". README §3 says 370 for SPARSE at five points (that figure includes Thm 50). Both are right but read differently; see Issues (minor) |
| 21 | Lemma, merging clusters | step for 25 | 25 (mentioned in 185) | none |
| 22 | Prop, three kinds of pairs of sets | step for 25 | 25, 69 | none |
| 23 | Thm, nested kernels | step (type 3 of 22, hence 25 case 3 = frame 107) | 22 → 25 | usedin [] in usage.json is a miss |
| 24 | Lemma, inner sum bound | step for 23 | 23 | none |
| 25 | Thm, merged hosts | classifier rule MERGED | 170, 177; 26 | none |
| 26 | Cor, frames 93, 107 minimal absent | end result (four-point axioms) | none | "four points now give 20 independent axioms" is a running count, superseded two statements later by 28's 22. Harmless in sequence, but it reads stale on its own |
| 27 | Thm, critical cycles | classifier rule CYCLE | 99, 168, 170, 171/173 (Z_k, k ≥ 3), 177, 202; 28 | none |
| 28 | Cor, frames 311, 371 absent and minimal | end result (four-point axioms: 22) | none | none |
| 29 | Lemma, a 215-partition is determined by one independent set | step for 30, 45 | 30, 45, 51, 143 | none |
| 30 | Prop, E[Y_n] for frame 215 | step (first-moment formula); its heuristic is made rigorous by 46 and 52(b) | 46, 52; mentioned in 45, 51 | none |
| 31 | Lemma, 221-partitions | step for 32, 34 | 32, 34, 55, 101 | none |
| 32 | Thm, frame 221 present for p < 1−1/e | superseded: range extended by 55 (p < 0.9313); frame 221 is also the case a=1 of 39 (the classifier settles it by SEED) | 101 and 164 still use its constants θ₁, θ₂ | Header note points to 55, good. four-point-frames.md's comparison table still lists only "Theorem 32 (p<1−1/e)" in its proof row (line ~188); line 141 does mention 55 |
| 33 | Lemma, independent sets of suitable size exist (2nd moment) | foundation | 32, 39, 42, 47, 101; template for many later second moments (mentioned 34–57) | The check note records the most general form, which covers the later uses. Fine |
| 34 | Lemma, a given set gives a 221-partition | step for 32; generalised by Lemma 40 | 32, 101, 164 (they rerun its five steps) | none |
| 35 | Lemma, 319-partitions | step for 36 | 36 | none |
| 36 | Thm, frame 319 present | special case of 41 and of 85 (85 says so); its proof is the template for 41, 58, 61 | 41, 58, 61, 82, 85 | none |
| 37 | Lemma, covering a small set by j chosen points | step for 36; generalised by Lemma 84 | 36, 41, 58, 60; 84 | none |
| 38 | Lemma, partitions = set equations Z(P_t) = ∪_{N_t} P_c | foundation (the most cited statement in scope, about 60 statements) | 39, 41, 42, 52, 57–61, 64, … 192 | none |
| 39 | Thm, in-seeds | classifier rule SEED; extended by 57 (range of A5) | 57; contains 221 | Range in the index matches the file |
| 40 | Lemma, in-seed construction | step for 39 (and 57) | 39, 57, 43 (by analogy) | none |
| 41 | Thm, an out-seed | classifier rule SEED; special case of 85(a) | 58, 85 | none |
| 42 | Thm, forests | classifier rule SEED | 44 | Java: the Javadoc of `CentralFrames.seed` says "Theorem 42 or D". See Issues |
| 43 | Lemma, forest construction | step for 42 (and 44) | 42, 44 | none |
| 44 | Thm, one link of precise size | classifier rule SEED (via `forest`; missing from usage.json roots) | 59 (the loopless root case, frame 30653), 177 | Java calls it "Theorem D" (old name) |
| 45 | Thm, frame 215 present (p=1/2) | classifier rule MOMENT (with 52; missing from usage.json roots); generalised by 52 (type E, every p) | 52, 62, 77, 82, 100, 101, 103, 143, 184 | Range "p = 1/2 (all p < 0.7485 by Thm 52)" matches |
| 46 | Lemma, E[W] → ∞ | step for 45; its exponent bounds Φ₁, Φ₂ are reused | 45, 52, 53, 55, 59, 62, 77, 79, 112, 114, 124, 130, 131, 143, 154, 179 | none |
| 47 | Lemma, pairs of independent sets by overlap | foundation (second-moment overlap bound) | 45, 52, 55, 62, 77, 104, 107, 143, 149, 150, 179, 184, 191 | none |
| 48 | Lemma, two good sets with few common points | step for 45; step 1 is the template "bound for one pair" | 45, 52, 55, 62, 63, 77, 79, 141, 143, 178, 184, 191 (and 121, 123, 136 by reference) | none |
| 49 | Lemma, two good sets with many common points | step for 45; template | 45, 52, 62, 77, 143, 178, 184 | none |

## Threads

1. **Kernels and the two-point axiom.** Reading order 2 → 1 → 3 → 4, with 6 as a historical first proof. Picked up by 9 (transfer), 12, 15/16, the Z_k line (168, 171, 173: Z_1 = K_2), 199/201 (near-kernels), 225 (the kernel formula is the only one of L at depth 3), and the type statements 205–235.
2. **Three-point classification complete.** 3 (8 patterns), 5 (K5), 7 (K9), 8 (5 present); 6 is redundant. Picked up by 10 (generalises 8), 12, 17/22/25 (generalise 5, 7), 27 (generalises 7's Fact 2), 171/173 (K9 = Z_2).
3. **Axioms and independence (logic side).** 9 → 11 → 12, then 13 → 20 → 26 → 28 (22 four-point axioms), and 14 → 15 → 16 (infinitely many). Picked up by 97, 167–175 (axiom-patterns, counting axiom frames), 168/171 (Conjecture 4.8 proved), 203 and 216 (Conjecture 4.5).
4. **Absence by structure: four-point absent frames.** 17 (with 18, 19) → 21, 22 (with 23, 24) → 25 → 27. These are classifier rules SPARSE, MERGED, CYCLE. Picked up by 50 (subset form), 69, 99/102 (no sink ⇒ absent), 170, 177, 202, and the Z_k line (27 for k ≥ 3).
5. **Presence by construction.** 8 → 10 (anchors), then 31–34 (221), 35–37 (319), 38 (set equations) → 39/40, 41, 42/43, 44 (seed theorems). Picked up by 55, 57 (ranges of p), 58, 61, 85 (out-forests, contains 36 and 41), 84 (generalises 37), 59 (the loopless case of 44), 101/164 (joins reuse 32/34).
6. **Second moment over independent sets: frame 215.** 29 → 30 → 45 with 46–49. Picked up by 52 (type E, every p, oscillation), and as the template for almost every later presence proof by second moment (55, 59, 62, 77, 79, 143, 178, 179, 184, 191, …).
7. **Numerics can mislead** (expectation versus probability). Remarks in 3, 6, 17, 30, 31 and 45. Not a statement thread, but the four-point story rests on it.

## Issues (actionable)

1. **Stale Javadoc name.** java/src/main/java/com/corbalab/thesis/CentralFrames.java, Javadoc of `seed` (about line 402): "applies, 3 or 4 if Theorem 42 or D (forests, see {@link #forest}) applies" → "Theorem 42 or 44". "D" is the pre-renumbering name of Theorem 44.
2. **Thesis hypothesis "diameter 2".** thesis/statements/008-three-point-present.md, remark "What the result gives": "By Lemma 3.26, a frame of diameter 2 (which almost every finite frame is) fails to validate" → "By Lemma 3.26, a 2-step complete frame (which almost every finite frame is; the thesis's 'diameter 2' is too weak, see logic.md, section 0) fails to validate". Same correction as in Cor. 4 and Thm 11.
3. **Stale reference to Conjecture 4.8.** thesis/statements/016-cycle-axioms.md, first remark: "it does not prove the conjecture, because a finite axiomatisation need not consist of formulae of the form χ_F." Add: "The conjecture is proved by other means in [Theorem 171](statements/171-not-finitely-axiomatisable-unconditionally.md) (frames Z_k)."
4. **Stale axiom count.** thesis/statements/016-cycle-axioms.md, remark "**A second proved axiom from four points.** … gives an independent axiom next to frame 20." Reword: C_3 = frame 98 is one of the 18 sparse four-point axioms of [Corollary 20](statements/020-eighteen-axioms.md); all 22 four-point axioms are proved.
5. **Conditional that is now settled.** thesis/statements/006-pattern-6-absent.md, remark "Consequences for the 3-point frames": "If $\chi_{F_2}$ is almost surely valid, then:" → "Since $\chi_{F_2}$ is almost surely valid ([Theorem 3](statements/003-frames-with-kernel.md)),". Also "which may be the more basic result" (the heading) reads as written before Thm 1.
6. **Corollary 12 wording and table.** thesis/statements/012-minimal-absent-frames.md:
   - "This also answers the question left open in Theorem 5 and Theorem 7" → drop it, or say "This is the general form of the remarks in Theorems 5 and 7".
   - The heading "What is still unproved." → "What the proof rests on." (the paragraph lists dependencies, not gaps).
   - Optionally add a six-point row (31,403; axioms.md) and Theorem 168 (an axiom at every size) to the table.
7. **Notation F_2 versus K_2.** The two-point kernel frame is F_2 in 3, 6, 9 (and three-point-frames.md mixes both) but K_2 in 14, 15, 16, 4's neighbours and the later statements. Pick one, or say in the notation table of statements/README.md that F_2 = K_2.
8. **Running count.** thesis/statements/026-frames-93-107.md: "With the 18 frames of Theorem 17, four points now give **20 independent axioms**." → add "(22 with Corollary 28)".
9. **four-point-frames.md (story file, minor).**
   - The comparison table row "proof of presence" cites only "Theorem 32 (p<1−1/e)" for 221. Add Theorem 55 (p<0.9313), or Theorem 39 for the classifier's route.
   - The sentence "[five-point-frames.md] brings this down to 5 open, after finding 4 that are oscillating" (in the seed section) is outdated: five points now have none open. → "brings this down to none open (4 oscillating)".
10. **Two counts for one theorem (clarity only).** Cor. 20 gives 361 new sparse five-point frames (Thm 17 alone, after kernel/transfer); README §3 and five-point-frames.md give 370 (SPARSE status including Thm 50). Consider a parenthesis in 020: "(370 with the subset form, Theorem 50)".

No duplicates, mismatched ranges of p, or results of unclear role were found in scope. 6, 8, 13, 14 and 32 are superseded or special cases, and each says so in its own file (6 only in its check note), except that 8 does not say it is contained in Lemma 10; Lemma 10 says it.
# Section B: "Five-point frames" (50–80) and "Frames of any size" (81–94)

Scope: 45 statements, all files read (statement, opening line, remarks, checks); citing statements spot-checked. "Rule" means a `CentralFrames.status` rule.

## Per statement

- **50 Thm, sparse theorem for a subset**: classifier rule (`sparseSubset`, SPARSE; also feeds TRANSFER at ≤5 points). USED BY: SPARSE rule (851 six-point classes first-rule), 170 (minimality table). Generalises 17. FLAGS: none.
- **51 Lemma, type-E partitions give suitable sets**: step for 52(b). USED BY: 52. FLAGS: none.
- **52 Thm, type E: an exponent decides**: classifier rule (`secondMoment`, MOMENT), and the source of the notation Λ_n / position / Φ1, Φ2 used throughout. It generalises 45 (frame 215) to type E and every p. USED BY: 53, 54 (the ranges); notation only in 55, 65, 70, 71, 76, 89; 204 (logic, depth-2 discussion). FLAGS: at p=1/2 the rule needs 53 (52 alone is conditional on Ψ⁻≥δ), but the dependency ROOTS give only [52] (see Issues).
- **53 Cor, type E present for q>0.2515**: end result (p-range thread). It is also the p=1/2 justification of the `secondMoment` rule. USED BY: 82 (table), secondMoment rule (not in ROOTS). FLAGS: the file records two AI checks, the index says 1.
- **54 Cor, type E oscillates for 0.0491<q<0.2514**: end result (oscillation at p≠1/2, an arithmetic cause). USED BY: 96 (logics along sizes), mentioned in 74. The p-range matches the index. FLAGS: none.
- **55 Thm, frame 221 for every p**: foundation (proof template). "Steps 1 and 3 of 55(a)" are the second-moment engine reused by 57, 59, 112, 114, 124, 130. Its end result is the p-range of 221. USED BY: 56, 57, 59, 82, 112, 114, 124, 130, 204. FLAGS: none. Not a rule root (221 at p=1/2 is Theorem 32 / the seed rule), which is correct.
- **56 Cor, 221 present for q>0.0687, oscillates below**: end result (p-range thread). USED BY: 82, 96; mentioned in 57, 74. FLAGS: the file records two AI checks, the index says 1.
- **57 Thm, in-seeds without q>1/e**: side result (extends 39 to every p; the classifier at p=1/2 does not need it). USED BY: nothing; cited only in docs (README, classification, five-point-frames). FLAGS: the referee note says "Not checked: that the five-point frames 30651 and 30655 satisfy the hypotheses". This is harmless for the classification (the seed rule via 39 covers them at p=1/2), but the example claim in the statement is unverified.
- **58 Thm, anchor with an out-seed**: classifier rule (`anchoredOutSeed`, ANCHORED). It is a special case of 85(b) (85 says so explicitly). It remains the model for the "single-point anchor" technique. USED BY: 85, 86, 100 (join lemma, as an exclusion), 177, 190 (technique). FLAGS: the rule is redundant given `anchoredOutForest` except for its earlier place in the chain. This is fine, but an overview should present 58 as the first case of 85.
- **59 Thm, five chains from a seed without a loop (16253, 30203, 30653, 30139, 15831)**: classifier rule (`chainSeed`, `chainSeed5`, `chainSeed15831`, CHAIN, applied to the frame without complete points via 82). USED BY: 82, 112, 114, 125, 132. FLAGS: for 15831 the second moment here is a sketch, superseded by 125 (the file says so). This is consistent.
- **60 Lemma, covering by a subset of a small set**: superseded by 84 (60 is the case c1=16). USED BY: 61 only. FLAGS: none.
- **61 Thm, frame 40703 present**: classifier rule (`outTree`, SEED, on e0). It is a special case of 85(a) ("a tree two steps deep"). USED BY: 82, 85 (as the case it generalises). FLAGS: its first remark ("same proof gives any out-tree… only five-point case claimed") is carried out by 85. A one-line forward pointer would help.
- **62 Thm, frames 30639 and 16239 present**: classifier rule (`determinedChain`, MOMENT, on e0). USED BY: 82, 103 (collapsing to 30639), 178. FLAGS: none.
- **63 Lemma, two good sets with few common points (determined configs)**: step for 62. It is also the template for the 15831 sketch in 59. USED BY: 62, 59, 178. FLAGS: none.
- **64 Thm, anchor with a seed without a loop**: foundation. It is the r=0 case of 83(a), which carries the `anchorSeed` rule (the referee note says the rule applies 83(a), not 64). The anchor-plus-seed technique is reused widely. USED BY: 73 (shared steps), 83, 93, 100, 107, 139, 140, 142, 147–150, 163. FLAGS: none.
- **65 Lemma, weighted sums over independent sets**: step (the summation tool of the cut-off theorems). USED BY: 66, 67, 68, 71, 76, 146. FLAGS: none.
- **66 Thm, a piece of the class is cut off**: classifier rule (`cutOff`, CUTOFF; also TRANSFER at ≤5). With 67 it is one of the two cut-off theorems that still decide six-point classes (30 classes together). USED BY: 71 (proof step), 170. FLAGS: none.
- **67 Thm, class cut off from a large cluster**: classifier rule (`cutOff`). USED BY: 170. FLAGS: none.
- **68 Thm, two seeds without loops, one class**: classifier rule (`cutOff`). In practice it matters only for ≤5 points via TRANSFER; it decides no six-point class (the CUTOFF count at six points is 66/67 only). USED BY: 170. FLAGS: none.
- **69 Thm, isolated pair, common exception**: classifier rule (`cutOff`), same remark as 68. USED BY: 170; mentioned in 75, 87. FLAGS: none.
- **70 Thm, chain whose last cluster is cut off**: classifier rule (`cutOff`), same remark as 68. USED BY: 170; mentioned in 59 (15831), 71, 76. FLAGS: none.
- **71 Thm, absent at almost all sizes**: foundation of the oscillation thread. It underlies the rules `oscillating` (with 73) and `almostAbsent` (ALMOST_ABSENT, now empty at ≤6 points). USED BY: 72, 73, 74, 83(b), 92, 146, 147, 166; logic.md (ML^d). FLAGS: none in the file.
- **72 Cor, exceptional sizes have density 0**: step for 74 and 83(b). USED BY: 74, 83, 96, 147, 166. FLAGS: none.
- **73 Thm, present at the exceptional sizes**: step and end result, the upper-limit-1 half of 74. It is the r=0 case of 83(b). USED BY: 74, 83, 147. FLAGS: the remark says "This theorem and Corollary 74 make the strongest claim in this collection" (also five-point-frames.md:135, "the largest claim in this work"). This is stale framing now that 171, 216/217 and the depth-3 work exist. The file records two AI checks (line 225 and line 243); the index says 1.
- **74 Cor, four frames without a limit at p=1/2 (13111, 14139, 15159, 30077)**: end result (headline: failure of convergence for χ_F; classification category "oscillating"). Rule: `oscillating` (OSCILLATING). USED BY: 83, 96, 147, 204; mentioned in 209, 213, 214 (the same mechanism at depth 3). FLAGS: the remark "This rests on Theorem 73, which has not been reviewed" should say "not reviewed by a person (two AI checks)".
- **75 Thm, isolated pair with an independent exception**: classifier rule (`cutOff` returns 6). At ≤5 points only frame 15799 is new. USED BY: 170. FLAGS: none.
- **76 Thm, a class that would have to feed two clusters (frame 29951)**: classifier rule (`cutOff` returns 7). It has a later life in the axiom thread: 29951 is an axiom frame with no axiom one-point extension. USED BY: 105, 170, 177, 202. FLAGS: none (202 correctly notes it is p=1/2 only).
- **77 Thm, frame 30191 present**: classifier rule (`chainWithChoice`, MOMENT, on e0), and a foundation for later second moments ("a chain with a choice"). USED BY: 82, 100, 103, 104, 105, 179, 186. FLAGS: none.
- **78 Lemma, coinciding absent arrows of two chain configurations**: step for 77. Reused as the overlap bound in 104, 179, 180, and as the model for 80. USED BY: 77, 80 (by analogy), 104, 179, 180. FLAGS: none.
- **79 Thm, frames 46973 and 40699 present (mutual pair)**: foundation. It carries the `mutualPair` rule (MOMENT, on e0) and is the base of the whole mutual-pair family. USED BY: 82, 93, 100, 103, 115, 117–119, 121, 123, 131, 135, 136, 138, 141, 145, 155, 160, 161, 178. FLAGS: none.
- **80 Lemma, coinciding forbidden arrows of mutual-pair configurations**: foundation (combinatorial core of 79 and its family). USED BY: 79, 93, 115–119, 121, 123, 131, 134–136, 138, 155, 160, 161, 178. FLAGS: none.
- **81 Lemma, adding complete points**: foundation of the complete-points thread. USED BY: 82, 163, 165, 166; mentioned in 100. FLAGS: none.
- **82 Cor, second-moment frames with further complete points**: classifier rule, through `withoutCompletePoints` (e0) for `outTree`, `chainSeed*`, `determinedChain`, `chainWithChoice`, `mutualPair`. It is partly superseded by 165/166 for everything proved later. USED BY: those five rules; 165 (extends it). FLAGS: (i) a stale cross-reference: "by the two remarks before Lemma 81". Lemma 81 has one paragraph before it (absence passes up, Lemma 9) and the "Oscillating frames" remark after it. (ii) Its referee note says the classifier no longer applies e0 to the rules of 104, 105, 115, 117, 119, 121, 123, 131, 133, 135, 136, 138, and the code confirms this. But `thesis/scripts/statement_dependencies.py` ROOTS still attach 82 to all of them, so dependencies.md over-states 82's load (see Issues). The usage map's "roots" for 82 inherits the same error.
- **83 Thm, anchor theorems with further points**: classifier rule (`anchorSeed` = 83(a), MOMENT, 26 six-point classes; `oscillating` = 83(b), the 16 six-point oscillating classes with upper limit 1). It generalises 64 and 73/74. USED BY: those rules; 147, 163, 165, 166 (mentions/extensions). FLAGS: none.
- **84 Lemma, covering by a subset, any constant**: foundation (it supersedes 60). USED BY: 85, 86, 190, 192; mentioned in 113, 154, 171. FLAGS: none.
- **85 Thm, out-forests with or without an anchor**: classifier rule (`outForest` SEED, `anchoredOutForest` ANCHORED; 5 + 120 six-point classes). It contains 36, 41, 58, 61. It is also the presence half of 171 (ML^as not finitely axiomatisable, via 85(a) for path frames). USED BY: 86, 100, 171, 190, 192; logic.md, the note `ml-as-not-finitely-axiomatisable.tex`. FLAGS: none. It is a key bridge from the classification to the logic headline.
- **86 Thm, in-star frames next to an anchor**: classifier rule (`anchoredInStar`, ANCHORED, 61 six-point classes). USED BY: 100. FLAGS: a minor wording problem. The remark "the statement is part of Theorem 85 and of Theorem 58" holds for 58 only when there is a single seed.
- **87 Lemma, clusters on a cycle of absent arrows**: step (sharp bound of 88) and foundation of the criterion family. USED BY: 88, 89, 90, 91, 108, 109, 111. FLAGS: none.
- **88 Thm, first-moment criterion for any frame**: classifier rule (`criterion(e,false)`, CRITERION, 101 six-point classes alone; it holds for 286,025). It is the main general absence tool, and the basis of the decidable recursively axiomatised sublogic in logic.md / 97. USED BY: 90, 91, 92, 106, 108–111, 144, 145, 159; 97, 98, 171 (mentions); FirstMoment.java. FLAGS: a stale count in the remark "Consistency with the other theorems": "holds for no frame with at most six points that another theorem shows to be present or oscillating (604 classes)". The current number is at least 771 (3+12+74+4 at 3–5 points + 678 at six). The same staleness appears in six-point-frames.md:45 ("none of the 510 present or oscillating ones").
- **89 Lemma, cycle with capped/tied clusters (and addendum)**: step for 90 and for 92 (the addendum). USED BY: 90, 92, 108, 109, 144; mentioned in 159. FLAGS: none.
- **90 Thm, criterion with leaves**: classifier rule (`criterion(e,true)`, LEAVES, with 108–110, 144; 236 classes). USED BY: 91, 92, 106, 108–111, 144, 145, 159. FLAGS: the remark "What it does not settle" is stale. It says "For 43 of the six-point classes that remain unsettled … some of them may oscillate … a rule for [jointly forced clusters] … was left out." Since then no six-point class is open. The ties were settled by 91/106/111/145 (absent) and 92–94 (oscillating), and joint forcing by 108/109. "What it settles" is correctly marked as first-written counts with a December update.
- **91 Thm, chain with a hosted point (tie)**: classifier rule (`chainTie`, TIE, 16 classes). USED BY: 106, 109, 110, 111, 145, 159 (as the template for ties). FLAGS: none.
- **92 Thm, equality in the criterion: absent at almost all sizes**: step for 94. Rule: `criterionWithTies` (feeds OSCILLATING with 93; ALMOST_ABSENT otherwise, none at ≤6). USED BY: 94, 96, 109, 110, 159. FLAGS (stale remarks): (i) "The other six (16096495, …, 20446843) get the status ALMOST_ABSENT". They are now OSCILLATING by Corollary 94. (ii) The 16103279 remark ends "Nothing of this is proved … That would be a fourth kind of behaviour". This is now proved by 93/94 and 159–161 (upper limit exactly 0.0860), so a pointer is needed. (iii) The remark "Ties that the theorem does not cover. Six further six-point classes … very probably absent" has no pointer to the theorem that now settles them (all six-point classes are classified).
- **93 Thm, mutual pair with a hosted point: not absent**: step for 94. USED BY: 94, 96, 159, 160, 161, 165, 166. FLAGS: the remark "Which frames" contradicts itself. It says "Five are present by other theorems (four by an anchor construction, one by a second moment)… Six satisfy Theorem 92… Ten are present by other theorems". Since 16 = 6 + 10, the "Five are present" sentence is a leftover from before.
- **94 Cor, six frames without a limit, upper limit below 1**: end result (headline: a fourth kind of behaviour, upper limit strictly between 0 and 1). Rule: `anchoredMutualPair && criterionWithTies` (OSCILLATING). Completed by 159–161. USED BY: 96, 159–161, 165, 166, 204; mentioned in 214, 228, 229. FLAGS: (i) "Rests on Theorems 92 and 93, which have been checked by a second AI session only". Both now record two checks, so update the wording. (ii) "The sixteen classes that have it [OSCILLATING] by Theorems 71 and 73 have upper limit 1". At six points these are by 83(b), and 8 more have upper limit 1 by 147. (iii) The `CentralFrames.java` class comment for this status is stale: "the upper limit is not known to be 1 (numerically it is about 0.08)". Theorem 161 gives exactly 1−e^{−0.0899}=0.0860.

## Threads

1. **p-dependence through the lattice Λ_n (every p)**: 52 (with 51) → 53, 54; 55 → 56, 57. Frames 215/type E and 221 are present, oscillating or absent according to q, for an arithmetic reason (a coarse lattice). Picked up by 82 (p-ranges of the complete-point families), 96 (logics along sizes), 204 (logic at depth 2). 57 is the loose end (not used).
2. **Second moments for determined configurations at p=1/2**: 45 → 59 (55's engine), 62 (63), 77 (78), 79 (80), 64. One independent set (plus anchor or choice) determines the partition, and overlaps are paid by the coinciding-arrows lemmas. Picked up by 82, 83(a), 100–105, 112–158 (the six-point presence theorems), 165, 178–179, and the determined schemes 184–191, which systematise exactly this pattern.
3. **Constructions for every p (thin covering sets)**: 58; 60 → 61; generalised as 84 → 85, 86. Out-forests and in-stars, with or without a single-point anchor. Picked up by 100, 190, 192, and crucially 171 (Goranko 4.8 via Z_k and path frames, 85(a)).
4. **Absence from a small sub-configuration**: 50, 65 → 66, 67, 68, 69, 70, 75, 76. Mostly overtaken in practice by 88/90 (only 66/67 still decide six-point classes, 30), but they are needed for the ≤5-point classification and for TRANSFER. Picked up by 170 (minimality relative to theorems), and through 76 by 177 and 202 (axiom frames).
5. **No limiting probability at p=1/2**: 71 → 72, 73 → 74 → 83(b) (upper limit 1); 92 (with 89's addendum), 93 → 94 (upper limit below 1) → 159–161 (exact 0.0860). Picked up by 96 (ML^d vs ML^as, logics along sizes), 146/147, 166, 204, and the depth-3 oscillating types 209, 213, 214, 228, 229 (the same "first moment of order 1 or √L at a window of sizes" mechanism).
6. **The first-moment criterion for any frame**: 87 → 88; 89 → 90 → 91 (tie, absent), 92 (tie, almost absent). Picked up by 106, 108–111, 144, 145 (refinements), FirstMoment.java, the six-point classification, and 97/98 plus logic.md (a decidable, not finitely axiomatisable sublogic of ML^as).
7. **Complete points**: 81 → 82 → 165, 166 (the same for the later presence and oscillation theorems).

## Issues (actionable)

1. `thesis/scripts/statement_dependencies.py` ROOTS (and so `thesis/dependencies.md`): 82 is attached to `chainWithTwoChoices`, `treeFrame`, `mutualPairDoubled`, `mutualPairBoth`, `mutualPairMissed`, `threeCyclePendant`, `trianglePendant`, `mutualPairMissedFourth`, `mutualPairPendantMissed`, `bipartitePath`, `coreWithLeaf`, `seedThreeLevelChain`. These rules receive the whole frame `e`, not `e0` (`CentralFrames.status`, line ~2066, and 82's own referee note). Keep 82 only for `outTree`, the `chainSeed*` rules, `determinedChain`, `chainWithChoice` and `mutualPair`, then regenerate dependencies.md. Also add 53 to `'secondMoment (MOMENT)': [52]`, since presence at p=1/2 needs 53.
2. `082-families-with-complete-points.md`, remark "For other values of p": "by the two remarks before Lemma 81" → "by Lemma 9 (noted before Lemma 81) and the remark 'Oscillating frames' after it".
3. `088-first-moment-criterion.md`, remark "Consistency": "(604 classes)" is stale (≥771 now: 678 at six points). Also `six-point-frames.md:45`, "none of the 510 present or oscillating ones" (678).
4. `090-criterion-with-leaves.md`, remark "What it does not settle": mark it as history, or rewrite it. No six-point class is open; the ties are 91, 106, 111, 145 (absent) and 92–94 (oscillating), and joint forcing is 108/109.
5. `092-ties-almost-absent.md`:
   - "The other six (…) get the status ALMOST_ABSENT." → "…are OSCILLATING by Corollary 94".
   - The 16103279 remark: append that this is now proved (93, 94; upper limit exactly 0.0860 by 159–161).
   - "Ties that the theorem does not cover … very probably absent": add the statement that now settles these six classes.
6. `093-mutual-pair-with-anchor.md`, "Which frames": delete the leftover sentence "Five are present by other theorems (four by an anchor construction, one by a second moment), which is consistent."
7. `094-no-limit-below-one.md`:
   - "*Rests on Theorems 92 and 93, which have been checked by a second AI session only.*" → "…checked by two AI sessions, not by a person".
   - "The sixteen classes that have it by Theorems 71 and 73 have upper limit 1" → "by Theorem 83(b) (16) and Theorem 147 (8)".
8. `java/.../CentralFrames.java` class comment (OSCILLATING / Corollary 94): "the upper limit is not known to be 1 (numerically it is about 0.08)" → "the upper limit is exactly 1 − e^{−0.0899} ≈ 0.0860 (Theorem 161)". The OSCILLATING item should also mention Theorem 83(b) for six points.
9. `074-oscillating-at-half.md`: "which has not been reviewed and whose margin is small" → "which has not been reviewed by a person (two AI checks) and whose margin is small".
10. `073-present-at-exceptional-sizes.md` ("make the strongest claim in this collection") and `five-point-frames.md:135` ("the largest claim in this work"): stale framing since 171, 216/217 and the depth-3 work. Reword as "the strongest claim of the five-point classification".
11. Index column "AI checks" (`thesis/statements/README.md`): 53, 56 and 73 each record two AI checks in their files but are listed as 1.
12. Minor:
    - `057-in-seeds-every-p.md`: it is unverified that 30651/30655 satisfy its hypotheses. Check them with the classifier, or drop the sentence "At five points this concerns the frames 30651 and 30655".
    - `086-anchored-in-stars.md`: "part of Theorem 85 and of Theorem 58" → "part of Theorem 85 (and of 58 when there is a single seed)".
    - `061-frame-40703-present.md`: the first remark could point to 85.
# Section C: six-point and seven-point frames (statements 103–166, 178–180, 184–187, 190–192)

Sources: statement files (opening, statement, remarks), `CentralFrames.status` / `withCompletePoints`, `thesis/dependencies.md` (six-point counts "first rule / only rule"), `seven-point-unsettled.txt`. I also ran one extra check (scratch Java, `scratchpad/review/subsume/`, about 2 minutes): for every six-point class that one of the in-scope presence predicates accepts, I tested whether one of the late general predicates also accepts it (`DeterminedSchemes.present` = 184–187, `hostedOutForest` / `anchoredHostedOutForest` = 190, `DeterminedSchemes.theorem191` = 191, `joinOfSchemes` = 192), and which rules hold together. The results are given below as "gen k/n": k of the n six-point classes the predicate accepts also satisfy a general theorem.

Notation: "6pt a/b" means the rule is the first rule for a six-point classes and the only rule on its side for b, as in dependencies.md.

## Per statement

### Presence and absence at six points

- **103 Lemma+Thm, adding a source.** ROLE: classifier rule `sourceAdded` (SOURCE), 6pt 4/4. The lemma is also a general tool (a source missed by one point). USED BY: 165 (104 and 107 explain why it does not apply). FLAGS: gen 4/4 (two classes by 184–187, two by 191), so the "only rule" count 4 is too high. The remark "22 host-free open six-point classes" is historical: none is open now.
- **104 Thm, frame 16119775.** ROLE: rule `chainWithTwoChoices`, 6pt 1/1; the model proof for 105. USED BY: 105, 165. FLAGS: gen 0/1 (two choices; 186 allows one). Line 5 of 105 says 105 "generalises Theorem 104", but 105 line 26 says 16119775 is not a simple tree frame, so 105 does not contain 104.
- **105 Thm+Cor, tree frames.** ROLE: rule `treeFrame` (MOMENT), 6pt 14/7. It is a fixed list `TREE_FRAMES` of the 14 classes of the corollary, not the general hypotheses. USED BY: 106, 136, 165, 177. FLAGS: **gen 14/14**, all by 184–187. So at six points it is a special case of the determined-scheme theorems, and its "only 7" count is wrong. The open problem "why only simple trees … has not been found" is partly met by 184–186 (one choice node), but not for several choices (104).
- **106 Thm+Cor, two leaves tie.** ROLE: rule `twoLeafTie` (TIE), 6pt 2/2. USED BY: 109 (addendum), 110, 145 (model). It is also the motivation for 178. FLAGS: none.
- **107 Thm+Cor, anchor + seed + source.** ROLE: rule `anchorSeedSource`, 6pt 11/0. It is a step: 139 is written as a list of changes to 107, and 150 uses it too. It is a **special case of 139**: the 139 predicate accepts all 16 classes that the 107 predicate accepts (139 remark: "the sixteen of Theorem 107"). FLAGS: it is still a separate rule placed just before 139 in the same clause, so it is redundant (only-count 0). six-point-frames.md line 14 credits it with "(11)".
- **108 Thm+Cor, jointly forced clusters.** ROLE: part of rule `criterion(true)` (LEAVES) with 90; 5 classes. USED BY: 109, 110, 111, 144. FLAGS: the remark "What it does not settle" (line 102) ends "7728631 remains". That class is settled by Theorem 110.
- **109 Thm+Add+Cor, joint pairs.** ROLE: LEAVES, 11 classes; the addendum feeds `chainTie` (Theorem 91) for 8101627 and 8363771. USED BY: 110, 111, 144. FLAGS: none.
- **110 Thm+Cor, pinned leaves / free partners.** ROLE: LEAVES, 1 class (7728631). USED BY: 111, 144. FLAGS: none.
- **111 Thm+Cor, seed on forced cycles (tie).** ROLE: rule `seedTie` (TIE), 6pt 4/4 (group D). USED BY: none. It is an end result of the six-point absence thread. FLAGS: none.
- **112 Thm, seed, class and typed points.** ROLE: rule `seedClass` = 1, together with 114; 6pt 20/14 for both. It is also the model for the "pool" construction (114, 118, 124, 130, 132). USED BY: 114, 119, 124, 130, 165. FLAGS: gen 14/30 for the predicate `seedClass` (all by 184–187).
- **113 Lemma, confined covering.** ROLE: step for 114 (and 165). FLAGS: none.
- **114 Thm, seed, class and one absent pair.** ROLE: part of `seedClass` (= 2). USED BY: 165. FLAGS: none.
- **115 Thm, class 24625019.** ROLE: rule `mutualPairDoubled`, 6pt 1/0. **Superseded and a special case**: 118 states that it contains 115, and 191 also covers the class (gen 1/1). USED BY: 118 (mention), 165. FLAGS: redundant rule. README already says "also by".
- **116 Lemma, five-set coinciding arrows.** ROLE: step for 117 only, so it belongs to an alternative proof (see 117). FLAGS: none beyond that.
- **117 Thm, class 20905711.** ROLE: rule `mutualPairBoth`, 6pt 1/0. A special case of 118 (by 118's own text) and of 191 (gen 1/1). FLAGS: redundant rule.
- **118 Thm, mutual pair + typed points.** ROLE: rule `mutualPairTyped`, 6pt 1/1 (20445039). It generalises 79 type A, 115 and 117. USED BY: 119, 131, 165. FLAGS: gen 3/4 (191). The class it settles alone is not covered by 191.
- **119 Thm, class 20446973.** ROLE: rule `mutualPairMissed`, 6pt 1/1. USED BY: 165. FLAGS: gen 1/1 (191), so it is not "only".
- **120 Lemma, three-cycle coinciding arrows.** ROLE: step for 121, 137 and 138.
- **121 Thm, class 25017853.** ROLE: rule `threeCyclePendant`, 6pt 1/1; gen 0. It is also the model for the far/close method of 125 and 136. USED BY: 123, 136, 138, 165.
- **122 Lemma, triangle coinciding arrows.** ROLE: step for 123, 137 and 138.
- **123 Thm, three triangle classes.** ROLE: rule `trianglePendant`, 6pt 3/3; gen 0. USED BY: 136, 138, 165.
- **124 Thm, class 8371963.** ROLE: rule `seedClassMissed`, 6pt 1/1. USED BY: 165. FLAGS: gen 1/1 (184–187).
- **125 Thm, frame 15831 with a full second moment.** ROLE: foundation, the model for 126–129, 132, 133 and 153. It is not a rule of its own, but it is the only complete proof behind `chainSeed15831`: Theorem 59 line 123 says that for 15831 the second moment there is a sketch. FLAGS: `ROOTS` in statement_dependencies.py gives `chainSeed… (CHAIN)` the roots [59, 82] and not 125.
- **126 Thm, class 8252919.** ROLE: rule `seedClassKernel`, 6pt 1/1; gen 0. USED BY: 127–129, 165.
- **127 Thm, class 16117239.** ROLE: rule `seedClassAvoided`, 6pt 1/1; gen 0. USED BY: 128, 165.
- **128 Thm, class 8109819.** ROLE: rule `seedClassIndependentMissed`, 6pt 1/1; gen 0. USED BY: 129, 165.
- **129 Thm, class 8109821.** ROLE: rule `seedClassInnerSet`, 6pt 1/1; gen 0. It sits at depth 12 (129→128→127→126→125→59…). The identical $E[W'']$ figures in 126–129 are explained in their texts, so this is not a duplication error.
- **130 Thm, split class.** ROLE: rule `seedSplitClass`, 6pt 2/1. It is the model for 150 and 153. FLAGS: gen 18/25 for the predicate (184–187, 190b).
- **131 Thm, four mutual-pair classes.** ROLE: rule `mutualPairMissedFourth`, 6pt 4/4. FLAGS: gen 2/4 (191).
- **132 Thm, 15831/30653 with typed points.** ROLE: rule `seedClassTypedAtT`, 6pt 5/5. FLAGS: gen 3/8 (184–187).
- **133 Thm, three-level chain.** ROLE: rule `seedThreeLevelChain`, 6pt 3/3. FLAGS: gen 2/4. Its remark cites `predicates-run.txt`, which does not exist in the repo.
- **134 Lemma.** ROLE: step for 135.
- **135 Thm, classes 20446943 and 20905949.** ROLE: rule `mutualPairPendantMissed`, 6pt 2/2. FLAGS: gen 2/2 (191), so it is not "only".
- **136 Thm, class 20971231.** ROLE: rule `bipartitePath`, 6pt 1/1; gen 0.
- **137 Lemma.** ROLE: step for 138.
- **138 Thm, four triangle/3-cycle-with-leaf classes.** ROLE: rule `coreWithLeaf`, 6pt 4/4; gen 0. USED BY: 153 (it was a model before the rewrite), 165.
- **139 Thm+Cor, anchor/seed/source without the arrow to the anchor.** ROLE: rule `anchorSeedSourceFree`, 6pt 14/12. It generalises 107. USED BY: 141, 165. FLAGS: its remark names the classifier predicate "`A2.a22`", which does not exist. It should say `CentralFrames.anchorSeedSourceFree`.
- **140 Thm+Cor, anchor splitting the class.** ROLE: rule `anchorSeedSplitClass`, 6pt 4/0. It is a step for 142 (and 141). FLAGS: **all 4 of its classes also satisfy `anchorSeedTwoParts` (142)**, so it is a special case at six points and its rule is redundant. Its remark names "`A2.a23`", which does not exist.
- **141 Thm, mutual pair + seed + two hosts.** ROLE: rule `mutualPairSeedHosts`, 6pt 1/1. FLAGS: none.
- **142 Thm+Cor, anchor + seed with a class of two parts.** ROLE: rule `anchorSeedTwoParts`, 6pt 26/26. FLAGS: gen 9/43.
- **143 Thm+Cor, thin anchor on 215.** ROLE: rule `thinAnchor215`, 6pt 11/11. It is also cited in logic.md (the list of cluster scales) and by 177. FLAGS: gen 5/12 (184–187).
- **144 Thm+Cor, merged leaves as pins.** ROLE: LEAVES (flag `pinFamilyAllowed`), 2 classes. FLAGS: its remark "The classifier" describes `crit/CentralFramesE2.java` as "a copy of CentralFrames.java with one change". That file does not exist; the change now sits in CentralFrames under `pinFamilyAllowed`.
- **145 Thm+Cor, mutual-pair two-leaf tie.** ROLE: rule `pairTwoLeafTie`, 6pt 1/1 (18841591). USED BY: 177 and 178 (axiom-extension work). FLAGS: none.
- **146 Thm, cut-off missed by the anchor.** ROLE: rule `cutOffMissedByAnchor` (CUTOFF), 6pt 8/8.
- **147 Thm, cut-off reached by the anchor.** ROLE: rule `cutOffReachedByAnchor` (OSCILLATING), 8 classes. USED BY: 165, 166, 204 (logic).
- **148 Thm+Cor, seed chain with a cut-off source (absent).** ROLE: rule `chainSourceAbsent`, 6pt 2/2. FLAGS: the remark "A new axiom? … once the classifier has the rule" is stale; the rule exists.
- **149 Thm+Cor, seed chain with a source.** ROLE: rule `chainSourcePresent`, 6pt 5/5 (gen 1/6).
- **150 Thm+Cor, anchor of three points in the class.** ROLE: rule `anchorSetInSeedClass`, 6pt 3/3. The corollary lists 4 classes, one of them settled earlier, which is consistent.
- **151 Thm+Cor, mutually missed anchor and seed (absent).** ROLE: rule `missedAnchorAndSeed`, 6pt 1/1 (3530231).
- **152 Lemma.** ROLE: step for 153. FLAGS: its header line gives no range of $p$ and no "First needed" (it reads "Used in …"). The index says "any p", while the other coinciding-arrows lemmas say "not about p".
- **153 Thm, class 16121311.** ROLE: rule `seedTwoPartsTwoLeaves`, 6pt 1/1. Self-contained since December.
- **154 Lemma.** ROLE: step for 155.
- **155 Thm, class 20904703.** ROLE: rule `pairRegionLeaf`, 6pt 1/1.
- **156 Lemma.** ROLE: step for 158. FLAGS: the file says "not about p" and the index says "any p".
- **157 Lemma.** ROLE: step for 158.
- **158 Thm, class 16121695.** ROLE: rule `seedClassSharedLeaf`, 6pt 1/1.

### The oscillating frames of Corollary 94

- **159 Thm, limsup ≤ 0.0899.** ROLE: not a status rule; the Java helper is `limsupBelowOne`. It refines Corollary 94. It is a step for 161 (161's hypotheses are 159's, and 159's $G(n)$ is reused) and is used by 165 and 166. FLAGS: none.
- **160 Cor, limsup ≥ 0.0825.** ROLE: **superseded as a result** by 161 (0.0860), but still a step: its window second moment is used in 161 and 166. Its remark "The gap (closed since by Theorem 161)" says so correctly.
- **161 Thm, Poisson limit, limsup = 1−e^{−0.0899} = 0.0860.** ROLE: end result (exact upper limit for six classes). It is used in logic.md and by 166, and is the analogy cited in 228 and 229.

### Further complete points (the seven-point classifier)

- **162 Lemma.** ROLE: step for 165.
- **163 Lemma.** ROLE: step for 165 and 166.
- **164 Lemma.** ROLE: step for 165. FLAGS: the index gives the range as "p = 1/2"; the file says "as Lemma 100 (the frames below: p = 1/2)".
- **165 Cor, presence theorems from 100 on with complete points.** ROLE: the foundation of `withCompletePoints` (the seven-point classifier). FLAGS: the remark "**The proposed change to the classifier.** … Add one clause" is stale. The clause is implemented, with an extra argument `almostAbsentItself` that the remark does not mention. The snippet comment has the typo "Corollaries Corollary 165, Corollary 166". The number of seven-point classes this settles is not recorded anywhere I found.
- **166 Cor, the oscillating frames of 147 and 94 with complete points.** ROLE: the oscillating branch of `withCompletePoints`. FLAGS: two remarks are stale. "In the clause proposed in Corollary 165" (the clause is implemented). "In the sample of unsettled seven-point frames, three frames are of this kind" refers to the removed `seven-point-sample` files; the full enumeration should be cited instead.

### Seven points

- **178 Thm, two leaves with one hosted (classes 33817100283, 38621150199).** ROLE: side result for Proposition 177 (one-point extensions of the axiom frames 16241663 and 18841591). It is **not a classifier rule**. FLAGS: **both classes are still listed as OPEN** in `thesis/seven-point-unsettled.txt` (rows "6 OPEN 13 42 43 45 56 66 33817100283" and "6 OPEN 14 25 52 63 64 65 38621150199"), so they are counted among the 3,414 open classes in seven-point-classes.tsv, classification.md and CLAUDE.md, although Theorem 178 proves them present (one AI check).
- **179 Thm, chain with a hosted middle point (class 33817100271).** ROLE: side result for 177. It is not a rule, but its class is settled by Theorem 186 (`DeterminedSchemes.present`); the 186 remark says that 179 proved it by hand. FLAGS: 179 does not mention 186. It could add one line saying that the class is also covered by Theorem 186.
- **180 Lemma.** ROLE: step for 179.
- **184 Thm, plain determined schemes.** ROLE: part of rule `DeterminedSchemes.present` (MOMENT, placed last); 51 seven-point classes, 0 at six points by position. It contains 45 and 62. USED BY: 185–187, 191, 192. (The usage map's "194" is a false positive; 194 does not cite it.) FLAGS: it says "51 of the 4,923 open seven-point classes ([seven-point-unsettled.txt])". The linked file now lists 3,414 open classes, so the figure should be marked as the count at the time.
- **185 Thm, leaf groups.** ROLE: same rule; 21 more classes (72 with 184).
- **186 Thm, one chosen cluster.** ROLE: same rule; 28 more classes (100 for 184–186). It contains 77 and the class of 179.
- **187 Thm, tiny hosted point.** ROLE: same rule; 32 classes. FLAGS: "(they are in the current list of unsettled classes)" is stale; since the rule was added they are no longer in that list.
- **190 Thm, out-forests with hosts (every p).** ROLE: rules `hostedOutForest` (SEED, 2 classes) and `anchoredHostedOutForest` (ANCHORED, 1,242 classes) at seven points. It generalises 85. At six points (b) holds for 409 classes, all settled earlier.
- **191 Thm, pair root.** ROLE: rule `DeterminedSchemes.theorem191`, 37 seven-point classes. It contains 79 (40699, 46973). At six points it also covers the classes of 115, 117, 119 and 135, 3 of the 4 classes of 118, 2 of the 4 of 131 and 2 of the 4 of 103.
- **192 Prop, joins of schemes and out-forests.** ROLE: rule `joinOfSchemes` (JOIN), 15 seven-point classes. At $p=\frac12$ it contains Lemma 101 and the lists of the old `joinPresent` rule.

## Threads

1. **Refinements of the first-moment criterion (absence; general, for every p with a p-dependent hypothesis):** 90 → 108 → 109 → 110 → 144, implemented as the single rule LEAVES (236 six-point classes, 235 of them settled by it alone). This is general machinery, but each refinement was added to catch 1–11 specific classes.
2. **Ties at the margin of the criterion (absence through powers of log n; hypotheses phrased generally, but each fits 1–4 classes):** 91 (outside the scope) → 106 → 111 → 145. They feed the axiom-extension questions (177, 178).
3. **Seed and anchor cut-offs (absence and oscillation, extending 71 and 73):** 146 (absent), 147 (oscillating), 148 and 151 (absent; written as one-shot union bounds). The hypotheses look general, but the rules settle 8, 8, 2 and 1 classes.
4. **The oscillating frames of Corollary 94 (exact limit):** 93/94 → 159 → 160 → 161, then 166. This is a finished, self-contained line; 160 is kept as a step.
5. **Single-class second moments, mutual-pair family:** 79 → 115 (with 116), 117, then **118** (which contains 115 and 117) → 119, 131, 135 (with 134), 141. Triangles and cycles: 120/121, 122/123, 137/138, 136. Regions: 154/155. These are ad hoc, one rule per 1–4 classes. Theorem 191 now covers about half of the mutual-pair classes; the triangle and cycle classes are covered by no general theorem.
6. **Seed–class constructions:** 59 → 112 (with 113) → 114, 124, 130, 132, 133. Then 125 (the full 15831 proof) → 126 → 127 → 128 → 129, each written as changes to the one before (a depth-12 chain), → 153 (152), 158 (156, 157), 149. These too are ad hoc; 184–187 cover part of the predicates' classes (112/114: 14/30; 130: 18/25; 132: 3/8; 133: 2/4; 124: 1/1), but 126–129, 153 and 158 are covered by nothing general.
7. **An anchor with a seed:** 64 → 107 → **139** (which contains 107), 140 → **142** (which contains the classes of 140), 150, 143 (thin anchor). These are semi-general; 190(b) and 184–187 cover some of their classes.
8. **Sources and joins:** 103 (Lemma general, Theorem 4 classes) and 192. The six-point theorem of 103 is now covered by 184–187 and 191.
9. **Complete points:** 162, 163, 164 → 165, 166. This is what makes all six-point presence theorems apply to seven-point frames with a complete point.
10. **General presence criteria (the seven-point era; computer-checked hypotheses):** 184 → 185 → 186 → 187, 191, 190, 192. They are the general replacement for threads 5–7. My check shows that at six points they cover tree frames (105, 14/14), sources (103, 4/4), 124, 115, 117, 119 and 135 completely, and many classes of 112/114, 130, 132, 133, 142 and 143. They do not cover 104, 121, 123, 126–129, 136, 138, 140, 150, 153, 155 or 158.
11. **Hand proofs for the axiom-extension question:** 178, 179 (with 180). These are side results; 179 has since been absorbed by 186, while 178 is still not in the classifier.

## Issues (actionable)

1. **Theorem 178's classes are counted as open.** `thesis/seven-point-unsettled.txt` lists 33817100283 and 38621150199 as OPEN. As a result seven-point-classes.tsv, classification.md and CLAUDE.md ("3,414 open") count them as open, although Theorem 178 proves both present. Either add a rule (for example a predicate for the two frames of 178, placed last like the others) and regenerate, or annotate both rows and the counts.
2. **"Only rule" counts in dependencies.md ignore the late general rules.** The counts were computed without `DeterminedSchemes.present`, `theorem191`, `hostedOutForest`, `anchoredHostedOutForest` and `joinOfSchemes`, but these hold for many six-point classes. Examples: `treeFrame` 14/7 should be 14/0 (all 14 satisfy 184–187); `sourceAdded` 4/4, `mutualPairMissed` 1/1, `mutualPairPendantMissed` 2/2 and `seedClassMissed` 1/1 should all be 0; `mutualPairMissedFourth`, `thinAnchor215`, `seedClassTypedAtT`, `seedThreeLevelChain` and `chainSourcePresent` are partly covered; 190(b) alone holds for 409 six-point classes. The comment in `thesis/scripts/statement_dependencies.py` line 119 ("at six points it applies only to 72 classes settled earlier") acknowledges this, but the counts and the "By fragility … most present classes … rest on a single rule" summary were not adjusted. The fix is to recompute the only-rule counts with the late rules included, or to state the caveat in the Summary.
3. **`chainSeed15831` has the wrong roots.** In `statement_dependencies.py` `ROOTS`, the rule is rooted at [59, 82]. Add 125, since 59 line 123 says its 15831 second moment is a sketch and 125 is the full proof.
4. **Redundant rules (decide whether to keep or document).** `mutualPairDoubled` (115) and `mutualPairBoth` (117) are contained in 118 (its text says so) and in 191. `anchorSeedSource` (107) is contained in `anchorSeedSourceFree` (139): 16/16 classes. `anchorSeedSplitClass` (140) is contained in `anchorSeedTwoParts` (142): 4/4. `treeFrame` (105) is contained in `DeterminedSchemes.present`. Each of these has only-count 0 (or should have). At least the index or the files could say "special case of …".
5. **Stale code names.** 139 remark "The classifier.": "`A2.a22` accepts 32 six-point classes" should be `CentralFrames.anchorSeedSourceFree`. 140 remark: "The predicate `A2.a23`" should be `CentralFrames.anchorSeedSplitClass`. 144 remark: "`crit/CentralFramesE2.java` is a copy of `CentralFrames.java` with one change in `sharpMerged`" should describe the flag `pinFamilyAllowed` in `CentralFrames`. 133 cites "`predicates-run.txt`", which is not in the repo.
6. **Stale "proposed" and "open" wording.**
   - 165: the remark "**The proposed change to the classifier.** … Add one clause" is implemented. Rewrite it in the past tense, mention the `almostAbsentItself` argument, and fix "Corollaries Corollary 165, Corollary 166".
   - 166: "In the clause proposed in Corollary 165" (implemented), and "In the sample of unsettled seven-point frames, three frames are of this kind" (the sample was removed; use the full enumeration).
   - 148: "A new axiom? … once the classifier has the rule" (the rule exists; run `Axioms` or state the result).
   - 108 line 102: "7728631 remains" should add "(settled by Theorem 110)".
   - 187: "(they are in the current list of unsettled classes)" should read "were".
   - 184: "51 of the 4,923 open seven-point classes" should say this was the count at the time; the linked file now has 3,414.
7. **105 vs 104.** 105 line 5 says "This generalises … Theorem 104", but line 26 says 16119775 is not a simple tree frame, so the theorem does not cover 104. Suggested wording: "generalises the method of Theorem 104".
8. **179 does not mention 186.** Add one line saying that class 33817100271 is also settled by Theorem 186 (rule `DeterminedSchemes.present`).
9. **Header and index consistency.** 152 has no "Range of p" or "First needed" in its header line; give a range, for example "not about p". 152 and 156 are "any p" in the index but "not about p" in 156's file and for the sibling lemmas. 164 is "p = 1/2" in the index but "as Lemma 100" in the file.
10. (To check, outside the strict scope.) seven-point-classes.tsv has no TIE (or BESPOKE) column. Presumably TIE is 0 at seven points (111's remark: no random seven- or eight-point frame satisfied its hypotheses), but the header does not say so.

Note for the caller: in the usage map, `usedin` includes regex false positives, for example 184–187 → 194, and 103 → 100 (100 is earlier and is a lemma cited by 103, not the reverse). The USED BY lists above are taken from the statement texts.
# Section D: Patterns among the axioms, Counting and constructing axiom frames, The logic

Scope (from the index, thesis/statements/README.md): Patterns 99–102, 167–170, 202; Counting 172, 174–177, 181–183, 188, 189, 193–201; Logic 95–98, 171, 173, 203–205, 216, 218, 225, 237. (178–180 are in the seven-point section; 206, 207–215, 217, 219–224, 226–236, 238 in the depth-three section; I cite them only where they bear on scope.)

"USED BY" lists genuine dependencies (statement or proof leans on it), not mentions; usage.json "usedin" over-approximates (e.g. 99 is not used by 171, only its old route; 172 is mostly a contrast in 175/181/189/193–195).

## Per statement

### Patterns among the axioms

- **99 Thm, frames without a sink are absent.** ROLE foundation (the absence tool behind every "simple ⇒ axiom" argument; corollary: sink-free axiom frames have a strongly connected absent graph). USED BY 102, 167 (corollary), 168, 169, 172, 175(a) (hence 181–200, 216, 225, 237 via simplicity), 196. FLAGS none; stronger form is 102 (said in its remark).
- **100 Lemma, joins of present frames.** ROLE classifier rule (JOIN) + partial proof of the join conjecture (axiom-patterns §2). USED BY 101, 103, 164, 165, 192; CentralFrames JOIN. FLAGS sits in "Patterns" though it is a presence rule; fine but the overview should place it with the join conjecture, not with axiom counting.
- **101 Lemma+Thm, three joins are present.** ROLE classifier rule (JOIN, three six-point classes). USED BY classifier; 192 extends. FLAGS one number carries two statements ("Lemma 101 and Theorem 101"), against the index's own rule "one number, one statement".
- **102 Thm, initial components of the absent graph.** ROLE foundation (strengthens 99; explains most of the converse observation). USED BY 167 (special case of collapsing), 170 (quotient test), Converses.java. FLAGS none.
- **167 Prop, images are quotients by congruences.** ROLE foundation for everything on axiom frames (simple/rigid, counting, 216/225). USED BY 168–170, 172, 174–177, 181–183, 188, 189, 194, 195, 197–199, 202, 208, 210, 216, 217, 225. FLAGS none.
- **168 Thm, Z_k minimal absent (all arrows but a cycle).** ROLE step (for 171: Z_k is an axiom frame whose proper images are complete) + side result (an independent axiom at every size, every p). USED BY 171, 171d, 173 (definition), 97 (added remark), note ml-as-not-finitely-axiomatisable.tex. FLAGS its absence proof goes through 99/3/7/27; 171 now takes absence from 173 instead (duplicate by design; fine).
- **169 Prop, absent frame with only anchor quotients is minimal.** ROLE side result (a scheme covering 84% of five-point axioms). USED BY none (172 remark shows the route to a lower bound through it fails). FLAGS none.
- **170 Prop, minimality relative to a set of absence theorems.** ROLE side result (methodology, counts). USED BY none. FLAGS none.
- **202 Prop, attaching a sink that sees only itself.** ROLE side result (closes the approach of HISTORY step 140 towards non-simple axiom frames with o(k) fixed arrows). USED BY none. FLAGS indexed under "Patterns" but belongs to the counting thread (non-simple axiom frames, 197/198); refers to "step 140 of the history" rather than to a statement.

### Counting and constructing axiom frames

- **172 Thm, almost no frame is an axiom frame.** ROLE end result (upper bound: share of axiom frames → 0) and foundation for 196 (Steps 0–1 reused as Lemma S). USED BY 196; 199 (upper bound on N_k cited). FLAGS remark "whether the number … is at least 2^{k(k-1)}/k!": the added note cites Theorem 194 and "share at least 2^{-k log log k - O(k)}" as the answer; current is 199 (share ≥ 3^{-k-o(k)}, log N_k ≥ k²−k log k−0.143k−o(k)).
- **174 Thm, Z_k with loops removed: ≥ 2^k/k axiom classes.** ROLE superseded (count, by 175 → … → 199); still the first family of rigid non-simple axiom frames (cited in 197). USED BY none. FLAGS none.
- **175 Thm, one-point extensions; simple ⇒ axiom; 2^{k²/2−O(k log k)} classes.** ROLE foundation (definitions simple/rigid, (a) simple ⇒ axiom frame, (b) extension keeps simplicity, family T_k); its count is superseded (181 → … → 199). USED BY 176, 181(a), 182, 189(a), 197, 199, 216 (F* ∈ T_4, G_N), 225(b), 237 (via 225). FLAGS none.
- **176 Thm, axiom frames with complete lone-central images have axiom one-point extensions.** ROLE side result (one-point extension question). USED BY none (OnePointExtensions.java). FLAGS none.
- **177 Prop, frame 29951 has no axiom one-point extension (p = 1/2).** ROLE side result (computer-assisted). USED BY none; motivates 178–180, 182, 183. FLAGS none.
- **181 Thm, gadget + random block; 2^{k²−O(k log k)} classes.** ROLE superseded (by 189 → 193 → 194 → 195 → 199) but its frame F_m (part (a)) and the family W(F,n) are reused. USED BY 182 (F_m and the mechanism), 189/193/194 (the family W(F,n)). FLAGS remark "The second-order term … Added later" points to 194, not to the current 199. thesis/statements/README.md "Start here" still advertises 181 as the headline count.
- **182 Thm, every frame inside a simple frame of every size from k+O(log k).** ROLE end result (axioms are not described by forbidden parts). USED BY none genuinely (188, 194, 216 refer to it). FLAGS none.
- **183 Prop, the three exceptions have simple two-point extensions.** ROLE side result. USED BY none. FLAGS none.
- **188 Prop, twins need log₂t extra points.** ROLE side result (182's O(log k) is of the right order). USED BY none. FLAGS none.
- **189 Thm, gadget of 2log₂k+33 points; fails below log₂k.** ROLE superseded as a count (→ 193 → 194 → 195 → 199) but a step: the gadget F*_m (a) and the regime-1 congruence count of (b) are used by 193, 194(b), 195(b) and 199(c). Part (c) (failure below log k) remains a side result. USED BY 193, 194, 195, 199, 201. FLAGS added note in remark "The gap" points to 193/194 only; the sentence "second-order term between −3k log k and −k log k" is stale.
- **193 Thm, gadget of log₂k+14 points; k²−2k log k.** ROLE superseded (by 194), part (a) used by 194. USED BY 194, 195. FLAGS none (marks itself superseded).
- **194 Thm, special points that miss a cell; k²−k log k−O(k log log k).** ROLE superseded (by 195, then 199) and step (framework of special points reused in 195, comparison in 199). USED BY 195. FLAGS remark "What is still open" has no pointer to 199 (195 has one); fine as history.
- **195 Thm, two layers; k²−k log k−7k; share ≥ 2^{-7.82k}.** ROLE superseded by 199 (marks itself so); its count is the input of 197(c). USED BY 197(c); 196 only for motivation. FLAGS none in file; but README §2, logic.md q6 and REVIEW "the number of axioms" still list 195 next to 199 (README and logic.md label it "before"; REVIEW's heading lists 195 among what to check).
- **196 Thm, share ≤ exp(−k^{1−δ}).** ROLE end result (current upper bound on the share; sharpens 172). USED BY none. FLAGS remark "What is proved": "−ln α_k lies between k^{1−δ} and 5.43k" — the 5.43k comes from 195's 2^{-7.82k}; by 199 it is (ln 3+o(1))k ≈ 1.10k. README §2 says 196 was "checked by two AI referee sessions"; the index column says 1 (the first check was of an earlier version).
- **197 Thm, one more arrow in a simple frame; 2^{k²−9.82k} non-simple axiom frames.** ROLE part (a) step (used by 200); count (c) superseded by 200 (marked). USED BY 200. FLAGS remark "What is settled": "the simple ones at least 2^{k²−7.82k} and at most k2^{k²−k}" is stale (198/199: 2^{k²−k log₂3+O(k/log k)}).
- **198 Prop, ≤ 2^{k²−1.415k} simple frames; congruences after one arrow.** ROLE (b) superseded by 199(b) (marked); (c) side result cited in 200's remarks. USED BY none genuinely. FLAGS remark "What (b) improves": "1.415 ≤ c ≤ 7.82" stale but followed by an "Added later" pointer; OK.
- **199 Thm, simple frames are a share 3^{-k} up to 2^{o(k)}; share of axiom frames ≥ 3^{-k−o(k)}; log N_k ≥ k²−k log k−0.143k−o(k).** ROLE end result (current lower bound on N_k and on the share; exact exponent of the simple frames). USED BY 200, 201. FLAGS none.
- **200 Thm, ≥ 2^{k²−(log 3+1)k−o(k)} non-simple axiom frames.** ROLE end result (non-simple axiom frames; supersedes 197(c)). USED BY 201. FLAGS none.
- **201 Lemma, explicit near-kernel bound; 199, 200 for k ≥ 2^38.** ROLE step (makes 199(c), 200 effective). USED BY 199, 200. FLAGS index range "every p" vs file "the lemma is about p = 1/2 arrows of the construction, the consequences for every p" — not wrong, but the index could say "not about p (construction); consequences every p".

### The logic

- **95 Prop, finite frames of ML^as with a central point = not absent.** ROLE foundation (fact (i)–(iii); 2-step completeness repair). USED BY 96, 97, 98, 171, 203, 205, 216, 217, 237 (via 203), 218 (via 203). FLAGS none; consistent with the corrected 203/218 (its remark already says the disjoint union of two reflexive points validates ML^as and is "absent").
- **96 Prop, several almost sure logics (ML^as_A, ML^d).** ROLE foundation (normality; definitions of ML^d, ML^as_A) + side result (ML^as ⊊ ML^d at p = 1/2 via oscillating frames). USED BY 97, 171(c), 203(b), 204(b), 205(a), 209, 213, 228–235 (ML^d). FLAGS none.
- **97 Cor, the axiomatisation L by absent frames is not finitely axiomatisable.** ROLE superseded (main claim by 171/171d; "if the conjecture holds" now vacuous since 216/237); its first remark (χ_{F₂} ∈ K ⊕ χ_{F₁} for F₂ ↠ F₁) and second remark (decidable sublogic via Theorem 88) are still cited (logic.md §3). USED BY 171 (171d contains it), 203 (L = L_𝔄). FLAGS remark "Superseded … The next remark is kept for its discussion of (B), which is still open" — (B) (bounded-image property) is answered negatively by 216 at p = 1/2 (logic.md q2 says so; 216 remark says so). Proof cites only Goranko–Kapron 2003 for ML^r ⊆ ML^as although the range is every p (203 cites logic.md §0 for that).
- **98 Prop, Π⁰₃, reductions, axiomatisability vs decidability.** ROLE side result. USED BY none. FLAGS (c) marked vacuous by 171 (added note); (d) has a false hypothesis since 216 (p = 1/2) and 237 (every p) but no note says so.
- **171 Thm, ML^as not finitely axiomatisable (Conjecture 4.8).** ROLE end result (Conjecture 4.8 headline). USED BY none; LaTeX note ml-as-not-finitely-axiomatisable.tex. Rests on 168, 173, 85(a), 95, 96. FLAGS (1) remark "Property (B) itself remains open … A counterexample to (B) would refute Conjecture 4.5" — stale: 216 is that counterexample. (2) remark "Prior work": "frames that validate ML^r … finite ones must have a central point" — after the correction of 203/218 they are disjoint unions of frames with a central point (the argument is unaffected: take a component). Same parenthesis in note/ml-as-not-finitely-axiomatisable.tex line 52. (3) Corollary 171d uses "L" for a generic logic, clashing with the fixed L of 203/216/225.
- **173 Thm, Z_k absent by a direct first moment.** ROLE step (for 171; independent route to 168's absence half). USED BY 171 (usage.json misses this: 171's remark "What it rests on" names it), the LaTeX note on 171. FLAGS indexed under "The logic" though it is a pure absence theorem; fine for a reader since its only purpose is 171.
- **203 Prop, L ⊆ ML^as ⊆ Λ; Jankov lemma; what Conjecture 4.5 says.** ROLE foundation (defines L, Λ, 𝒞, 𝒞_na; Jankov lemma (a)) + end result (the interval L..Λ). USED BY 205, 216, 218, 225, 237 (notation, L_p), 207, 230, 231, 238; notes conjecture-4-5-fails.tex and characteristic-formulae-at-depth-three.tex. FLAGS remark "The bounded-image property of (e) is question 2 of logic.md; it holds up to adding arrows" — should add that it fails at p = 1/2 (216) and every p (237).
- **204 Prop, first-order definable formulae: ML^as = ML^r, every p.** ROLE side result (mostly known, Goranko 2020 Prop 4.1). USED BY none. FLAGS none.
- **205 Prop, depth 2: ML^r = L = ML^as = Λ; κ at depth 3; every χ_F interderivable with depth 3.** ROLE end result (depth-2 fragment) and foundation (κ for 206, 209, 215, 217, 225). USED BY 206, 209, 213, 215, 217, 218 (A_{d,m} empty for d ≤ 2), 225. FLAGS remark "What (a) says and does not say": "(a) does not give a zero-one law at depth 2: … (a) does not say that its probability tends to 0" contradicts 213's remark, logic.md §5 bullet "Conjecture 4.5 itself" and §7, and README §2, which all derive the depth-2 zero-one law from 205(a) (refuted on a frame of 𝒞 ⇒ refuted on a present anchor frame ⇒ P_n → 0; ML^r is the logic of 𝒞). The 205 sentence is the stale one.
- **216 Thm, "not τ*" not derivable; Conjecture 4.5 fails at p = 1/2.** ROLE end result (Conjecture 4.5 headline; historically first) — but the note is now built on 217, and 225/237 generalise it. (a)–(c) every p, (d) p = 1/2 via 215(b) (or 217). USED BY 217 (same argument), 225 (generalises), 237; note conjecture-4-5-fails.tex (first version). FLAGS none in file (has pointers to 217 and 237).
- **218 Prop, the finite frame property type by type.** ROLE foundation (reduction of ML^as = Λ to types; organises the whole depth-three programme). USED BY 220, 222, 224, 225, 229, 230, 234, 238. FLAGS remark "What is known" lists only τ*, τ† as types in 𝒜 with p_n → 0 and t, T₂–T₄ in 𝒩; now 11,074 non-kernel never-realised types (225(e)) and many realised ones (223, 224, 226, 227, …): add a pointer to logic.md §7. No mention of 237.
- **225 Thm, at depth 3 / one variable L = ML^r ⊕ κ.** ROLE end result (Conjecture 4.5 thread: L is tiny at depth 3; every never-realised non-kernel type is an axiom of ML^as outside L). USED BY 228, 232, 236, 237; note characteristic-formulae-at-depth-three.tex. FLAGS remark "Every p": "Part (e) is for p = 1/2 through its use of Theorems 215, 220 and 221" — 237 now gives the 8,192 types of 221/236 for every p; no pointer to 237 anywhere in 225.
- **237 Thm, three large blocks for every p; analogue of Conjecture 4.5 fails for every p.** ROLE end result (current, strongest form of the Conjecture 4.5 refutation; one AI check). USED BY none. FLAGS not mentioned in 203, 218, 225 or the two notes on Conjecture 4.5 (conjecture-4-5-fails.tex says the in-ML^as part "is proved here for the uniform distribution"; characteristic-formulae-at-depth-three.tex says "For the uniform distribution … none of 5,825 3-types").

## Consistency of the logic side

- **Definitions of L, Λ, 𝒞.** 97 (L_𝔄), 203, 205, 216, 218, 225, 237 (L_p) agree: L = ML^r ⊕ {χ_F : F ∈ 𝒞 absent}; Λ = logic of 𝒞_na. 203's remark adds that Λ is also the logic of all finite frames of ML^as; logic.md §5 says the same. Consistent.
- **Finite frames of ML^r.** Corrected in 203 (remark) and 218(b) and logic.md line 89: disjoint unions of frames of 𝒞; "ML^r is the logic of 𝒞" (used in 218(b), 225 proof line 45, the characteristic-formulae note) is right. Stale only in 171 remark "Prior work" and note/ml-as-not-finitely-axiomatisable.tex line 52 ("finite ones must have a central point").
- **General p.** 95, 96(a,b), 97, 168, 171, 173, 203, 204, 205, 216(a–c), 218, 225(a–d), 237 are for every p; 96(c,d), 177, 216(d), 225(e) are for p = 1/2. "ML^r ⊆ ML^as for every p" is cited from logic.md §0 in 203 and 218, but 97 cites only Goranko–Kapron. The index ranges match the files (checked for all in-scope rows).
- **Bounded-image property (B).** Answered "no" by 216 (logic.md q2, 216 remark) but called open in 97 and 171, and not updated in 203's remark.
- **Zero-one law at depth 2.** 205's own remark disagrees with 213, logic.md and README (see 205).
- **logic.md §5 "What is not touched".** The bullet "Formulae other than the χ_F … Roughly, the conjecture says that this does not happen" and the closing sentence "Otherwise we have no result on either half" of the bullet "Conjecture 4.5 itself" are stale: 216/217/225/237 settle the first half.
- **logic.md §7 q9** is marked "Answered at depth 3 with one variable by Theorem 225", but the question as written ("Do the axioms ¬τ̂ reduce, over ML^r, to a small family? Is there a description of the types with p_n → 0 that does not mention probability?") is not what 225 answers (225 says which ¬τ̂ lie in L). Either the question or the marker is off.

## Threads

1. **Conjecture 4.8 (ML^as not finitely axiomatisable).** 95 → 96 → 97 (conditional; historical, cite in passing) → 168 (Z_k axiom frames) + 173 (Z_k absent, direct) + 85(a) → **171 (current)**. 98(c) becomes vacuous. Note: ml-as-not-finitely-axiomatisable.tex.
2. **Position of ML^as / Conjecture 4.5.** 95 → **203** (interval L..Λ, Jankov lemma; foundation) → **205** (depth 2: all agree; κ) → 175 (simple frames) + 167 → 215 → 216 (first refutation, p = 1/2; historical but clear) → 217 (robust witness; the note's basis; depth-three section) → **225** (L = ML^r ⊕ κ at depth 3, one variable) → **237 (current: fails for every p)**. 204 is a side result. Notes: conjecture-4-5-fails.tex (217), characteristic-formulae-at-depth-three.tex (225).
3. **Finite frame property ML^as = Λ.** 203(d) → **218 (reduction to types; current framing)** → depth-three programme (219–236, 238; other section). Open.
4. **Several almost sure logics.** 96 → (205 zero-one law at depth 2) → 209/213/214 and 228–235 (depth-three section). 96 current for the definitions.
5. **Upper bound: almost no frame is an axiom frame.** 99 + 167 → 172 → **196 (current rate exp(−k^{1−δ}))**. 202 closes a side route.
6. **Lower bound on N_k and on the share.** 167, 99 → 175 (simple ⇒ axiom; foundation) → 174, 175 counts → 181 → 189 → 193 → 194 → 195 (historical; cite in passing, except 189's gadget and regime-1 count, which 199 uses) → 198 (upper bound on simple frames) → **199 (current: simple frames 3^{-k+o(k)}, share ≥ 3^{-k-o(k)}, log N_k ≥ k²−k log k−0.143k−o(k))** + **201** (effective for k ≥ 2^38).
7. **Non-simple axiom frames.** 174 (rigid, 2^k/k) → 197 (a) step, (c) historical → 198(c) → **200 (current)**; 202 side. Open which kind dominates.
8. **Extensions / where axiom frames live.** 175(b,c) → 176 → 177 (+178–180) → 183 → **182 (current: every frame inside simple frames from k+O(log k))** → 188 (optimality of O(log k)).
9. **Structure of the absent frames (patterns).** 99 → **102**; joins: 100, 101 (classifier), conjecture open; 167 (congruences, foundation), 168, 169, 170 (side).

## Issues (actionable)

1. thesis/statements/205-depth-two.md, remark "What (a) says and does not say": delete or reverse "(a) does not give a zero-one law at depth 2: a formula of depth 2 outside $ML^r$ is not almost surely valid, but (a) does not say that its probability tends to $0$." It does: such a formula is refuted on a frame of 𝒞 (ML^r is the logic of 𝒞), hence on a present anchor frame, so P_n → 0 (as 213's remark and logic.md say).
2. thesis/statements/097-not-finitely-axiomatisable.md, remark "Superseded": "The next remark is kept for its discussion of (B), which is still open." → (B) fails at p = 1/2 by Theorem 216 (and for every p by 237).
3. thesis/statements/171-not-finitely-axiomatisable-unconditionally.md, remark "Property (B) itself remains open but is no longer needed … A counterexample to (B) would refute Conjecture 4.5, which implies (B)." → (B) fails (216, 237).
4. thesis/statements/203-between-two-logics.md, remark "The bounded-image property of (e) is question 2 of logic.md; it holds up to adding arrows (Proposition 171e)." → add "and fails at p = 1/2 (Theorem 216) and for every p (Theorem 237)".
5. thesis/statements/171-…md, remark "Prior work": "(finite ones must have a central point)" and note/ml-as-not-finitely-axiomatisable.tex line 52 "(finite ones must have a central point)" → "finite ones are disjoint unions of frames with a central point".
6. thesis/statements/098-complexity.md: add a note that the hypothesis of (d) (Conjecture 4.5) is false at p = 1/2 (216) and every p (237), as was done for (c).
7. thesis/statements/097-…md proof: cite logic.md §0 (or 203(b)) for ML^r ⊆ ML^as at every p, not only Goranko–Kapron 2003.
8. thesis/statements/196-…md, remark "What is proved and what is not": "between $k^{1-\delta}$ … and $5.43k$" → "and $(\ln3+o(1))k$ (Theorem 199)".
9. thesis/statements/172-…md, remark (list item "whether the number of all axiom classes …"): the added note cites Theorem 194 and "share at least 2^{-k log log k-O(k)}"; point to Theorem 199 (share ≥ 3^{-k-o(k)}). Similarly, the "Added later" pointers in 181 (remark "The second-order term") and 189 (remark beginning "*Added later*") stop at 194; add 199.
10. thesis/statements/197-…md, remark "What is settled and what is not": "the simple ones at least $2^{k^2-7.82k}$ and at most $k2^{k^2-k}$ (Theorem 195)" → $2^{k^2-k\log_23+O(k/\log k)}$ (Theorem 199).
11. thesis/statements/225-…md, remark "Every $p$": add that Theorem 237 gives the 8,192 types of Theorems 221 and 236 for every p, so (e) holds for them at every p.
12. thesis/statements/218-…md, remark "What is known": replace the list (τ*, τ†; t, T₂–T₄) by a pointer to logic.md §7 (11,076 never realised, …) or extend it; mention 237.
13. note/characteristic-formulae-at-depth-three.tex line 65: "none of $5{,}825$ $3$-types" is stale (now 11,074 non-kernel types at p = 1/2, of which the 8,192 of Theorems 221/236 for every p by 237). note/conjecture-4-5-fails.tex line 73 ("proved here for the uniform distribution") could mention that the analogue holds for every p (237) and that 217's bound itself works for p > 0.445 (237, remark).
14. thesis/logic.md §5: the bullet "Formulae other than the $\chi_{\mathcal F}$ … Roughly, the conjecture says that this does not happen." and the end of the bullet "Conjecture 4.5 itself": "Otherwise we have no result on either half." are stale after 216/225/237.
15. thesis/logic.md §7 question 9: the "Answered … by Theorem 225" marker does not match the question (reduction of the ¬τ̂ to a small family; a probability-free description of the types with p_n → 0). Split the question or narrow the marker to "which ¬τ̂ lie in L".
16. thesis/logic.md §6 question 6: "It does tend to $0$ (Theorem 172), so $\log_2N_k\le k^2-k\log_2k+O(k)$" — the upper bound comes from counting all classes, not from 172; reword "and $\log_2N_k\le\dots$ by counting all classes".
17. thesis/statements/README.md "Start here", Axiom frames: "[Theorem 181] ($2^{k^2-O(k\log k)}$ axiom classes)" → Theorem 199 (current), optionally with 196 for the upper rate.
18. README.md §2 (long paragraph): Theorem 196 "checked by two AI referee sessions" vs index "AI checks" 1; align (the first check was of a previous version).
19. REVIEW.md, "Also: the number of axioms (Theorems 172, 195, 196, 197, 199, 200, …)": 195 and 197 are superseded as results; what a checker must read of them is 189(b) regime 1 (used by 199) and 197(a) (used by 200). Say so.
20. Minor naming: statement 101 is two statements ("Lemma 101 and Theorem 101") against the global-numbering rule; Corollary 171d uses "L" as a generic logic, clashing with the fixed L of 203. CLAUDE.md says the numbering runs "1 to 236" (it now runs to 238).
21. Placement (for the overview, not necessarily to fix): 202 belongs to the counting thread (non-simple axiom frames); 100/101 are classifier presence rules filed under patterns; 173 is a pure absence theorem filed under logic; 217, a pillar of the Conjecture 4.5 thread and the basis of the note, is filed under depth-three types.
# Section E: Types of depth 3 with one variable (206–215, 217, 219–224, 226–236, 238)

Current table (logic.md §7, asserted in `thesis/scripts/depth3_table.py`): 11,076 never / 34,926 not absent / 19,759 unclassified. All statements are at p = 1/2 unless noted. "Table" below means a genuine input to `depth3_table.py`, either directly or through `depth-three-known-types.txt`.

Caveat on usage.json: the doc counts for 215 and 221 are inflated by the four-point **frame codes** 215 and 221 (e.g. four-point-frames.md "215" ×12 and "221" ×5 are frames, not statements). Discount them.

## Per statement

- **206 Prop, one variable at depth 3 (global formulae: κ is the only new axiom; test case t).** ROLE: foundation (1-, 2-, 3-types, profiles; (a)–(c) every p). Item (d), the observation about t, is superseded by 207/208. USED BY: 207, 208, 215 (answers its remark), the type notation of 219. FLAGS: remark "What (d) shows" ends "So the test case is undecided: either …". It is decided by 208 and has no "added later" pointer (the next bullet has one).
- **207 Thm, random frames realise t.** ROLE: end result (K_5 thread) and the source of the second-moment method over an independent set with a distinguished point. USED BY: 208, 210, 211, 213, 222, 223 (method), table (t is a known type). FLAGS: remark "What is proved…": "That now depends only on whether some finite frame … realises t. Such a frame must have at least seven points". This is answered by 208(c) and has no pointer.
- **208 Thm, F_t present; five seven-point classes; t on a present frame.** ROLE: end result (K_5 thread; decides 206(d)). Also a classifier rule. USED BY: rule `IndependentSetFrames.imageOfFt` (MOMENT, 5 seven-point classes); 210 (generalises it); 212 and 214 (analogues); `depth-three-known-types.txt` (F_t), hence the table. FLAGS: (1) remark "What (c) decides": "The other seven types, and the finite frame property … are open". The seven other K_5 types were all settled by 209–214, so this is stale. (2) "3,490 open classes are left" is a snapshot; the current figure is 3,414. Acceptable as history, but it reads as current.
- **209 Thm, T_2 critical: not realised outside a set of density 0.** ROLE: end result (K_5; ML^d axiom). It is the prototype of the critical first moment that 220, 228 and 232 generalise. USED BY: 213, 214 (corollary on frames), 215 (estimate (c)), 220, 228, 232 (set W); rule `CriticalTypes.realisesT2` (ALMOST_ABSENT, 1 seven-point class). FLAGS: remark "For Proposition 206": "T_2 is the type on which this now hangs". This is stale: 213 settles T_2 and 215/217 give other axioms. The "What is not shown" bullet is correctly marked as settled.
- **210 Thm, sixteen frames like F_t; 75 seven-point classes.** ROLE: side result for the classifier, a generalisation of 208. USED BY: rule `IndependentSetFrames.imageOfVariant` (MOMENT, 75 classes); `depth-three-known-types.txt`; 219(d). FLAGS: "3,415 open classes are left" is a snapshot (now 3,414).
- **211 Thm, random frames realise T_3, T_4.** ROLE: end result (K_5). USED BY: 212; the consistency check of 226 (T_4). FLAGS: none.
- **212 Thm, F_x (56 points) not absent, realises T_3, T_4.** ROLE: end result (K_5 frames). USED BY: table (T_3, T_4 not absent). FLAGS: "whether F_x is present" is still open. Correct.
- **213 Thm, T_2 realised at the critical sizes; no limiting probability.** ROLE: end result (first failure of convergence at depth 3 with one variable). USED BY: 214, 229 and 235 (method). FLAGS: none.
- **214 Thm, F_2 (16 points) realises T_2 and oscillates.** ROLE: end result (K_5 frames). USED BY: table (T_2 not absent); the model for the frames of 230/238. FLAGS: none. The open question about the seven-point T_2 class (ALMOST_ABSENT) is still open.
- **215 Thm, τ* never realised (large deviation, exponent −0.11s).** ROLE: end result. It is still the **only** proof that τ* is never realised: τ* has no e_0, so 236/237 do not cover it, and it is critical for 220. It is **superseded as the witness for Conjecture 4.5** by 217 (elementary bound), by 220+225, and for every p by 237. USED BY: 216(d) (alternatively 217), table (τ*), 225 (example). FLAGS: (1) remark "Other types": "the rest are not examined; depth-three-types.md has the table and a prediction" is stale, since the whole type programme 220–238 followed. (2) "and presumably infinitely many" axioms: 216 shows infinitely many. (3) README and REVIEW still present the refutation as resting on 215 plus 217. This is fine, but an overview should name 217/237 as current and 215 as historical for that purpose.
- **217 Thm, τ† never realised, short proof; frames R_k.** ROLE: end result. It is the current elementary witness of the failure of Conjecture 4.5 and is used by note/conjecture-4-5-fails.tex. Mathematically it is subsumed: 220 gives τ† a better rate, n^{-0.807} against n^{-0.585} (in the table τ† is counted under 220), and 237(a) covers τ† for every p. USED BY: 216 (alternative basis), the note, and 220 (which generalises it). FLAGS: no forward pointer to 237. Its own range "(b), (e) p = 1/2" is right for its proof, but by 237 the conclusion holds for every p (217's own bound only for p > 0.445, per the 237 remark). Add an "Added later" note.
- **219 Prop, the 131,520 3-types realised with a central point.** ROLE: foundation (criterion (b), the count (c), normal forms; every p). USED BY: 220, 221, 225, 237; the enumeration in all scripts (`enumerate_types`), hence the table. FLAGS: (d) "The other types are not classified" is stale, and its count of 1,016 is historical. There is a correction note pointing to logic.md, which is acceptable.
- **220 Thm, general first-moment criterion; 3,840 never.** ROLE: foundation for the type programme (the upper bound at scale log n). It also defines open/critical, which later theorems quote. USED BY: 221, 225, 236, 222 and 228 (which "open" types to attack), table (3,840 never). FLAGS: (d) "509 such normal forms" (known not absent) is a snapshot; it is now 758. Minor.
- **221 Thm, three large blocks; 1,984 more never.** ROLE: **subsumed**. All 2,048 types it covers are among the 8,192 of 236 (same proof, one extra point), and 237(a) covers them for every p. It is kept as the historical step and as the attribution of the 1,984 in the table (the table checks `covered` before `covered236`). USED BY: 236, 237, table. FLAGS: the index row and the table present it as current with "p = 1/2". Mark it as a special case of 236 and as extended to every p by 237. Its "Hypothesis (ii) relaxed" check note is consistent with 236's counts (2,048 = 1,984 + 64 also never by 220).
- **222 Thm, the smallest open type t0 is realised; frame F_0.** ROLE: historical step. It is a special case of 223 (223 states "the instance of Theorem 222") and of 224 (an 11/15-point frame for every θ in (2, 5.36) minus {4}, against F_0's θ in (4, 5.36)). USED BY: 223, 224, 227 (configuration), 228 (τ_2 = t0 plus one successor). FLAGS: remark "Whether this extends to the other open types is the next question" is answered by 223/224/226/227. The eight open seven-point classes realising t0 "stay open". Not stale, but now testable against the smaller 224 frames for t0 (a possible follow-up, not an error). Naming clash: "the smallest open type" means t0 here and τ_1 in 227.
- **223 Thm, realisation criterion (independent set, G, witnesses); 12,227 types.** ROLE: end result, realisation criterion 1. USED BY: 224, 226, 227, 236 (consistency check), table (12,083). FLAGS: the remark on finite frames is correctly marked "Superseded by 224". "Other p: not worked out."
- **224 Thm, frames F_{Σ,θ} for 223.** ROLE: end result (the frames half of 223). USED BY: 226(b) (frames adapted), 227(c), 230 (sorting the bulk), table. FLAGS: remark "What it says for the finite frame property": "47,086 remain … 47,090 normal forms are unclassified". This is a stale snapshot written as current.
- **226 Thm, near-dominating set; 32,816 types, at all sizes, with frames.** ROLE: end result, realisation criterion 2 (largest contributor: 20,918). USED BY: table, 227, 236 (consistency). FLAGS: remark: "The table … **now reads** 5,827 never, 33,762 …, 26,172 unclassified" is stale. It should say "then read" or point to logic.md.
- **227 Thm, colouring the points S misses; 12,849 types (1,156 new).** ROLE: end result, realisation criterion 3. Per depth-three-types.md it is also the seed of the pattern (A) programme. USED BY: table, 236 (consistency), 238 (its baseline "unclassified after Theorem 227"). FLAGS: remark "now reads 5,827 / 34,918 / 25,016" is stale. Index and title say "the smallest open type" (τ_1), which clashes with 222's t0.
- **228 Thm, τ_2, τ_2', τ_2'': bounded first moment; in ML^d.** ROLE: step (the upper bound for the bounded/critical types). USED BY: 229, 230, 231 (corollary: not present), 232 (method, e''), 235, 236 (corollary pattern). FLAGS: "What is not shown: whether p_n(τ) → 0 also inside W" is answered by 229 (τ_2) and 231 (siblings): limsup ≥ 0.0725. There is no forward link (the file never cites 229–231).
- **229 Thm, τ_2 realised with probability ≥ 0.0725 in the window.** ROLE: end result (ML^d \ ML^as; a formula bounded away from both 0 and 1). USED BY: 230, 231, 233, 235, 238 (its second moment). FLAGS: (1) remark "The siblings": "The same proof should give the same lower bound, but it is not written out" is answered by 231(a), with no pointer. (2) Corollary (b), "If every finite frame that realises τ_2 is absent, the FFP fails", is answered by 230, with no pointer (the file never cites 230).
- **230 Thm, frames F_σ (1,026 points) for τ_2.** ROLE: end result (frames). USED BY: 231, 234, 238 (construction), table. FLAGS: none.
- **231 Thm, siblings of τ_2: realisation and frames H_σ.** ROLE: end result. USED BY: 234 (K-classes), 238, table. FLAGS: none.
- **232 Thm, υ_1 never; υ_2, υ_3 in ML^d.** ROLE: υ_1 is an end result (a new axiom outside L, and in the table); the parts on υ_2 and υ_3 are steps for 235/238. USED BY: 235, 238 (uses 232(d), the density-0 bound for υ_2, υ_3, to show its frames are not present), table (υ_1). FLAGS: remark "υ_2 and υ_3": "Theorem 235 shows both … ; **frames are still missing**" is stale since 238.
- **233 Thm, ψ_1, ψ_2 realised at all sizes.** ROLE: end result (realisation). USED BY: 234, table. FLAGS: none (its ψ_3 remark points to 235).
- **234 Thm, frames for ψ_1, ψ_2.** ROLE: end result (frames). USED BY: table. FLAGS: remark "The table": "now 5,828 never, 34,923 not absent, 25,010 unclassified … Three are left: υ_2 and υ_3 (… whether they are in ML^as is open) and ψ_3". Stale: 235 places all three and 238 classifies them.
- **235 Thm, υ_2, υ_3, ψ_3 realised along ⌈2k2^k⌉; ψ_3 in ML^d.** ROLE: step (realisation half; 238 supplies the frames). USED BY: 238, table. FLAGS: the corollary says "None of the three types is yet known to be realised by a frame that is not absent, so they stay unclassified". The remarks "Frames … Not done here" and "only these three lack a frame" are stale since 238 and have no pointer. The **index row** also still says "frames still missing".
- **236 Thm, three large blocks for colour 0; 8,192 never (5,248 new).** ROLE: end result, the current upper bound at scale (log n)^2. It subsumes 221 and is itself the p = 1/2 case of 237(a). USED BY: 237, table (5,248). FLAGS: the corollary "never 5,828 → 11,076, unclassified 25,010 → 19,762" is historical (19,759 since 238). Acceptable as a transition, but the index row could add "every p: Theorem 237".
- **238 Thm, frames for υ_2, υ_3, ψ_3; every type without g_1 classified.** ROLE: end result. It closes the thread without g_1. USED BY: table (the final figures 34,926 / 19,759). FLAGS: none internally. It is missing from CLAUDE.md, as is 237.

## Threads

1. **K_5 types and the first separations (206–217).** Reading order: 206 → 207 → 208 (→ 210, a classifier side result) → 209 → 211 → 212 → 213 → 214 → 215 → (216, 225 in another section) → 217.
   - Current: 207, 208, 211, 212, 213, 214 (each type of K_5 settled, all with frames; T_2 gives the first formula without a limiting probability); 215 for τ* only; 217 as the elementary witness for Conjecture 4.5.
   - Historical: 206(d) and the open questions in the remarks of 207, 208 and 209.
   - For the refutation of Conjecture 4.5 the current chain is 219 → 220 or 236/237 → 225 (every never-realised type but the kernel types is outside L), with 217 as the one-page proof. 215 is historical for this purpose.
2. **Programme set-up.** 219 (the enumeration; with 218 from another section), 220 (the open/critical/never split). Both foundational and current.
3. **Upper-bound criteria.**
   - 220: log n scale; current.
   - 221: historical, subsumed by 236.
   - 236: current at p = 1/2.
   - 237 (other section): current for every p.
   - Single types: 215 (τ*), 232 (υ_1).
4. **Realisation criteria with frames.**
   - 222: historical instance.
   - 223 + 224: current (12,083).
   - 226: current (20,918, at all sizes, with frames).
   - 227: current (1,156).
   - Pattern (A) is the planned continuation (depth-three-types.md, last section).
5. **Bounded/critical types without g_1.** 228 (upper bound) → 229 (realisation) → 230 (frames) → 231 (siblings) → 232 (υ_1 never; υ_2, υ_3 in ML^d) → 233 → 234 (ψ_1, ψ_2) → 235 (υ_2, υ_3, ψ_3 realised) → 238 (their frames).
   - Final state: every type without g_1 is classified; the 19,759 left all involve g_1.
   - Current end points: 229/230/231, 232(υ_1), 233/234, 235+238.
   - Steps: 228; the parts of 232 and 235 about frames.

## Issues (actionable)

1. `thesis/statements/README.md`, row 235: "…; frames still missing". Replace with "frames: Theorem 238".
2. `235-the-last-three-types-without-g1-are-realised.md`:
   - The corollary sentence "None of the three types is yet known to be realised by a frame that is not absent, so they stay unclassified for the finite frame property." needs an *Added later* pointer to 238.
   - So do the remark "Frames" ("Not done here") and the remark "What is left without g_1" ("only these three lack a frame").
3. `232-three-more-types-without-g1.md`, remark "υ_2 and υ_3": "frames are still missing" → "frames: Theorem 238".
4. `234-frames-for-the-two-types-realised-at-all-sizes.md`, remark "The table": the counts "5,828 never, 34,923 not absent, 25,010 unclassified" and "Three are left … whether they are in ML^as is open" are stale. Mark them as the state after 234 and point to 235/238.
5. Stale "now reads" tables:
   - `226-…`: "now reads 5,827 never realised, 33,762 …, and 26,172 unclassified".
   - `227-…`: "now reads 5,827 never realised, 34,918 …, and 25,016 unclassified".
   - `224-…`: "47,086 remain … 47,090 normal forms are unclassified".
   - Fix: change to "then read" or add "(current counts: logic.md, section 7)".
6. Missing forward pointers:
   - `228-…`, "What is not shown: whether p_n(τ) → 0 also inside W": add "Answered by Theorems 229 and 231: limsup ≥ 0.0725".
   - `229-…`: the remark "The siblings" ("not written out") needs a pointer to 231. Corollary (b) needs a pointer to 230.
7. `208-a-frame-that-realises-t.md`, remark "What (c) decides": "The other seven types, and the finite frame property of ML^as in general, are open". The K_5 types were settled by 209, 211–214. Also, "3,490 open classes are left" (now 3,414); in `210-…` "3,415 open classes are left" likewise. Mark as "at the time".
8. `209-a-critical-type.md`, remark "For Proposition 206": "T_2 is the type on which this now hangs". Add "(settled: Theorem 213 for T_2; Theorems 215, 217 give other axioms)".
9. `206-…`, remark "What (d) shows": "So the test case is undecided" needs a pointer to 208(c). `207-…`, remark "What is proved and what is not": "That now depends only on whether some finite frame … realises t" also needs a pointer to 208.
10. `215-…`, remark "Other types": "the rest are not examined" → point to 220–238 and logic.md §7.
11. `217-a-robust-witness.md`: add an *Added later* note that by 237(a) τ† is never realised for every p (217's own bound needs p > 0.445). The index range "(b), (e) p = 1/2" could add "every p by Theorem 237".
12. Index rows 221 and 236 (range "p = 1/2"): add "every p: Theorem 237". Row 221 should say it is subsumed by 236.
13. Index section blurb (README line 318), "…the general first-moment criterion and its sharpening, and the smallest type it leaves open", is outdated. It omits the realisation criteria 223/226/227, the frames 224, the bounded/critical types 228–235/238, and 236. Also consider cross-listing 237 here, since its part (a) is a types result.
14. "The smallest open type" names two different types: t0 (222) and τ_1 (227 title, index row 227, CLAUDE.md). Write it as "the smallest type then open (τ_1)" in 227.
15. `219-…`(d), "The other types are not classified", and `220-…`(d), "509 such normal forms", are snapshots. Optionally mark them "at the time".
16. `thesis/depth-three-types.md`:
    - Line 9, "*The current state* (after Theorems 220 to 225) … 5,827 …, 12,844 …, 47,090 unclassified", is stale. Say "the state after Theorem 225" or use the current figures.
    - The "Next." bullet of the τ_2 section ("Then the second moment … and a frame") was done by 229–231; the header mentions only 228.
17. Outside this section, but it misleads readers:
    - `CLAUDE.md` gives the depth-3 counts as 34,923 / 19,762 (now 34,926 / 19,759).
    - It says "frames are still missing, so they stay unclassified" for 235.
    - It says the numbering runs "1 to 236".
    - It does not mention Theorems 237 and 238.
18. `thesis/logic.md` §7, "What would finish depth 3": lists only 220/221 and 223/226 as tools. It omits 227 and 236, and the bounded/critical results 228–235/238. "The heuristic search … predicts realisations for 8,264 open types, of which 365 are not covered by Theorem 223" is stale (226 and 227 since).
