# Dense-matrix manuscript coverage (2026-11-28)

Manuscript: `janhubicka/3-uniform-diaries/main-dense-matrix.tex`,
commit `f58b262d047955aaba2797604c3eb4dec82fde8d`,
blob `77cd4d94826052577943e1b2abc2265dd4ac15af`.

## Evidence and meaning of the coverage labels

**Baseline B:** exact-head CI [46183952950](https://github.com/janhubicka/lean-3-uniform-diaries/actions/runs/46183952950)
for `8c909d76af10f457f0c94614d34426d584e1ff60` passed the full
DenseMatrix build, 375-file source integrity scan, three regressions,
1,016 named axiom reports (only Classical.choice, Quot.sound and
propext), and 27 proof-term dependency roots. The principal
theorem endpoints are in B. A checked specialization or a
mathematical reduction to a checked endpoint is not the same
thing as a separate Lean theorem of the whole printed statement.

**Supplement S:** individual additional modules compiled in
CI [46185002245](https://github.com/janhubicka/lean-3-uniform-diaries/actions/runs/46185002245)
(partition count),
[46186318577](https://github.com/janhubicka/lean-3-uniform-diaries/actions/runs/46186318577)
(flip construction),
[46186624175](https://github.com/janhubicka/lean-3-uniform-diaries/actions/runs/46186624175)
(sharp split counts, executable three-leaf recursion), and
[46187033284](https://github.com/janhubicka/lean-3-uniform-diaries/actions/runs/46187033284)
(finite diary checker). The last job's integrated build failed in
CompactDiaryCodes at a concrete specialization of the padded
finite type universe. Downstream candidate enumeration was not
compiled. The next batch factors out the generic size bound.
The fresh whole-supplement axiom/dependency checks are pending.
B remains unchanged.

All Lean names below are relative to
`ThreeUniformDiaries.DenseMatrix`, or name a module in that namespace.
The earlier coverage table omitted six intermediate history
lemmas and the definitions; this table includes them. Equation
labels such as tr:pair and tr:factor are covered by the respective
history modules, not counted as separate theorem statements.

## Main text

| Manuscript label | Lean endpoint or supporting modules | Scope |
|---|---|---|
| thm:degree | actual_labelled_degree, actual_unlabelled_degree, genuineDiaryTypes_ordered_sum, ReductTransfer.universal_hypergraph_degrees | B: ordinary induced embeddings and unlabelled copies, arbitrary countable universal domain; finite presentation sum and automorphism factor |
| thm:exist | CountableSupport.exists_countable_diary, CountableSupport.exists_finite_diary | B: actual leaf reduct isomorphic to the input, not merely an embedding into a larger reduct |
| thm:allramsey | FiniteDiaryRamsey.diaries_ramsey, finite_diary_maps_iff_fullTR | B: genuine finite diary embeddings |
| thm:unavoid | countable_unavoidability, finite_unavoidability_fullTR | B: arbitrary universal leaf range |
| defn:type-respecting | ExactTR, FiniteTR, ExactTR.typeRespecting, extendFinite_strictMono | B: order, inducedness, singleton meets and full pair meets, with fixed-prefix and finite-source conventions |
| obs:tr-agreement | oneMeet_of_forward, twoMeet_of_forward, ExactTR.typeRespecting | B: agreement formulation and meet formulation |
| obs:completion | PictureCompletion.exists_strong_completion | B: the completion API required by the proof, rather than a new theorem in every general vector-tree convention |
| thm:HL | pinned lean-milliken, general HDHL/Milliken input | Upstream checked theorem; not re-proved locally |
| lem:milliken | wedge3_fixedStem; Milliken.GeneralTree.FixedStemUnconditional | B: three-coordinate common-root wedge, via upstream general-tree Milliken. The English arbitrary finite vector formulation and its fusion proof are not separately transcribed |
| thm:tr-ramsey | fullTR_Ramsey, FiniteTR | B: full singleton and pair meets; finite tuple color extension, matching prefix, nonzero colors |
| tr:exact | oneHistory_eq_iff, pairHistory_eq_iff, oneHistory_inf, pairHistory_inf, HistorySelection | B: actual history equality and meets |
| tr:maps | HistorySelection, HistoryRealization.ofWedge, HistoryRealization.pairMap | B: canonical history maps, restriction, injectivity and preservation of selected bits, for the tree representation used |
| tr:branch | HistorySelection.mappedBranchEmbedding, mappedBranch_oneMeet, mappedBranch_twoMeet | B: actual ordered induced and full meet-preserving branch map |
| tr:universal | RawPrefixCone.universalBranch_exact, universalBranch_zero, RawBranchIndex.generic_branch_exact | B: raw history cones and their simultaneous branch realization |
| cor:tr-universal | generic_exactTR, fullTR_tail_avoids, relative_TR_universality_avoiding | B: relative prefix and arbitrary finite avoidance |
| tr:converse | HistoryRealization.converse_factorization, ConversePicture | B: converse factorization on checked history pictures |
| tr:composition | HistoryRealization.wedge_composition, HistoryRealization.composition_hat | B: canonical map composition |
| defn:diary | RoleDiary, finite diary interface | B: marker roles, ordered edge shapes, full meet conditions and witnesses |
| defn:diary-embedding | ExactTR, finite_embedding_iff_fullTR, diary_embedding_of_leaf_meets | B: preservation of all types, not just leaf graph or selected auxiliary meets |
| defn:flip | PreembeddingPullback, FlipPartitions, FlipOrientations | B: actual leaf data, meet and orientation interface |
| lem:transitions | DiaryTransitions, DiaryEmbedding, FlipOrientations, RoleDiary transition lemmas | B: component proofs of the transition rules |
| lem:schedule | PartitionSchedule.roleDiary | B: actual countable edge-table schedule; finite schedule version follows by the corresponding finite construction/restriction, not separately packaged in this form |
| lem:leafdata | diary_embedding_of_leaf_meets, diary_embedding_unique, finite_embedding_iff_fullTR | B: exactness and uniqueness |
| lem:flips | FlipPartitions.sameOne, sameTwo, common_sign, exists_orientations; FlipConstruction.flip | B: forward characterization. S: countable converse construction compiled; finite version needs the usual finite restriction/completion interpretation |
| lem:support | finite_support_fullTR, CountableSupport.countable_support, support_image_eq, finite_diary_support_identity | B: finite and countable actual supports |
| cor:count | finite_diary_size_bound, support_size_bound, genuineDiaryTypes; SharpSplitCounts.finite_sharp_split_counts, finite_pair_split_bound_strong | B: finiteness. S: exact singleton count and sharper truncated binomial-minus-one pair bound compiled; updated carrier bound factored for next CI |
| rem:counting | ThreeLeafRecursion; FiniteDiaryCheck; scripts/check_three_leaf_counts.py; scripts/check_three_leaf_diaries.py | S: six numerical counts and totals kernel-computed; independent direct exhaustion agrees. Cardinal identification with genuineDiaryTypes still pending |
| lem:block | BlockLabels.blockDiary, ScheduleSignatures.schedule | B: actual block construction, with a specified order of events inside each block |
| lem:available | BlockLabels.designated_pair_available, designated_present | B: designated pair state available |
| thm:absorption | countable_flip_absorption, finite_flip_absorption | B: finite and countable endpoints. Finite endpoint uses checked local finite-to-countable completion |
| lem:envelopes | common_one_envelope, common_pair_envelope | B: actual finite common envelopes |
| lem:stabilisation | TypeStabilization.exists_stabilised | B: simultaneous full-type stabilization |
| thm:preembedding | MarkerOrientation.preembedding_of_cuts_and_zigzag, preembedding_in_universal_range | B: actual pre-embedding in universal range |
| cor:preembedding | countable_flip_absorption, preembedding_in_universal_range, finite_flip_absorption | B: composition of the checked maps; not a separate packaged wrapper |
| lem:pullback | PreembeddingPullback.is_flip, exactTR | B: countable pullback, finite support interpretation |
| cor:canonical | CanonicalPartition.canonical, leafShape_unavoidable, BigRamseyStructure.atomic_canonical | B: all finite leaf sets of fixed size and marked canonical types; restricting to copies of a given finite hypergraph |
| cor:expansion | SupportLanguage.language_finite_relations, relation_arity, base_reduct, toModelEmbedding, preserves_lift; MarkedAtomicClassification.sameType_iff_code; BigRamseyStructure.bigRamsey, expanded_ramsey | B: actual finite support-test relational model, including repeated tuple arguments and original symmetric hyperedge relation. The full marked-type language has the same types and embeddings by the printed reconstruction argument; not separately implemented as that infinite signature |
| thm:optimal-arity | OptimalArity.actual_witness_pair, candidate_locality, simultaneous_canonical, no_arity_seven_bigRamsey; ReductTransfer.exists_leaf_iso | B: arbitrary candidate relational language on universal diary leaves, finite realized type cardinalities, no bound on number of relation symbols. Ordinary transport by isomorphism gives the arbitrary universal domain version; a separately packaged transport endpoint is not present |

## Appendix and generalizations

The following are outside the integrated main-proof validation. Their
English arguments were read in the adversarial audit, but none is
certified as a new endpoint by B or the partial supplement runs.

| Label | Required validation |
|---|---|
| thm:app-ellentuck | Full vector reservoir A.1–A.4 and closedness, topological Ramsey theorem |
| lem:app-map | Complete-block anchored maps and continuity |
| lem:app-factor | Relative factorization |
| thm:app-diaries, cor:app-relative, cor:app-brs, cor:app-tr | Infinite-dimensional reductions |
| lem:app-frontier, thm:app-local | Intrinsic frontier preservation and local Borel/analytic result |
| obs:app-padding, thm:app-amalgamation-fails, cor:app-noideal | Padding and spectator counterexamples to depth-preserving amalgamation and its ideal weakening |

The higher-uniformity remark is a mathematical generalization, not
a kernel-checked theorem of this 3-uniform development. No main
theorem depends on the appendix.

## Numerical examples and editorial checks

For each of the two three-leaf hypergraphs, the recursion and direct
finite V/E/S exhaustion agree: 6,124 candidates, 94 accepted; six
order-specific counts 34, 7, 6, 7, 6, 34. The embedding number is
94 times 6 = 564. The 16 displayed non-edge diagrams were also
checked directly: they have distinct full leaf-meet signatures,
represent all 16 flip classes, and contribute 2 + 7*4 + 8*8 = 94.
These diagram and exhaustion checks are computational, not a
kernel-certified completeness proof for genuineDiaryTypes.
FiniteDiaryCheck's exact reflected finite V/E/S checker has compiled;
the compact code cardinal identification and complete enumeration
bridge are the remaining numerical proof obligations.

The current manuscript passes static checks: 100 unique labels, no
unresolved reference keys, all 15 cited bibliography keys present,
matching begin/end environments, and all 16 drawing/edge input pairs
present. This is not a TeX compilation or a rendered-page review.
See DENSE-MATRIX-ADVERSARIAL-AUDIT.md for remaining qualifications.
