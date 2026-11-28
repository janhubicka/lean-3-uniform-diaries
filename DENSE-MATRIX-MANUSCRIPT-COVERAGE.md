# Dense-matrix manuscript coverage (2026-11-28)

Manuscript: `janhubicka/3-uniform-diaries/main-dense-matrix.tex`,
blob `f03855911f5bd7158f53740b21450d2838132d91`. Scope: main body,
not the infinite-dimensional appendix. All names below have prefix
`ThreeUniformDiaries.DenseMatrix.` unless stated otherwise.

Evidence: exact-head CI [46183952950](https://github.com/janhubicka/lean-3-uniform-diaries/actions/runs/46183952950)
for commit `8c909d76af10f457f0c94614d34426d584e1ff60` passed all
steps: full DenseMatrix build, 375-file integrity scan, all three
regressions, 1,016 axiom reports (only Classical.choice, Quot.sound
and propext), and all 27 proof-term dependency roots. The baseline
has all principal theorem endpoints. This coverage map distinguishes
separately named endpoints, checked specializations, and auxiliary
claims not yet individually kernel-certified. The supplement branch
adds further work without changing that green baseline.

| Manuscript label | Main endpoints or supporting modules | Coverage |
|---|---|---|
| thm:degree | actual_labelled_degree, actual_unlabelled_degree, genuineDiaryTypes_ordered_sum, ReductTransfer.universal_hypergraph_degrees | Both leaf-reduct and arbitrary-universal domain formulas verified |
| thm:exist | CountableSupport.exists_countable_diary, CountableSupport.exists_finite_diary | Both compiled |
| thm:allramsey | FiniteDiaryRamsey.diaries_ramsey, finite_diary_maps_iff_fullTR | Both compiled |
| thm:unavoid | countable_unavoidability, finite_unavoidability_fullTR | Both compiled |
| obs:tr-agreement | oneMeet_of_forward, twoMeet_of_forward, ExactTR.typeRespecting | Compiled |
| obs:completion | PictureCompletion.exists_strong_completion | Compiled for the tree picture API used in the new proof |
| thm:HL | pinned lean-milliken Halpern–Läuchli / Milliken library | Upstream input, not re-proved in this manuscript repository |
| lem:milliken | wedge3_fixedStem and pinned general fixed-stem Milliken | Checked specialization used by fullTR_Ramsey; not a separate transcription of the manuscript's general vector fusion proof |
| thm:tr-ramsey | fullTR_Ramsey | Compiled; actual full singleton and pair meets |
| cor:tr-universal | generic_exactTR, fullTR_tail_avoids, relative_TR_universality_avoiding | Combined wrapper verified |
| lem:transitions | DiaryTransitions, DiaryEmbedding, FlipOrientations, existing RoleDiary transition lemmas | Component proofs compiled |
| lem:schedule | PartitionSchedule.roleDiary | Compiled on actual edge-table schedule |
| lem:leafdata | diary_embedding_of_leaf_meets, diary_embedding_unique, finite_embedding_iff_fullTR | Compiled |
| lem:flips | FlipPartitions.sameOne, sameTwo, common_sign; FlipPartitions.exists_orientations; PartitionSchedule.roleDiary | Forward characterization verified; converse FlipConstruction.flip compiled in supplement CI 46186318577 (integrated audit pending) |
| lem:support | finite_support_fullTR, CountableSupport.countable_support, support_image_eq, finite_diary_support_identity | Compiled |
| cor:count | finite_diary_size_bound, support_size_bound, genuineDiaryTypes | Finiteness, exact singleton split count and stronger pair bound compiled in CI 46186624175; integrated supplement audit pending |
| lem:block | BlockLabels.blockDiary, ScheduleSignatures.schedule | Compiled |
| lem:available | BlockLabels.designated_pair_available, designated_present | Compiled |
| thm:absorption | countable_flip_absorption, finite_flip_absorption | Both finite and countable endpoints verified |
| lem:envelopes | common_one_envelope, common_pair_envelope | Compiled |
| lem:stabilisation | TypeStabilization.exists_stabilised | Compiled |
| thm:preembedding | MarkerOrientation.preembedding_of_cuts_and_zigzag, preembedding_in_universal_range | Compiled |
| lem:pullback | PreembeddingPullback.is_flip, exactTR | Compiled |
| cor:canonical | CanonicalPartition.canonical, leafShape_unavoidable | Compiled |
| cor:expansion | SupportLanguage.language_finite_relations, preserves_lift, BigRamseyStructure.bigRamsey, expanded_ramsey | Compiled on the universal diary leaf reduct |
| thm:optimal-arity | OptimalArity.no_arity_seven_bigRamsey | Compiled on the universal diary leaf reduct |

The upper and lower expansion statements use the leaf reduct, which is
isomorphic to an arbitrary countable ordered universal hypergraph by
the compiled existence theorem and ReductTransfer.exists_leaf_iso.
The transport of relational expansions along an isomorphism is
elementary; the lower endpoint itself is stated on the leaf subtype.
The displayed three-leaf counts 94 and 564 are checked both by
`scripts/check_three_leaf_counts.py` and the independent direct V/E/S
exhaustion `scripts/check_three_leaf_diaries.py` (6124 candidates for
each edge bit, 94 accepted). The complete executable Lean recursion compiled in CI 46186624175,
including kernel computations of all six counts and 94, 564. The
identification of that computation with genuineDiaryTypes is still
not a kernel-certified cardinal theorem. The exact general degree formula does not use
those example counts. The sharp split-count bound and converse flip construction have
compiled in the supplements. The numerical cardinal identification
and fresh integrated supplement axiom/dependency audit remain open.

All three strict integrated checks passed at the exact baseline above.
They must be rerun for additions on the supplement branch.

The TeX source has not been built in this environment; local LaTeX is
installed but the source tree is not directly retrievable from GitHub.
