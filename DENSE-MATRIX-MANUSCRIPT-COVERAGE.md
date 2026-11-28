# Dense-matrix manuscript coverage (2026-11-28)

Manuscript: `janhubicka/3-uniform-diaries/main-dense-matrix.tex`,
blob `f03855911f5bd7158f53740b21450d2838132d91`. Scope: main body,
not the infinite-dimensional appendix. All names below have prefix
`ThreeUniformDiaries.DenseMatrix.` unless stated otherwise.

Evidence: batch 45 (CI 46180341248) compiled the optimal-arity theorem,
countable and finite support/existence theorems and finite full TR
equivalence. Batch 46 (CI 46183645462) compiled ReductTransfer.
Both passed the 375-file integrity scan and the three computational
regressions. Neither run completed the whole-library axiom or
proof-dependency audit: a supplementary degree-domain adapter blocked
the umbrella build. This map does **not** declare full verification.

| Manuscript label | Main endpoints or supporting modules | Coverage |
|---|---|---|
| thm:degree | actual_labelled_degree, actual_unlabelled_degree, genuineDiaryTypes_ordered_sum, ReductTransfer.universal_hypergraph_degrees | Leaf-reduct formula compiled; final arbitrary-universal domain adapter pending |
| thm:exist | CountableSupport.exists_countable_diary, CountableSupport.exists_finite_diary | Both compiled |
| thm:allramsey | FiniteDiaryRamsey.diaries_ramsey, finite_diary_maps_iff_fullTR | Both compiled |
| thm:unavoid | countable_unavoidability, finite_unavoidability_fullTR | Both compiled |
| obs:tr-agreement | oneMeet_of_forward, twoMeet_of_forward, ExactTR.typeRespecting | Compiled |
| obs:completion | PictureCompletion.exists_strong_completion | Compiled for the tree picture API used in the new proof |
| thm:HL | pinned lean-milliken Halpern–Läuchli / Milliken library | Upstream input, not re-proved in this manuscript repository |
| lem:milliken | wedge3_fixedStem and pinned general fixed-stem Milliken | Checked specialization used by fullTR_Ramsey; not a separate transcription of the manuscript's general vector fusion proof |
| thm:tr-ramsey | fullTR_Ramsey | Compiled; actual full singleton and pair meets |
| cor:tr-universal | generic_exactTR, fullTR_tail_avoids, relative_TR_universality_avoiding | Components compiled; direct combined wrapper pending |
| lem:transitions | DiaryTransitions, DiaryEmbedding, FlipOrientations, existing RoleDiary transition lemmas | Component proofs compiled |
| lem:schedule | PartitionSchedule.roleDiary | Compiled on actual edge-table schedule |
| lem:leafdata | diary_embedding_of_leaf_meets, diary_embedding_unique, finite_embedding_iff_fullTR | Compiled |
| lem:flips | FlipPartitions.sameOne, sameTwo, common_sign; FlipPartitions.exists_orientations; PartitionSchedule.roleDiary | Forward characterization compiled; converse follows the schedule argument in the manuscript, not a separately named universal flip-construction endpoint |
| lem:support | finite_support_fullTR, CountableSupport.countable_support, support_image_eq, finite_diary_support_identity | Compiled |
| cor:count | finite_diary_size_bound, support_size_bound, genuineDiaryTypes | Finiteness and a coarse polynomial carrier bound compiled; sharper split-count estimates remain an English counting argument |
| lem:block | BlockLabels.blockDiary, ScheduleSignatures.schedule | Compiled |
| lem:available | BlockLabels.designated_pair_available, designated_present | Compiled |
| thm:absorption | countable_flip_absorption, finite_flip_absorption | Countable endpoint compiled; direct finite wrapper pending |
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
The displayed three-leaf counts 94 and 564 are checked by
`scripts/check_three_leaf_counts.py`, not by a kernel enumeration
of genuineDiaryTypes. The exact general degree formula does not use
those example counts. The sharp split-count bound, the converse flip
construction, and the independent numerical count certificate should
not be marked as separately kernel-verified on the basis of this map.

The strict integrated checks still required are:
1. `lake build DenseMatrix`.
2. All entries in `scripts/CheckDenseMatrixAxioms.lean` report only
   the three permitted foundational axioms.
3. All roots in `scripts/CheckDenseMatrixDependencies.lean` pass the
   explicit archived-module dependency exclusion.

The TeX source has not been built in this environment; local LaTeX is
installed but the source tree is not directly retrievable from GitHub.
