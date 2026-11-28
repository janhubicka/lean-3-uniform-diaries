# Dense-matrix validation: scope and reuse audit

Manuscript: janhubicka/3-uniform-diaries, main-dense-matrix.tex
blob 1b3565241452fe1982c839ed01d4b41a40276248 (read 2026-11-28).
Legacy base: f71e3a5ddbd9c52004627dc0ce3d51b9e51455f6 (main). This branch does not modify main or the manuscript.

## CI and integrity

The old umbrella had 1,105 distinct import lines. It is retained for
historical reproducibility, but no longer a default target. Build with
`lake build DenseMatrix`. The new CI scans the actual recursive local
import closure (including reused old modules), rejects a legacy umbrella
import, checks every new file is reachable, builds the new target and
checks named transitive axioms using the existing strict allowlist.
Legacy regressions, huge axiom manifest and exploratory modules are not
run on this branch. No PR is opened at initial setup; one branch push
per substantial batch. Pins are unchanged for reproducibility.
The old successor-tree dependency is still declared for optional
legacy builds; it is not imported by the new history core.

## Reuse decisions (source audit, not new kernel verification)

* Direct reuse now: AuxTypes.lean supplies Ordered3Graph, its
  increasing induced embeddings and full SameTwoTypeBelow. Do not
  substitute the old stronger auxiliary-only equivalence for full TR.
  TwoTypeMeetLevel.lean, ExactTypeMeetLevels.lean and TypeCutTransfer.lean
  supply literal capped meet definitions and first-disagreement transfer.
  New MeetBridge connects forward agreement and inducedness to the exact
  manuscript numerical meet, not merely equality at selected cuts.
* Reuse generic extension/coding and size-first enumeration interfaces
  from GenericEnumerated3Graph, SizeFirstEnumeration and
  SizeFirstFixedPrefix after auditing branch-node assumptions.
  Old UniversalAuxBranchEmbedding works with an old constrained
  aux tree, not arbitrary raw full histories: reprove raw K_I geometry
  and reuse only extension/enumeration utilities.
* TypeTrees, TypeRepresentation and CanonicalMap use old aux-node
  successors. Do not import their coding, scalar ATR decoder,
  inherited-gap recurrence, or successor-tree-specific machinery as
  the new proof of full TR. Reuse geometric ideas (finite strong
  completion, exact meets, composition) only if abstracted from the
  old coordinate types.
* Upstream pinned lean-milliken:
  Milliken.GeneralTree.FixedStemUnconditional exports
  millikenFixedStemFiniteColouring_general and
  millikenFixedStemMonochromatic_general. Its input is a single
  AmbientTree with selected-level approximations. Use a three-cone
  wedge and verify the one-level/stem offset and vector correspondence;
  do not treat a scalar nodewise product as a strong vector subtree.
  HeterogeneousUniversalMilliken and UnconditionalHLAPI supply the
  unbounded-branching HL/Milliken kernel. No additional Ramsey axiom.
* DiaryFullRoleDefinition.RoleDiary, finite block interfaces, leaf
  meet/support modules, exact leaf reduct and counting are candidates
  for direct reuse. Compare S2 capped case (old min a c vs new
  common first leaf) and marker-two complement with new LexEarlier;
  prove equivalences, do not silently identify them.
  DiaryFiniteLeafMeetCompleteReduct proves finite support extraction;
  extend to arbitrary countable support. Existing finite and countable
  exact ordered leaf reduct endpoints remain useful independent checks,
  but do not validate the new universal-block construction.
* DiaryFiniteCanonicalStrongAbsorption and
  DiaryFiniteGenericLeafUnavoidability are old *finite-source*
  endpoints; not proofs of the new every-flip countable U theorem.
  The new partition schedule, block availability, countable flip
  absorption and preembedding are on the critical path. Do not bring
  in the old many competing relative-stage/old-support attempts.
* The exact labelled and actual-copy unlabelled degree formula already
  has legacy endpoints:
  DiaryExactLabelledBigRamseyDegreeNoGeneric.lean and
  DiaryExactUnlabelledCopySubtypeDegree.lean. Reuse definitions,
  counting and generic numerical transfer after separating old
  ATR-dependent proof imports. They are independent cross-checks,
  not validation of the new derivation or of countable diary Ramsey.
* Mathlib at the exact existing pin has ModelTheory.Basic
  (Language.Structure/Embedding/Equiv), Substructures (induced
  restrictions in relational languages), PartialEquiv, FinitelyGenerated,
  and Fraisse (age, ultrahomogeneity and uniqueness; existence still TODO
  in this file). Use these for the standard relational structures and
  finite arity <=8 expansion. CompleteType/typeOf in ModelTheory.Types
  is a complete first-order type over a theory, not the manuscript's
  finite quantifier-free induced type. Keep the explicit history
  recurrence, with a small standard-language adapter; do not impose
  quantifier elimination or a saturation assumption.

## New proof obligations (manuscript labels)

- [ ] tr:exact: full history equality and prefix/bit decoding.
  First Lean batch implements the equality lemmas, literal finite
  levels and prefix maps. Exact capped meet comparison is separate.
  Pending exact-head compilation, no verified marker yet.
- [ ] obs:completion / thm:HL / lem:milliken: vector-tree API and
  fixed initial-level theorem via checked upstream theorem.
- [ ] tr:maps / tr:branch: actual canonical successor choices,
  injectivity, exact meets, hat decoding and skipped-coordinate tests.
- [ ] tr:universal / cor:tr-universal: raw K_I graph, arbitrary branch,
  zero outside comparable prefixes, fixed initial segment and avoidance.
- [ ] tr:converse / tr:composition / thm:tr-ramsey: finite converse,
  completion inside U, finite colouring and genuine full TR.
- [ ] defn:diary / lem:transitions / lem:schedule / lem:leafdata /
  lem:flips / lem:support / cor:count: match definitions and
  verify partition transition equivalence and countable supports.
- [ ] lem:block / lem:available / thm:exist: concrete universal diary,
  finite blocks, availability, exact leaf realization.
- [ ] thm:absorption: countable every-target-flip property of one
  fixed U, class assignments and actual pair-word realization.
- [ ] lem:envelopes / lem:stabilisation / thm:preembedding /
  lem:pullback / thm:unavoid: three-tail full-type TR, fusion,
  marker-sign injection, capped meets and countable support pullback.
- [ ] cor:canonical / thm:degree / thm:allramsey / cor:expansion:
  genuine canonical colours, unavoidability, finite-language BRS
  (arity at most 8, not just a degree formula).

The first batch does not import any old upper/lower diary proof.
It establishes a small dependency surface from which to rebuild.
The environment used for authoring lacks local Lean/Lake and direct
GitHub network access; exact-head GitHub Actions is the first kernel
check. No source-level proof is advertised as verified before that.

## Batch 2 (2026-11-28)

Current manuscript blob: 0e3778ebaa190de9eedb9e80a3bbec4f96a2327f.
The additional theorem thm:optimal-arity is now in scope (eight-leaf
swapped-split witness, plus canonical-colour reduction and relational
locality). No manuscript marker changes.

First CI (46134466235, cffaa6d): active source closure 10 files, integrity
passed. MeetBridge and its old dependencies compiled successfully.
Histories failed on reducible product equality simplification; ModelTheory
failed on missing local typeclass instances. Axiom audit was skipped.
Batch 2 fixes these and adds the following, all pending a new kernel check:

* A: raw branch decoding, canonical graph recovery, history selector
  recursion and injectivity. Actual strong-subtree selector construction
  and skipped-coordinate agreement still open.
* B: actual upstream fixed-stem scalar theorem on the three-cone wedge
  and exact rank offset. Full vector transport, finite converse and
  composition still open; the scalar theorem alone is not full TR.
* C: strengthen S2 cap to common-first-leaf, prove first-difference
  meet formulas and no-refinement transitions. Universal block schedule
  and countable flip absorption still open.
* D: intervals locating the first disagreement, strict increase
  and Boolean sign injection. Actual stabilized colouring and
  construction of the alternating-sign witness remain open.
* E: support terms and bounds 4/8/6, comparison locality, arity-seven
  relational tuple locality (including repetitions and nullary).
  The actual support isomorphisms, two eight-leaf diaries, and
  canonical-colour reduction are still required.

## Batch 3 (2026-11-28)

Current manuscript blob 0806cadf6a1b00e4a8dd3a44f0a7354dcabfbd67.
The latest version adds the infinite-dimensional Ellentuck/reservoir
appendix. The percentage denominator continues to be the main text
(including optimal arity); appendix is a separate extension, not yet
validated here.

Exact-head CI 46138600486 (ede7ee5) passed the 21-file local integrity
scan and compiled Histories, MeetBridge, CanonicalHistory, WedgeRamsey,
DiaryTransitions, PreembeddingCore, SupportArity. Only ModelTheory
failed due to syntax of its record construction. Axiom audit skipped
because the umbrella failed. The previously built individual modules
are real kernel compilation evidence, not a green full-branch audit.

Batch 3 fixes the adapter syntax, introduces uniform prefix calculus,
proves the selected restriction and entry/bit identities given genuine
selector extension, and proves the full branch action (inducedness and
both exact meets) conditional on the actual selected raw branch entries.
This advances tr:maps and tr:branch without assuming any auxiliary
type agreement in the branch. The outstanding part is to build the
selectors from actual strong trees and realize the mapped enumeration
branch, and then verify the finite converse and Ramsey transport.
C/D: leaf-event deletion constraints and the capped pair transfer.
E: all diary vertices are generated by marker/leaf/meet terms;
each support vertex has a finite witness of at most four leaves;
uniqueness of any lift agreeing on terms. Actual induced support
reindexing and existence of lifts remain to be proved.
All new code awaits kernel checking; one consolidated push.

## Batch 4

CI 46141795961 (8b630c3): source integrity passed for 24 active local
files. ModelTheory, Histories, MeetBridge, CanonicalHistory,
DiaryTransitions, PreembeddingCore, SupportArity, DiarySupport and
WedgeRamsey compiled. HistoryRestriction alone reported rewrite
failures at the generic aliases; BranchAction was blocked by this.
No integrated axiom audit yet. Local Lean and network are unavailable
in this container.

Repair: concrete restriction self/step/trans lemmas remove the
generic-alias matching problem. The new batch adds an actual
mapped raw branch read from nested canonical enumeration histories,
with the selected entry identity and exact meet endpoints. A common
finite-level tower implements rooted tree geometry for all three
coordinates, with prefix order, greatest common predecessor,
finite children, successor existence, actual ambient rank. The
selector extraction from genuine StrongSubtree carriers remains
separate. The new support transport proves image equality in both
directions for arbitrary leaf sets from actual meet preservation;
this is the support-range part of pullback and of the BRS lifting
argument. It does not prove reindexed support is a diary or that
an arbitrary expansion embedding lifts.

All new proofs pending CI. No manuscript or main-branch changes.
Main-text percentages exclude the infinite-dimensional appendix.

## Batch 5

Manuscript main-dense-matrix.tex commit 5227cfcd15c574c725d2a970e4726fa6d16fc835
(blob 4bf2f94b1d507e002b0139f0023f4b5136ae44de) factors the
exact-meet arguments through Observation obs:tr-agreement:
an ordered induced map preserving forward type agreement at selected
cuts is exactly meet preserving. The branch, universal branch and
leafdata proofs now share that elementary observation. No theorem
hypotheses weakened, no appendix or original main.tex changes.

New DiaryEmbedding.lean follows the simplified leafdata argument:
all mixed singleton and pair comparisons reduce to role edges and
the marker-zero incidence, so the full-meet conclusion follows
from the already compiled MeetBridge. The same module proves
uniqueness of the diary map from the leaf restriction. This is
new code, not an imported old lower-bound proof.

TowerSelectors.lean extracts total selectors from the genuine
Milliken StrongSubtree API. At selected parents use successor_unique,
outside the carrier extend arbitrarily; restriction to the
prescribed immediate successor guarantees injectivity. The
canonical maps use only selected parents, as shown by induction.
The remaining geometric work is the wedge/vector translation,
finite meet-closed completion, finite converse and composition.

Added independent Python recursion for the three-leaf counting
example: both the edge and non-edge yield [34,7,6,7,6,34] = 94
unlabelled diaries (564 marked). The independent computation
was checked locally; it is not a Lean proof of the finite count
or the BRD theorem.

The fourth CI was still running when these files were prepared.
No new kernel verification is asserted until the new batch runs.

## Batch 6

Fourth CI 46144189520 (321d4db) passed integrity for 27 active local
files. Histories, ModelTheory, MeetBridge, CanonicalHistory,
HistoryRestriction (including selected bit/entry and enum entry),
DiaryTransitions, PreembeddingCore, SupportArity, DiarySupport,
DiarySupportTransport, WedgeRamsey compiled. HistoryTower failed
on one Nat.findGreatest_spec predicate inference; BranchAction
failed because hs/hb section proof variables were not included.
Both are repaired here. The staged fifth batch is included in this
one active-branch update, rather than triggering a separate CI run.

IMPORTANT MATHEMATICAL REPAIR: manuscript commit
13526cd7356e08fe397a40572fafdac8a1cade81, blob
dd2cf138eeb933989565e53b8fa8243045ab4927, fixes tr:universal.
Genericity cannot prescribe all edges through vertices below a
newly chosen image: only a fixed finite initial segment is
available in advance. Copy all omitted-pair tests below the
image of the immediate branch predecessor, and set new omitted
tests to zero. This is the old verified generic parent-schedule
construction, independent of old auxiliary-type Ramsey coding.
For source tests entirely in the raw-node image, length-first
prefix comparability still forces every nonzero test onto the
branch. The correction is to the proof, not the theorem.

RawBranchGraph.lean gives the raw comparable-node graph,
canonical prefixes of arbitrary raw branches, and source-side
type transport in a length-first indexed cone.
UniversalGap.lean combines it with the already checked generic
fixed-parent-gap transfer for full type agreement, then exact
meet preservation. Both modules remain pending CI, and the
existence of the actual length-first enumeration and compatible
parent schedule (and arbitrary avoidance bound) still must be
formalized. No old ATR Ramsey theorem imported.

The three-leaf regression was actually run locally for both
edge bits and passed [34,7,6,7,6,34] (sum 94).
CI now saves partial Lake build caches even after elaboration
failures, avoiding repeated upstream builds. No admissions
or change of axiom policy. No main Lean branch changes.

## Batch 7: actual length-first prefix cone

The active CI 46149442322 passed the source-integrity and three-leaf
partition regression steps, and was still building when this batch
was prepared. No new kernel successes are claimed at this point.

RawPrefixCone.lean defines the exact raw cone (prefixes of the
fixed history and its extensions), proves its closure under shorter
prefixes, assigns disjoint finite numeric intervals to all raw
history levels, enumerates the infinite occupied code range in
increasing order, and derives the fixed-prefix and predecessor
schedule laws. This adapts the verified method of the old
SizeFirstNumericCode/SizeFirstEnumeration to the new raw histories,
without assuming the old canonical enumeration code.

UniversalPrefix.lean uses that actual enumeration with the
previously developed inherited-gap transport to state/prove the
single fixed-prefix universal branch map for all compatible raw
branches, including the empty-prefix case (unique first raw node).
These are new implementations awaiting compilation. The arbitrary
avoidance bound is still open in Lean, as are finite-height
factorization and the genuine scalar/vector strong subtree transport.

No new manuscript edits in this batch: the previous predecessor-gap
repair is retained, with no mathematical weakening.

### Additional batch 7 work: avoid a second generic recursion

FiniteTailAvoidance.lean isolates a simpler route to the avoidance
bound in cor:tr-universal, AFTER thm:tr-ramsey has been proved.
Take the finite collection of one-point extension types of the
fixed prefix; their realization sets are unbounded by genericity,
and invariant under embeddings fixing the prefix. For each class
homogenize the threshold colour x ≤ B. Monotonicity and unboundedness
exclude the bounded colour. Compose the finitely many refinements.
This supplies a TR self-map fixing the prefix and avoiding B on the
tail, and composing with the already constructed universal branch
embedding gives the avoidance conclusion. The abstract finite
family lemma is implemented; the connection to the finite TR
theorem and one-point types remains open. No circularity: the
unbounded-avoidance corollary is not needed to prove thm:tr-ramsey.

Independent finite regression check_optimal_arity.py was actually
executed in the local Python environment: both 45-vertex eight-leaf
diaries satisfy V/E/S, all 255 proper marked leaf supports coincide,
and the full supports differ. This is evidence for the finite
witness of thm:optimal-arity, not a kernel proof or a validation
of the general no-arity-seven theorem. Added to the focused CI.

No new TeX edits, no new main Lean changes. Keep the current
CI running; stage both parts of this batch as its descendant.

## Batch 8: scalar wedge geometry and picture completion

CI 46149442322 (2b460be) passed the 47-file integrity check and
the independent three-leaf regression (94 each), and compiled 15
of 17 DenseMatrix modules. In particular the actual history tower,
canonical strong selectors, branch-action exact meets, diary leaf
embedding criterion and source-side raw branch comparison compiled.
The only failures were successor-index normalization in MappedBranch
and an extra unused parent proof argument in UniversalGap's embedding
definition. Both corrected; staged Batch 7 is included in the next
active build. The partial build cache saved successfully.

WedgeCoordinates.lean pulls back rooted scalar reservoirs into the
three genuine strong coordinates, proving rank, carrier and cone
conditions using the pinned Milliken API. The root-fixed scalar
approach avoids a separate vector-to-scalar encoding in the later
TR proof; finite pictures can be completed directly in the wedge.
It establishes the actual HistorySelection from the wedge, not an
assumed synthetic selector. PictureCompletion.lean uses the upstream
LevelChoice constructor to keep every required ancestor of a
meet-closed picture. The crucial geometric uniqueness proof uses
the meet of two prescribed witnesses: two distinct required nodes
in one cone at the next selected level would force a meet between
selected levels. This proves the root-fixed completion form inside
any reservoir, even for infinite pictures on the chosen levels.
To finish the finite converse/composition still need history picture
meet closure and finite-extension/prefix-independence interfaces.

The eight-leaf check was independently executed again in JS:
45 vertices in each witness, all V/E/S conditions checked, 255
matching proper supports and distinct full supports. No new TeX
edits. All new code awaits CI; previous kernel evidence is separate
from the integrated axiom audit.

## Batch 9: actual history-picture meets

Exact-head CI 46150617618 (571bd27) passed integrity (52 active
local files) and BOTH finite computational regressions (94 for each
three-leaf graph and the 45-vertex eight-leaf witnesses with all 255
proper marked supports equal). MappedBranch, UniversalGap and
FiniteTailAvoidance newly compiled. The remaining diagnostic files
were RawPrefixCone (dependent rewrite and projection normalization),
PictureCompletion (ancestor-order convention, doc/include syntax
and successor normalization) and WedgeCoordinates (same syntax,
rank normalization, and carrier membership unfolding). These errors
are addressed in this batch; the full integrated build/axiom audit
has not yet passed.

HistoryPictureMeets.lean establishes the actual tower meet for
two histories at possibly different cuts, via one generic
greatest-common-restriction lemma. For canonical full one- and
two-type histories its rank is the minimum of the two cuts and
the actual type meet. ConversePicture.lean proves meet closure and
selected-level membership of the three actual prescribed pictures
for a finite or infinite downward-closed source segment. The
one/pair lemmas require exact meets only on that segment, not on
an artificially infinite source. This is the meet-closed part of
tr:converse. Remaining: fixed initial levels, assemble the completed
wedge picture, verify the canonical recursion reproduces the
prescribed nodes, prefix-independent finite colouring, and
composition. New code pending kernel checks. No TeX changes in
this batch; the unified finite/infinite formulation in manuscript
commit da61566 is retained.

## Batch 10: the actual converse recursion

CI 46150912317 (009efed) compiled HistoryPictureMeets,
ConversePicture, RawPrefixCone and WedgeCoordinates. Both finite
regressions and the 54-file source integrity scan passed. Remaining
errors were reversed branch-local hypothesis names in PictureCompletion
and level-zero Subsingleton instance synthesis in UniversalPrefix.
Both repaired here.

HistoryRealization.lean bundles the already kernel-compiled
selectionOfWedge and selected-node membership with the actual
strong coordinate carriers. It supplies unique root and child-cone
selection, the immediate-child extension laws for all three maps,
and congruence of node-valued child constructors across rank indices.
ConverseRecursion.lean implements the simultaneous induction in
tr:converse, separated into pair, singleton and enumeration stages.
Its final hat identity uses only the prescribed nodes through the
last source cut, including the finite boundary case. The source may
be any downward-closed initial segment; only inducedness on that
segment is required. The geometric completion still has to be
assembled with the prescribed membership record, followed by
composition and finite-colour independence. No new manuscript edit.
New code awaits CI; the full integrated axiom check is outstanding.

## Batch 11: geometric assembly of the converse

CI 46151351172 (8d5ad15) compiled UniversalPrefix and
PictureCompletion; all previously compiled modules replayed.
Both finite regressions and the 56-file integrity audit passed.
The only reported failure was the reserved Lean keyword extends
as a structure field in HistoryRealization. It is renamed to
extension; ConverseRecursion is consequently not yet kernel checked.

StrongGeometry.lean proves ambient meet closure of a strong
subtree and equality of finite stems for refinements with the
same initial level indices. WedgePicture.lean joins three actual
coordinate pictures at the artificial root and shifts their
selected level indices. ConverseAssembly.lean combines the
compiled meet-closure/picture-completion lemmas with the
ConverseRecursion implementation. Its final factorization
statement has no completion or prescribed-membership assumption,
only actual inducedness and exact meet preservation on a
downward-closed segment and prefix fixation. All new endpoints
are pending CI. This separates the genuine converse from the
remaining composition/finite-colouring independence.
No changes to the main Lean branch or numerical verification.

## Batch 12: integrated composition and finite approximation independence

CI 46151739456 (2e06c4b) compiled StrongGeometry. Both numerical
regressions passed, as did the 59-file source integrity scan.
HistoryRealization required explicit three-coordinate arguments;
WedgePicture required explicit equality transport rather than rw
through the dependent wedge ambient. These are addressed here.

TowerMaps.lean gives the genuine meet-preserving tower map using
the compiled restriction calculus, injectivity, and ambient meet
closure. CompositionRecursion.lean establishes the full canonical
composition identities from the actual composite picture.
CompositionAssembly.lean constructs the composite reservoir in the
outer scalar wedge, with fixed stem and no assumed composition
axiom. FiniteStemMaps.lean proves independence of the infinite
completion of a finite approximation and identity on fixed levels.
These files are a single integrated implementation awaiting CI,
not new verified theorems yet. Full TR Ramsey assembly and finite
embedding interface remain. No main Lean branch changes.

### Integrated full TR endpoint (same large batch)

BranchPrefixAction.lean identifies the literal raw branch prefix
with the immediate-child hat map, and defines a single universal
raw-node map independent of the compatible branch. ActionEmbedding.lean
composes the already compiled raw branch and universal-embedding
theorems to produce exact full-type meet preservation and fixation
of the prefix. The empty stem uses the unique first raw node for
the common universal map, without fixing the first selected level.

FullTRRamsey.lean gives the actual final finite-TR theorem statement
and proof with no assumed composition, converse, or Ramsey axiom.
It colors finite tuples, using the fixed-stem scalar Milliken theorem
and the finite-approximation independence lemma to choose any
infinite completion. For every finite TR map, converse and composition
give a refining reservoir with the same finite tuple as the composed
self-embedding. Finite maps can be extended to strictly increasing
Nat functions; only the initial finite segment is used in the
hypotheses. A coloring on genuine embeddings extends arbitrarily to
the tuple color domain. These are substantial new implementations
awaiting CI. The next step after compile/debug is the exact
finite-domain interface and type stabilization, not an assertion
that fullTR_Ramsey has already been kernel checked.

## Batch 13: repair first blocked composition run; independent TR fusion

CI 46152296780 (0bdfd2f) compiled HistoryRealization, TowerMaps,
and CompositionRecursion. The 66-file integrity audit and both
finite regressions passed. The reported errors were missing
explicit arguments to bottom-meet lemmas in WedgePicture and
a misindented zero case in ConverseRecursion. Both corrected.
The downstream fullTR_Ramsey endpoint had not been reached.

TRAlgebra.lean moves ExactTR and FiniteTR into a dependency-light
module and implements composition, fixed-stem weakening, full
type-respecting equivalence, finite-source replacement and finite
Boolean graph codes. TRFusion.lean implements the independent
full-TR fusion lemma and persistence of any stabilized finite
tuple colour, including tuples outside the protected prefix.
These two modules can compile even if the full TR assembly is
still blocked. UniformTRRamsey.lean implements the actual finite
family iteration of the new full TR theorem over every graph
with bounded tail length. No old ATR Ramsey input is imported.
All new proofs await CI; no additional manuscript edit here.

### Further staged batch: complete type stabilization

OnePointAvoidance.lean implements the actual one-tail finite TR
lemma, unbounded realization of each one-tail shape by genericity,
and the threshold-color avoidance corollary from full TR. Arbitrary
outer injections reduce to bounded preimages. TypeStabilization.lean
defines a padded finite edge-table color over the target cut and
the finite tuple, extracts singleton/full-pair agreements from
color equality, and constructs the countable fusion of actual
full TR refinements, with the ordered outer map and all stabilized
bounded-tail colors. This is the new manuscript's stabilization
lemma, subject to CI and the remaining finite-envelope application.
No dependency on the archived ATR stabilization. The stage is
a descendant of ad9d9cb, kept off the active branch while
CI 46152674546 runs. New endpoint proofs are not yet kernel verified.

## Batch 14: genuine finite envelopes and diary cuts

Exact-head CI 46152674546 (ad9d9cb) compiled ConverseRecursion
and WedgePicture; all 69 active source files passed the integrity
scan and both numerical regressions passed. TRAlgebra failed
on one implicit embedding argument and missing Histories import;
ConverseAssembly failed only on three wedge-rank rewrites through
dependent coordinates. This batch repairs those failures, integrates
the staged bceb585 stabilization work, and adds:

* CanonicalPrefix.lean: move prefix agreement out of the downstream
  finite-stem geometry module and obtain generic full TR universality
  with a fixed prefix directly from the compiled UniversalPrefix.
* DiaryEnvelopes.lean: reuse the local finite singleton/two/three-tail
  envelope certificates. Their singleton and auxiliary meets imply
  the exact full meets using the compiled twoMeetLevel_eq_min. The
  actual equal finite envelope shapes give a common source with two
  genuine finite TR maps. No old ATR Ramsey conclusion is invoked.
* StabilizedDiaryCuts.lean: apply the new uniform-profile theorem
  to those common envelopes, deriving the precise J1--J3 at
  L_i = F(g(psi(i)-1))+1, including the strict marker bound.

All new declarations await kernel checking. The old envelope lemma
import closure will be visible in the CI integrity report; an
interactive exhaustive import traversal hit the tool-call limit.
No full TR theorem or countable unavoidability claimed verified yet.
The manuscript's absorption invariant now correctly says that
full pair states (coordinate prefixes AND word), not words alone,
classify full pair types (commit 913dfd9). No change to the construction.

### Staged pre-embedding local construction

Separate DiaryCutData from all full TR/Stabilization dependencies.
SplitImages.lean reuses the local (not Ramsey) witness class and
placement lemmas to choose genuine target images of every split and
prove independence of the choice, correct roles, strict increase,
and exact preservation of singleton, 2-split and capped leaf meets.
The marker-one sign transfer remains separate. This is an actual
conditional-on-J1--J3 proof, not a claimed full preembedding or
countable unavoidability theorem. Pending CI on the staging branch.

### Complete local pre-embedding endpoint

MarkerOrientation.lean proves the two marker sign classes directly
from V/E/S (reuses the dependency-light local marker reduction).
A zigzag of singleton meets forces opposite orientations in both
source and target. Same-class constancy from J3, plus these two
opposite anchors, proves relative sign reflection. The final
preembedding_of_cuts_and_zigzag packages the actual strict map,
markers, roles, leaf edges, singleton and every pair meet; it
requires J1--J3 and an actual source zigzag, as in the paper.
It does not assume a target orientation correspondence. The zigzag
must still be realized by the universal block diary and its full
construction/absorption must still be proved. All staged code is
pending CI. Explicit section-proof inclusion added to SplitImages.

## Batch 15: integrate the local pre-embedding

CI 46153325610 (6192e29) compiled TRAlgebra, ConverseAssembly,
CanonicalPrefix, TRFusion and DiaryEnvelopes. The complete converse
factorization and generic TR universality are now kernel-checked.
All 97 active source files passed integrity, and both finite
regressions passed. The only reported failures were three
definitional projection transports in CompositionAssembly.
This batch makes the target coordinate carrier explicit before
rewriting its selected level. It also integrates the staged
SplitImages and MarkerOrientation modules, corrects a misplaced
section-proof inclusion in SplitImages, and avoids a dependent
rewrite in BranchPrefixAction by using raw-node injectivity.
The exact previous 97-file dependency report contains only the
local finite ATR envelope files, no old ATR Ramsey theorem or
old stabilization/fusion assembly. Further checking is needed
for the newly added split-witness dependencies.
No downstream full TR or pre-embedding endpoint claimed verified
until its integrated Lean build succeeds.

## Batch 16 (staged): construction from partitions

PartitionSchedule.lean implements the converse of the diary
transition lemma: the schedule includes actual edge-table data,
the prescribed equivalences at each cut, coordinate compatibility,
positive side coherence and witnesses, leaf isolation/deletion
conditions, and orientation. The proof identifies the prescribed
classes with actual full types by induction, obtains every split's
exact meet, rules out other meet roles, and obtains the actual
Devlin marker sign from the first singleton disagreement. The
endpoint PartitionSchedule.roleDiary is independent of all TR
Ramsey/stabilization modules. It remains to construct the actual
countable block schedule and prove that it satisfies these
explicit hypotheses. New code is staged pending CI.

## Batch 17: block labels and finite refinement events

CI 46153669706 (02d446a) compiled CompositionAssembly,
DiaryCutData, and SplitImages. This verifies the complete
composition and the pre-embedding split-image construction
from J1--J3, including capped pair meets. All 111 active local
files passed the integrity audit and both numerical regressions
passed. FiniteStemMaps failed on three dependent coordinate
rewrites; MarkerOrientation failed on propositional tactics
and a shadowed implicit index. These are addressed here.
The downstream full TR endpoint has not yet been reached.

Integrate the staged PartitionSchedule proof. BlockLabels.lean
implements the literal triangular finite table recurrence,
prefix/column calculus, initial marker bits, permitted prefixes,
and constructive availability of designated pair splits with
either continuation bit. The normal leaf-edge/deletion-bit
identity is also implemented. BinaryRefinement.lean constructs
a finite set of nonempty-side binary split events for any
finite class and feature alphabets, including when the active
set is infinite; its positive incidences identify the full
refined partition. These modules are independent of TR.
The actual block-by-block concatenation and terminal class
compatibility are still open, as is the full absorption induction.
All new endpoints pending kernel checking. No manuscript edits
in this batch.

### Independent finite regression for block construction

scripts/check_block_schedule.py was executed in local Python.
The finite label truncations H=3,4,5 (1,9,137 leaves, up to
9316 pairs) pass every checked transition, including end-class
coordinate compatibility, positive-side lex orientation,
terminal isolation, incident pair class constancy, surviving
edge bit constancy, and exact next block state. At H=5 the
event counts (pair splits, singleton splits, coding) are
(134,8,1), (9052,128,8), (0,0,128). Explicit designated-split
availability is checked for all admissible states and both
bits at n=3,4,5: respectively 4,288,132096 cases, totaling
132388. The script is staged as an additional regression;
these tests do not establish the infinite block construction
or its Lean proof. No active CI restart.

## Batch 18: verified full TR and actual block end classes

CI 46154121616 (7a389ad) compiled FiniteStemMaps,
BranchPrefixAction, ActionEmbedding, FullTRRamsey, and
MarkerOrientation. Thus the complete finite full TR Ramsey theorem
and the local preembedding from stabilized cuts and a source
zigzag are kernel checked (integrated axiom audit still pending).
Both numerical regressions and the 114-file integrity scan passed.
UniformTRRamsey failed on a substituted variable in a vacuous
source class. The new block modules had a reserved identifier,
missing explicit section parameter, and dependent elaboration
errors. Those diagnosed issues are addressed here, with the
previously staged finite-block regression enabled.

BlockEndClasses.lean implements actual terminal isolation,
coherence of the end classes with extended table prefixes,
coordinate compatibility of pair end classes, agreement with
the next block state, constancy of surviving leaf bits, and
equality of the incident pair classes at deletion. It also
defines the length-first enumeration comparison with arbitrary
fixed tie-breaking by finite table rank. The TeX manuscript
permits this arbitrary within-length coding order (commit
c6e5943); lexicographic sign order is unchanged. No proof relies
on lexicographic coding within a block because all repeated-length
leaf edges are zero and terminal classes are singletons.
GradedEnumeration.lean implements the generic countable ordering
of a sequence of finite coded event blocks using the same
occupied-code order isomorphism as the verified raw prefix cone.
These new modules are pending CI. They are the interface for
the actual indexed block events, not yet a claim of the
full block diary or flip-absorption theorem.

### Staged actual event indexing

BlockEventData.lean defines actual pair and singleton feature
functions, present binary split keys (both sides nonempty), the
terminal coding events and their single countable enumeration
starting after the three markers. Pair and singleton phase
ordering and increasing-bit ordering are built into the numeric
event code. The designated first pair-split key is proved present
from the explicit availability lemma. This is the actual vertex
set and event ordering of the block diary, not an assumed
abstract schedule. The edge table and the PartitionSchedule
instance remain to be assembled. Staged while CI 46154614359 runs.

An independent JS regression this turn verified all finite
partition/deletion conditions through height 5 with both forward
and reverse enumeration within each length (137 leaves, 9316
pairs each). With reverse order, pair split counts in blocks
3 and 4 were 142 and 9044 (forward 134 and 9052); the same
9314 total pair splits, two initial sign classes, and all
transition checks passed. This corroborates the harmless
within-length ordering simplification, not the infinite theorem.

## Batch 19: actual block graph and final stabilization repair

CI 46154614359 (b048557) compiled UniformTRRamsey,
OnePointAvoidance, and BinaryRefinement. The 116-file integrity
scan, three-leaf count, optimal arity and finite block regressions
passed. Remaining reported failures: TypeStabilization needed
the diagonal-limit definition unfolded explicitly at its target;
BlockLabels needed three explicit dependent inequality witnesses;
PartitionSchedule needed a named auxiliary predicate for the
marker-zero index; GradedEnumeration needed beta reduction.
All are addressed. The staged BlockEventData is integrated.

RoleEdgeTable.lean constructs the actual ordered graph from
three roles and four incidence tables, proving role decoding,
the five permitted edge forms, marker complement and exact
incidence formulas. BlockGraph.lean uses the countable finite
event enumeration, identifies the terminal events with actual
labels, defines the actual graph and proves its roles and
incidences at every split/leaf. The explicit block graph is
no longer a hypothetical schedule. It remains to prove the
partition signatures agree with block states and instantiate
PartitionSchedule, and to prove the flip absorption recursion.
New code pending CI. The full integrated axiom audit remains
outstanding; do not infer it from the compiled TR endpoint.

### Staged absorption-label induction

AbsorptionLabels.lean defines the actual recursive label tables
and pair words for arbitrary orientations. The split class is
identified directly by sharing the source type of a positive
incidence (rather than choosing a separate witness); the pair
orientation is an arbitrary function of the block and its full
state. The next-block equality lemmas are literal product and
word-append equalities. AbsorptionInvariant.lean proves the
simultaneous intended classification of active source singleton
types by tables and full pair types by state triples. It also
gives the permitted-prefix, extension, marker-bit and final-label
identities. These are implementations awaiting CI. They are
independent of the actual BlockGraph/PartitionSchedule assembly.
Remaining absorption work: lex compatibility of the evolving
prefixes, realization of words by completed labels, availability
and the exact image incidences and meet checks. This is not
a claim of verified flip absorption. Staged while CI 46156139506
runs; no active CI restart.

## Batch 20: integrate absorption invariant; repair last reported local failures

CI 46156139506 (d3d1f40) compiled GradedEnumeration, BlockLabels,
PartitionSchedule and RoleEdgeTable. This establishes the general
schedule-to-diary theorem and designated pair-split availability
for the actual table labels, as well as the natural enumeration
of finite coded blocks and the role-edge table formulas. All 119
active files passed integrity; all three regressions passed.
Only TypeStabilization (dependent sizes in the positive cut
case) and BlockEndClasses (projection unfolding and explicit
product component equality) reported errors; BlockEventData
and BlockGraph were blocked. Change the stabilization proof
to case analysis on n, with the successor cut literally k+1
rather than transported across k+1=n. Repair end-class equalities
with explicit product component types and definitional unfolding.
Integrate the staged AbsorptionLabels and AbsorptionInvariant
implementation in the same build, rather than trigger separate
CI for each file. Their kernel proofs, the actual graph's
partition schedule, and final absorption are not yet verified.

## Batch 21 (staged): block-frontier invariant

RefinementCuts.lean proves the local event-order calculus for
binary refinements: equal preceding tests determine the earlier
feature prefix; positive sides and both actual witnesses agree
before the event; a new disagreement is precisely a disagreement
in the current bit. It only uses the already compiled
BinaryRefinement machinery and a bit-banded code order.

BlockFrontiers.lean identifies accumulated past split incidences
with the actual triangular table prefix and the full pair state
at every block boundary. The induction uses the full end classes,
terminal deletion and next-block identities; initial pair signs
are retained explicitly. The coordinate signature consequence
is a direct corollary. These are actual proof implementations
awaiting CI. Still need the physical-cut/phase assembly of
PartitionSchedule for blockGraph and the absorption realization.

## Batch 22: verified stabilization and absorption-state induction

CI 46156371859 (dfa2fc0) compiled TypeStabilization,
StabilizedDiaryCuts, BlockEndClasses, AbsorptionLabels and
AbsorptionInvariant. In particular the entire countable
stabilization and exact classification by recursively assigned
table/full-pair state are kernel checked. The integrity scan of
121 active files and all three numerical regressions passed.
The sole reported compilation error was the definitional
projection of blockCode.code in BlockEventData.vertex_same_block.
It is repaired with an explicit change and transitivity of Iff.
Integrate staged RefinementCuts and BlockFrontiers.

AbsorptionRealization.lean proves persistence of the literal
tables and words through arbitrary later stages, reads a column
of the actual completed label, derives the completed lex sign
from the source first singleton split with the common flip,
recovers all earlier actual pair words, and obtains ordinary
leaf-edge preservation by reading the column appended at a
coding leaf. New endpoints await CI. The physical-cut assembly
of the schedule, selected split images, and final exact-meet
and flip pullback arguments remain. No main branch or TeX edits.

### Staged physical-cut interface

ScheduleSignatures.lean gives the prescribed equivalences as
literal past split-test signatures. The initial and successor
partition laws are proved for any graph, leaving only actual
coordinate/deletion/coherence/witness/orientation obligations.
BlockPhysicalCuts.lean identifies these signatures at EVERY
physical vertex of the countable block enumeration with its
old state and earlier current-block events. At a pair split
the singleton signatures are exactly the old coordinate
classes; at a singleton split or coding event all pair
refinements have completed. Thus the actual coordinate
compatibility field of PartitionSchedule is implemented,
including all cuts within the blocks, not just boundaries.
This module is staged pending CI 46156766733; no active restart.
The remaining fields use the verified end-class identities,
the new partial refinement witnesses, and lexicographic
orientation of the end columns. All staged proofs await CI.

## Batch 23: actual universal block diary endpoint

CI 46156766733 (505f848) compiled BlockEventData, including
the complete countable vertex enumeration and designated
pair event. The integrity scan of 124 active files and all
three regressions passed. Reported failures were one consumed
witness in RefinementCuts, two local simplifications in
AbsorptionRealization, and five dependent cast/length issues
in BlockGraph. Repair those, integrate the staged physical-cut
interface, and add BlockScheduleLocal and BlockScheduleOrientation.

These modules implement all remaining ScheduleSignatures.Conditions
for the actual countable block graph, using the end-class and
partial-refinement lemmas. The lex orientation is proved for
the terminal and continuing cases separately, independent of
within-length enumeration. The endpoint blockDiary states the
actual RoleDiary blockGraph without assumed schedule fields;
block_one_types and block_pair_types expose its exact physical
cut classifications. These new endpoints await CI, not claimed
kernel checked. The final absorption embedding and pullback
remain. No manuscript edit.

### Staged selection of the absorption split images

DesignatedSplits.lean supplies the designated first singleton
key, and obtains the designated pair key directly from an actual
active full state. AbsorptionActiveStates.lean identifies the
old state and the next feature bit of each completed active
label/pair with the recursive data. AbsorptionSelectedSplits.lean
selects the actual designated key for each source split by a
positive witness, establishes membership equivalence with the
source split class, and proves the exact oriented incidence.
No assumption of availability remains in these statements.
The final increasing map, exact meet preservation and arbitrary
flip characterization/pullback still need assembly. New endpoints
await CI. Staged separately from the active blockDiary batch.

## Batch 24: actual selected absorption map and all leaf meets

CI 46166817958 (2be7211) compiled ScheduleSignatures, RefinementCuts,
BlockGraph, AbsorptionRealization, BlockFrontiers, BlockPhysicalCuts,
and BlockScheduleLocal. All three finite regressions passed and
the integrity scan covered 128 active local Lean files. The only
reported failure was the finite-index equality at the terminal flag
in BlockScheduleOrientation (explicit Fin.val equality added here).
The actual blockDiary endpoint still awaits successful module
compilation. Integrate the staged designated split/active-state
selection batch.

AbsorptionMap.lean selects a genuine event in every source block,
defines the increasing map, identifies its completed leaf labels,
and proves roles, ordinary leaf edges and oriented marker signs.
AbsorptionMeets.lean implements exact ambient singleton and full
pair meets, including the first-bit split, marker-one and capped
common-first-leaf cases. It packages the resulting Preembedding
for every recursive orientation. All new modules await CI.
The remaining step is inducedness into the specified flip: derive
the flip orientation interface, instantiate delta using the actual
designated target event, undo orientations, and apply the compiled
leaf-meet embedding lemma. No manuscript edit.

### Staged actual flip orientation characterization

FlipPartitions.lean derives role and full partition equivalence
from the literal identity preembedding definition of a flip,
then obtains the common sign orientation and equality of split
bit partitions at the next cut. FlipOrientations.lean uses the
actual witnesses to prove that both flipped and original
positive incidences belong to the same split class, determines
the orientation of every singleton split from the global sign,
and selects an independent orientation for each pair split.
The resulting Orientations record is derived from actual diary
axioms and exact meets, not a stronger hypothesis on the target.
These proofs await CI. The final oriented-map inducedness and
pullback construction remain. Staged to avoid restarting CI
46167310403.

### Staged final countable flip absorption endpoint

BlockSplitClasses.lean identifies the affected class of every
real split with its prefix key. DiaryIncidenceEmbedding.lean
derives inducedness from the exact V/E permitted-edge cases.
AbsorptionIntoFlip.lean chooses the state orientation by the
orientation of the actual designated target pair event, undoes
both split orientations and the common marker orientation,
proves inducedness into the specified flip, and uses the leaf
meet lemma to obtain the full ExactTR embedding. The endpoint
countable_flip_absorption has only the literal diary and flip
hypotheses. This is the complete intended countable proof
implementation, not a kernel-verified result. The finite
absorption interface and preembedding pullback still need
implementation, as do the final BRD/BRS applications.

## Batch 25: actual universal diary verified; integrate complete absorption endpoint

CI 46167310403 (4195c9e) compiled BlockScheduleOrientation,
DesignatedSplits and AbsorptionActiveStates. In particular
blockDiary : RoleDiary blockGraph is now kernel checked, with
no assumed schedule hypotheses. All three numerical regressions
and the 133-file integrity audit passed. The only reported
errors were omission of the proof-only section parameter D in
AbsorptionSelectedSplits, fixed by including D. Integrate the
staged flip characterization, actual affected-class
identification, inducedness and countable absorption endpoint.
Also include D in exists_selected, make the flip predicate
arguments explicit, repair the marker reflection proof and
use the independent Boolean equality lemma in the meet proof.
The full countable flip absorption statement is implemented
but awaits CI. The finite source extension/absorption and the
preembedding pullback and BRD/BRS assembly remain. No TeX
changes.

## Batch 26: repair actual absorption map and incidence assembly

CI 46167620757 (c89a8bc) compiled BlockSplitClasses,
AbsorptionSelectedSplits, FlipPartitions, and FlipOrientations.
Thus the arbitrary-flip orientation theorem and exact selected
split incidence certificates are now kernel checked. All three
regressions and the 138-file integrity audit passed. The only
reported failures are redundant simp calls and a shadowed lemma
in AbsorptionMap, and extra parentheses / a substituted marker
index in DiaryIncidenceEmbedding. Both repaired. AbsorptionMeets
and AbsorptionIntoFlip were blocked, not verified.

### Staged countable preembedding pullback

PreembeddingPullback.lean proves the literal pullback graph is a
RoleDiary and a flip of the source. The proof does not import
the old support-completion construction. Each proper ambient
leaf meet has a retained first differing test (selected split
and marker zero, selected pair split, or marker one); capped
meets use the bound. Exact pullback leaf meets then prove the
role axioms and lex-marker formulas, and the verified leaf-meet
embedding lemma gives exact full TR. Both is_flip and exactTR
are implemented with the actual preembedding hypotheses.
Awaiting kernel checking. This is a staged descendant, not an
additional active CI trigger.

### Staged countable unavoidability endpoint

BlockUniversality.lean implements the explicit ordinary leaf
embedding of any enumerated countable hypergraph by table columns,
and the actual three-label zigzag in the concrete block diary.
UnorderedCore.lean isolates the small unordered-edge interface
from the old ATR theorem; the generic extension property is
provided by the existing dependency-light pair-code construction
with an empty initial marker triple. CountableUnavoidability.lean
uses actual generic TR universality, the compiled countable
stabilization, J1--J3, the local preembedding, the pullback and
countable flip absorption. The endpoint countable_unavoidability
has precisely the countable diary and universal leaf-range
hypotheses, no assumed abstract unavoidability theorem. These
new proofs await CI. Finite sources and the final BRD/BRS
application are not yet integrated.

## Batch 27: integrate actual countable unavoidability

CI 46168475577 (83ebf86) compiled DiaryIncidenceEmbedding and
AbsorptionMap. The 138-file integrity audit and all three
regressions passed. AbsorptionMeets has only one reported
failure: rewriting the cap equality replaced the common
first leaf as well as the cut. Use the forward equality in
the already proved agreement instead. The final absorption
endpoint was blocked, not verified. Integrate the staged
PreembeddingPullback, BlockUniversality, UnorderedCore, and
CountableUnavoidability modules in one run. The actual
countable unavoidability proof implementation is complete,
subject to kernel checking. Finite-source extension, finite
support classification, exact BRDs and BRS still need the
new proof-path assembly. No manuscript edits.

### Staged finite diary bridge

FiniteDiaryBridge.lean reuses the bounded finite V/E/S interface,
local finite support extraction, exact local singleton/auxiliary
meet certificates, and previously established finite-to-countable
completion. It converts the local finite certificate to actual
full TR via exact numerical meets, then proves finite unavoidability
from the NEW countable endpoint. The canonical finite support
inclusion is full TR, not only a leaf-preembedding. These adapters
are pending CI. The imported finite completion/support closure
is intentionally reused instead of duplicating the prior local
proofs; the expanded dependency closure must be checked before
crediting these results as verified on the new branch. No old
BRD endpoint or old Ramsey theorem is imported directly.

## Batch 28: final countable endpoint repairs and finite bridge

CI 46168795899 (9f1c516) compiled AbsorptionMeets, including
all singleton, marker, split and capped pair meets, and also
BlockUniversality (the concrete zigzag and ordinary induced
leaf universality), and UnorderedCore. The 143-file integrity
scan and all three regressions passed. PreembeddingPullback
failed on the final definitional equality in lex_marker.
AbsorptionIntoFlip failed on two rewrites across local active
label definitions and the missing parentheses around Iff.of_eq.
These four reported errors are repaired by explicit change
and parenthesization. The downstream countable unavoidability
endpoint was not yet reached. Integrate the staged finite
completion/support adapter in this run. Check its enlarged
dependency closure, rather than assuming that the previous
finite results are already validated on the new branch.

## Batch 29 (staged): canonical finite support shapes

FiniteSupportShapes.lean uses a literal bounded padded Boolean
table rather than the old ATR marked-family code. Proves recovery
of all actual source leaves from its support, uniqueness of
increasing finite enumerations, exact recovery of a finite source
by its image support, and invariance of the literal finite support
graph under a full-TR map. The local finite image equality and
support functoriality theorems are reused; no old Ramsey or
degree endpoint is directly invoked. Awaiting CI.
Manuscript commit 1d527b8 clarifies the first-bit event argument
and the canonical partition proof via a surjective finite
diary-type map, and explicitly orders pair features by successive
bits. No change to theorem statements.

### Staged canonical partition theorem

CanonicalTypeTransfer.lean proves the finite permutation argument
for the realized type range. CanonicalLeafSets.lean uses genuine
finite leaf subsets and literal support codes, proves actual
shape realization in every universal leaf range by finite
unavoidability, and obtains an increasing outer generic copy
from stabilization. CanonicalPartition.lean applies the new
simultaneous full-TR theorem to all bounded support shapes and
the refined colours (original colour, output support shape).
The endpoint canonical is for ALL m-element leaf subsets,
hence can be restricted to a fixed unordered hypergraph type.
Its output is a genuine exact TR self-map of the diary.
These are complete intended proof implementations, not
kernel-checked results. The exact degree count, marking fibres,
BRS and optimal arity assembly remain.

### Staged exact type-degree transfer

ExactTypeDegrees.lean derives the sharp finite palette bound
from a canonical partition and unavoidability, including the
empty copy domain and counting only realized types. The lower
bound uses the literal finite realized-type colour and proves
every colour must occur in the universal range.
UnmarkedDegrees.lean instantiates it for any union of the
actual finite support types (a stronger interface than a
fixed leaf reduct). The universal-range formulation is used,
as in the manuscript's lower-bound proof. Still need the
explicit identification of the fixed-A copy domain with the
corresponding type union, equivalence with the usual
self-embedding definition, ordered presentation count and
marked/automorphism factor, and BRS/optimal arity assembly.
All staged endpoints await CI; not a verified numerical result.

## Batch 30 (staged): marked degree and finite automorphism torsor
MarkedTypeTransfer.lean proves canonicality for marked copies by
finite vector colours, unavoidability, and exact cardinal
multiplication over realized unmarked types. FiniteMarkingTorsor
defines the finite Boolean ternary relation, actual markings as
isomorphism permutations, and the automorphism torsor explicitly.
The presentation-partition statement sums distinct ordered
presentations without double counting. No archived ATR colour
or degree theorem is imported. The concrete link between finite
support shape and its leaf presentation is still needed.
Also replaced an unavailable marker-index helper with the actual
finite support marker theorem. All new declarations await CI.

## Batch 31: green countable/finite core; integrate Track E

Exact-head CI 46169089159 (7409444) SUCCEEDED. The full
countable flip absorption, literal preembedding pullback,
countable unavoidability and finite bridge compiled. All 712
named axiom endpoints passed with only Classical.choice,
Quot.sound and propext; all three numerical regressions passed.

Important dependency audit finding: the reused finite family
completion and support adapters enlarged the active import
closure from 143 to 734 local files, including archived ATR
Ramsey and stabilization modules. Kernel correctness is not
affected, but the import closure is not independent of the
old proof. Add a proof-term diagnostic that traverses local
declaration types and opaque theorem bodies and reports a
concrete chain to the specified legacy Ramsey/degree modules.
This must be run successfully before making an actual proof
dependency independence claim; it is diagnostic, not a
replacement for pruning imports.

Integrate staged canonical partition and marking/torsor work.
GenuineDiaryShapes.lean identifies every genuine bounded
finite diary with a literal shape realized in any universal
range; its size bound is proved from the identity support
witness theorem rather than imposed arbitrarily. It implements
exact unmarked and marked degrees on the shape-defined copy
domains, with the actual automorphism torsor. Still need to
identify the concrete shape leaf presentation with increasing
enumeration of actual leaf sets, prove equivalence with the
usual labelled copy/self-embedding formulation, and finish
BRS/optimal arity. All new results await CI.

### Staged arity-eight support-test lift
SupportTestLift.lean constructs an actual global diary embedding
from a leaf map preserving bounded comparison and incidence tests.
Choose a representative term for each vertex using the already
verified whole support theorem. The comparison tests make the
value independent of the representative and increasing; marker
edge tests reflect all roles, and the permitted edge shapes reduce
inducedness to tests using at most six leaves. The verified leaf
meet criterion then gives full TR, and the lift is unique.
Conversely every exact TR map preserves these tests. This is
an explicit model-theoretic lift interface; the encoding by a
finite collection of relation symbols, finite type equivalence
and final BRS degree transfer still remain. New proofs await CI.

### Import provenance and manuscript interface
The source-level audit now reports shortest import paths to the
archived Ramsey/stabilization modules and the sizes of the largest
direct new-module dependency closures. This complements the actual
proof-term dependency diagnostic and will identify specific imports
to split or remove. It does not itself remove dependencies.
Manuscript commit 4eead6b explicitly describes an alternative finite
relational language of bounded support-term comparisons and incidence
tests, matching the staged SupportTestLift interface. It uses the
same arity bound and theorem statements. No TeX build of this edit
has been performed.

## Batch 32: repair finite shape recovery and marking cardinality

CI 46170958051 compiled CanonicalTypeTransfer and ExactTypeDegrees,
and the finite bridge again. All three numerical regressions and
the 745-file integrity audit passed. Reported errors: finite-support
graph equality needed explicit cardinality transport and a general
graph extensionality lemma; the two calls to finite_graph_eq_of_prefix
needed the finite bound explicitly. MarkedTypeTransfer needed an
explicit product type in congrArg. Replace the dependent sigma-sum
proof in FiniteMarkingTorsor with Mathlib's actual
Finset.card_eq_sum_card_fiberwise (verified signature at pinned
mathlib revision). Integrate staged SupportTestLift and source-import
provenance diagnostics. The previously green 7409444 baseline
remains the last fully audited integrated build. Track E endpoints
not claimed verified until this build passes.

### Staged actual leaf presentation and ordered sum
ActualLeafPresentations.lean identifies the increasing enumeration
of support leaves with the original finite leaf enumeration using
the exact support image equality and uniqueness of increasing
enumerations. It transfers the symmetric ternary table for every
triple, including repeats, and proves the actual copy predicate
and the precise ordered presentation sum for genuine diagrams.
The proof uses Mathlib's checked fibrewise cardinality identity.
The module awaits CI; next identify actual labelled embeddings
with markings over the leaf sets, and the usual self-embedding
range formulation. Staged while the active batch builds.

### Staged actual labelled/unlabelled degree endpoints
ActualLabelledCopies.lean uses the increasing enumeration of
the selected leaf set and an actual finite permutation to
identify marked fibres bijectively with ordinary induced
labelled embeddings. The equivalence preserves all image-range
membership. ActualDegreeRanges.lean proves cofinality of
universal leaf ranges and ordinary unordered self-embedding
ranges using countable unavoidability; the ambient leaf reduct
need not be homogeneous. The final endpoints state the exact
least palette bounds for actual labelled and unlabelled copies
on self-embedding ranges. These are pending kernel checking.
The ordered-presentation sum is in ActualLeafPresentations.
No numerical count or BRS theorem inferred from uncompiled code.

### Staged Ramsey theorem for finite diaries
FiniteDiaryRamsey.lean colours actual finite functions Fin n -> Nat
with an exact finite meet certificate, not arbitrary total map
continuations. Leaf image sets determine the map on its finite
domain by exact support image equality and increasing enumeration.
The new canonical partition therefore yields the actual Ramsey
theorem for finite diary embeddings under a full TR self-map.
All new declarations await CI. This also supplies the Ramsey
part of the big Ramsey expansion once the finite support tests
are encoded in the expansion language.

## Batch 33: actual degree domains; split legacy mixed-meet imports

CI 46171882689 (81b069d) compiled FiniteSupportShapes,
FiniteMarkingTorsor, and MarkedTypeTransfer; all regressions
and the 747-file source audit passed. CanonicalLeafSets had
one dependent-cardinality rewrite failure. SupportTestLift
had ambiguous implicit target graph arguments, local
definitional simplifications and a misplaced omit declaration.
These diagnosed errors are addressed here. Integrate the staged
actual leaf presentation, actual marked/unmarked degree range
and finite diary Ramsey modules.

The exact import provenance identifies the 730-file closure of
FiniteDiaryBridge as the bottleneck. In particular the shortest
path to every reported archived Ramsey module passed through
DiaryUpperBoundNonmarkerAuxMeet -> DiaryFiniteInducedMeetsIntoCountable
-> DiaryFiniteGenericLeafUnavoidability. The former only needs
local transport lemmas. Extract those lemmas verbatim into
DiaryFiniteInducedMeetsCore and import the core from the upper
bound. Preserve the old module as a wrapper importing the core
and the old generic-unavoidability theorem, with its old final
corollary unchanged. This is an import refactoring on the
validation branch, not a mathematical change; the reduced
closure and proof terms must be checked by the new CI. The
last completely green baseline remains 7409444.

## Batch 34: reduced import closure verified; repair canonical partition

CI 46172317849 (f843a3e) passed the source integrity audit
with only 354 active local Lean files (previously 747).
No archived Ramsey/stabilization import paths were reported
by the provenance audit. FiniteDiaryBridge, FiniteSupportShapes,
and CanonicalLeafSets compiled against the pruned closure.
The three computational regressions passed. The remaining
compiler errors are localized to the dependent colour
definition, two misplaced include commands, and a missing
proof-only source diary argument in exists_unique_lift.
Repair those without changing the mathematical statements.
The full integrated axiom/proof-term audits still await
a successful build.

### Staged concrete finite relational language
SupportLanguage.lean implements indexed support-term templates
with repetition allowed, a finite set of all comparison symbols
of arity <= 8 and incidence symbols of arity <= 6, plus the
original symmetric ternary relation. Proves the total symbol
set finite (not just individual arities), the original reduct
identity, representation of every actual support test by a
tuple of its distinct leaves, and recovery of the tests from
atomic relation preservation. Conversely exact TR maps preserve
the literal language and give Mathlib relational embeddings.
The unique lift follows from SupportTestLift. These declarations
await CI. The finite-type classification and big Ramsey structure
degree transfer still need the local support reconstruction
and labelled copy correspondence; optimal arity has its separate
finite witness obligation.

### Staged reconstruction of actual finite support from local tests
FiniteLocalSupport.lean proves that the literal finite support
equals the set of valid term evaluations, constructs the local
support bijection from a leaf correspondence preserving bounded
comparison and incidence tests, and proves its inducedness.
The permitted edge shapes ensure that two markers, a marker and
a leaf, or two leaves can be used as small representatives.
This works in both directions by reflection of markers and
selected leaves. The increasing finite reindexing gives equal
entire support graphs, not merely equal leaf reducts. This is
the finite reconstruction part of the arity-eight BRS proof;
it still requires the connection to equality of actual atomic
types on labelled finite tuples and the final degree transfer.
Staged, awaiting CI.

### Staged finite atomic type interface
FiniteAtomicTypes.lean defines the actual atomic diagram of
a labelled finite tuple via all substitutions of its positions
into the concrete finite language. Proves that equality of
these diagrams yields the local support tests, equality of
the entire finite induced support graph, and reflection of
the relative order of every pair of labelled positions.
This is the forward direction of marked expansion type
classification. The converse via bounded full-TR support
inclusions and the final marked-type/BRS cardinal equality
still need assembly. New declarations await CI.

## Batch 35: canonical partition and finite diary Ramsey compiled
CI 46172897307 (2f7c6d8) rechecked the 354-file pruned closure,
passed all three finite regressions, and compiled CanonicalPartition,
SupportTestLift and FiniteDiaryRamsey. The only reported errors
were missing explicit ambient graph arguments in UnmarkedDegrees
headers. Supply K explicitly. Integrate the staged SupportLanguage,
FiniteLocalSupport and FiniteAtomicTypes implementations into one
active build. This adds the finite relational language and forward
finite atomic-type reconstruction, not yet the reverse direction
or the integrated BRS theorem. The overall axiom audit and actual
proof-term dependency audit still need the complete build to pass.

## Batch 36: genuine degree endpoints and finite language compiled; converse marked type classification
CI 46173372310 (3e90e30) compiled UnmarkedDegrees,
GenuineDiaryShapes, and SupportLanguage. All three regressions
passed, and the pruned integrity audit covered 357 files.
The only reported failures were the misplaced include in
FiniteLocalSupport and a dependent cardinality rewrite in
ActualLeafPresentations. Repair both; extract the useful
support_leaf_index identity from the leaf-presentation proof.
FiniteTRTests transports actual language relations along
bounded full TR maps; term evaluations never escape the
finite bound. MarkedAtomicClassification uses the common
finite support frame and the leaf-index identity to prove
both directions of equality between marked codes and atomic
diagrams of actual labelled tuples. New endpoints await CI.
No completed BRS or optimal arity claim yet.

### Staged optimal-arity finite witness certificate
OptimalArityPairCertificate.lean defines the 28 actual leaf
pairs, 26 group labels and 27 pair events of the explicit
eight-leaf witness. The finite statements check earlier-bit
agreement, first separation, positive coherence, witnesses
for every split, and that swapping the last two pair tests
swaps the first differing event. They use ordinary kernel
decide (split into pair/event cases to control reduction),
not native_decide or any trusted external computation.
OptimalArityDiary.lean defines the actual 45-vertex frames
with zero-extended edges and proves the marker roles,
permitted forms, singleton meet equation, pair test and
pair meet equation from the first-disagreement lemmas.
Both modules await CI. The finite V/E/S assembly, equality of
proper supports, distinct full supports and the general BRS
arity lower-bound transfer are still to be completed. The
Python regression remains a separate check, not a kernel proof.

### Staged finite-language BRS endpoint
BigRamseyStructure.lean encodes the actual atomic expansion
pulled back to Fin m by a finite Boolean table, including
repeated positions and nullary symbols. It uses the marked
atomic classification to transfer the canonical and unavoidable
partitions to actual labelled embeddings. bigRamsey and
expansion_count_exact state equality of the realized expansion
count with the usual labelled degree and unavoidability under
all unordered self-embeddings. expanded_ramsey derives the
Ramsey theorem for a fixed realized atomic expansion using a
full TR self-map, whose restriction is a relational embedding.
These endpoints await CI; in particular the earlier actual
labelled degree and marked atomic classification dependencies
must pass. This is not a claim of a completed axiom audit.

## Batch 37: integrate BRS and actual optimal-arity witness equations

CI 46176554583 (984b66c) compiled ActualLeafPresentations
(including the actual presentation count and support_leaf_index)
and FiniteLocalSupport (entire finite support reconstruction).
All three finite regressions and the pruned 359-file integrity
audit passed. The only reported failures were indentation inside
a proof tuple in FiniteTRTests and a Fin coercion in the
ActualLabelledCopies injectivity proof. Fix both locally.
Integrate staged BigRamseyStructure and OptimalArityPairCertificate /
OptimalArityDiary modules. The BRS endpoint is implemented
but pending kernel checking. The arity witness now has an
explicit small decidable pair certificate and actual meet
equations; its full finite diary axioms and proper-support
comparison, and the general arity lower-bound transfer,
are still outstanding. The integrated axiom/proof-term
audits must run after successful compilation. No TeX edit.


## Batch 38: exact degree compilation and finite witness assembly

Exact-head CI 46177048606 (87ef71f) compiled ActualLabelledCopies,
ActualDegreeRanges, FiniteTRTests, and OptimalArityPairCertificate.
The 362-file integrity check and all three finite regressions passed.
The proof of LocalAgreement had a precedence error (the iff needs
parentheses after the membership hypothesis); also use equality in Fin 2
rather than a coercion for the local tuple. Repair these and the
unspaced comparison tokens / arithmetic coercions in OptimalArityDiary.
Add OptimalArityFiniteBlock, assembling V/E/S for both actual 45-vertex
frames and the strict opposite order of the two distinguished meets.
The new declarations are pending CI, not an axiom-audited result.
The proper-support isomorphism and arity lower-bound transfer remain.

### Staged proper-support order and sharp-palette reduction

OptimalAritySupportSwap implements the actual term-value transposition,
its support bijection, and the missing-event argument showing that
it is order-preserving on every proper support. The edge reflection
and finite-support/atomic-diagram transport still need assembly.
OptimalArityPalette proves the finite realised-fibre bijection from
canonicality, both unavoidability assumptions and equal realized
cardinality. This is the general pigeonhole step in optimal arity;
simultaneous stabilization and relational locality must still be
connected to the actual candidate expansion. Staged only, not compiled.


## Batch 39: proper marked types and remaining compiler repairs

CI 46177494823 compiled FiniteAtomicTypes; the only reported failures
were the coercion in the prefix certificate and the unspaced i<m token
in MarkedAtomicClassification. Repair both explicitly. Integrate the
staged SupportSwap and Palette modules and add OptimalArityProperTypes:
edge reflection under the transposition is proved from the checked
pair-bit permutation and the three role predicates, and every atomic
support test is transported on an arbitrary proper tuple of leaves,
including repeated entries. This avoids a large finite enumeration of
all graphs or all ternary tables. Finite witness assembly and these
new endpoints await kernel verification. The last mathematical step
is realization and transfer to an arbitrary candidate BRS.
Manuscript commits 8d48408 and dbcaf47 specify the independent pair
split schedule, proper-support isomorphism, precise leaf-meet scope,
and finite number of relation symbols.

### Staged finite witness realization

Factor FiniteTR.relation_iff through a general bounded term-transport
lemma. The full-TR wrapper is unchanged in strength. The new
OptimalArityRealization applies the same transport to genuine bounded
FiniteMeetEmbedding maps on leaf tuples. It identifies both actual
edgeless eight-leaf copy types in any universal range, with distinct
full marked diagrams and equal diagrams on all proper subtuples.
Pending CI, staged off the active branch. No completed optimal-arity
claim yet.

### Staged optimal-arity theorem assembly

OptimalArityCanonical canonizes arbitrary finite realized candidate
palettes simultaneously on one exact diary self-map, identifies its
actual labelled copy range with the unordered reduct self-embedding
range, and combines both unavoidability assertions, the equal sharp
palette cardinalities and the actual two witness types. The final
OptimalArityTheorem uses an arbitrary Mathlib relational structure,
without assuming a finite language: only its realized finite types
are finite. Every tuple of arity <=7 factors through its distinct
positions; the argument includes repeated positions and arity zero.
The final no_arity_seven_bigRamsey endpoint is implemented, pending
compilation. It has the actual exact labelled degree as its cardinal
hypothesis, and does not assume an injective diary-type colouring.


## Batch 40: integrate the final intended main-text endpoint

CI 46178075825 compiled MarkedAtomicClassification (both directions),
OptimalArityDiary (the actual numerical singleton and pair meet
formulas), and OptimalArityPalette. The integrity scan covered 366
active local files and all three finite regressions passed. The only
reported failures were missing Fintype instances for the dependent
atomic diagram index and its Boolean function space, a definitional
composition simplification in BRS postcomposition, and an implicit
binder projection in the finite diary lexicographic proof. Address
those directly. Integrate the staged actual witness realization,
simultaneous canonicalization and candidate relational theorem. Add
all new theorem declarations to the strict axiom manifest, and the
actual witness and final no_arity_seven_bigRamsey endpoints to the
proof-term dependency audit. No new endpoint claimed verified until
CI succeeds. Manuscript commit 7366b14 clarifies that the candidate
language may be infinite and handles repeated-position tuples.


## Batch 41: BRS and genuine finite optimal-arity witnesses compiled

CI 46178420253 compiled BigRamseyStructure (including bigRamsey,
expansion_count_exact and expanded_ramsey), OptimalArityFiniteBlock,
and the shared FiniteTRTests transport. All three finite regressions
and the 369-file integrity audit passed. The only reported compiler
failure was the self-case of singleton_formula in
OptimalAritySupportSwap: simplification left an if True expression.
Close it with simp. Downstream proper-type, realization and final
candidate-language modules were blocked; no final optimal-arity
claim or integrated axiom-audit claim yet.

### Staged additional coverage: arbitrary countable leaf-support extraction

The final statement audit distinguishes literal support image transport
and verified finite support extraction from the full arbitrary infinite
support assertion in lem:support. Add CountableSupportCore: the existing
finite support membership theorem yields the exact selected-leaf test;
Mathlib Nat.nth enumerates an infinite generated support, and the
retained singleton / pair meet terms give exact numerical leaf meets
under the induced pullback. The RoleDiary assembly and resulting exact
leaf-reduct existence statement remain to be added. This is staged off
the active validation branch and awaits CI. No reuse of old countable
Ramsey or degree endpoints.

### Staged countable support closure and exact leaf reduct

CountableSupportClosure now assembles all V/E/S clauses. A retained
split has a term witness of the correct arity; the other term shapes
are excluded by the ambient roles and S1/S2. Both witnesses lift to
the increasing enumeration and the actual exact meets. Lexicographic
marker orientation follows from the retained singleton split bit.
The endpoint countable_support includes the exact full TR inclusion
and exact selected leaves. exists_countable_diary instantiates it on
the new universal block embedding, giving a surjective ordered
leaf-reduct embedding for every countable input. Both await CI;
the finite existence endpoint via the new block remains separate.

### Staged finite exact leaf reduct

FiniteLeafReductExistence reuses the earlier finite rank compression
argument with the new BlockLabels.universalLeaf_embedding and blockDiary
in place of the old shifted-seed existence theorem. This now covers the
finite part of thm:exist by precisely the manuscript's universal-block
plus support restriction route. No older Ramsey, absorption, or exact
leaf-reduct existence theorem is imported. Pending CI.


## Batch 42: integrate arbitrary support closure and exact existence

CI 46178772887 compiled OptimalAritySupportSwap, including all
support-term comparisons and the proper-support order theorem. The
only reported errors in OptimalArityProperTypes were substitution of
the wrong variable by rintro rfl, removing k. Use subst x explicitly.
Integrate the staged CountableSupportCore, CountableSupportClosure and
FiniteLeafReductExistence modules. These fill the statement-audit gap
for the arbitrary countable support part of lem:support and the exact
finite/countable leaf reduct in thm:exist by the new block construction.
This coverage is implemented but not yet compiled. Manuscript commit
77ae525 clarifies infinite enumeration and capped meet retention.
The full BRS module compiled in batch 40; the final optimal arity
endpoint and fresh integrated axiom/dependency audit remain pending.


## Batch 43: proper-subtuple equivalence compiled

CI 46179178307 compiled OptimalArityProperTypes, hence actual
proper-subtuple atomic equivalence, including repeated arguments.
All three regressions and the 372-file source integrity audit passed.
Only four failures were reported: two elementary marker-rank arithmetic
obligations in CountableSupportCore, and a composition/coercion and
negation simplification in OptimalArityRealization. Repair all four.
The countable support assembly and final optimal-arity theorem remain
pending kernel checks; the full axiom/dependency audit is still pending.
Separately stage ReductTransfer on the next branch, to make the ordinary
labelled and unlabelled copy palette invariance under isomorphism
explicit. It is not necessary for this CI repair and is not integrated
until its leaf-interface adapters are ready. The three-leaf numerical
example remains a computational regression, not a new kernel count.


## Batch 44: actual witness realization and support-meet core compiled

CI 46179617924 compiled OptimalArityRealization, in particular
actual_witness_pair, and CountableSupportCore, including exact_one and
exact_two for arbitrary infinite selected leaf sets. The 372-file
integrity scan and all three regressions passed. The only reported
failures were two elaboration issues in OptimalArityCanonical
(explicit range and Fin coercion), and the local let-bound meet
in the simp proof of CountableSupportClosure.lex_pullback. Supply
explicit types. This is a targeted repair with no change of theorem
statements. The final axiom and dependency audits remain pending.

### Staged arbitrary universal hypergraph degree theorem

ReductTransfer and ReductCopyAdapters make the final manuscript
scope explicit. The actual finite copy domains over the leaf subtype
are equivalent to the existing validated labelled copy and unmarked
finite leaf-set domains. The projection to Nat gives the exact
membership condition in a self-embedding range. Transport along the
leaf-reduct isomorphism by conjugation, and use the exact degree
formulas. The endpoint universal_hypergraph_degrees concerns ordinary
induced embeddings and image copies of arbitrary universal unordered
countable hypergraphs. This stage is not yet compiled. The already
compiled leaf-reduct degree endpoints are unchanged.

The staged reduct adapters have also been reviewed for dependent
binder scope and exact Finset.map/image identities against pinned
Mathlib. These are pre-compilation repairs, not verified endpoints.

### Staged finite full-TR equivalence

FiniteFullTREquivalence makes explicit the finite-source version of
lem:leafdata. The exact finite support recovers the source graph, and
its checked canonical full-TR inclusion agrees with the original map
on every bounded source vertex. Consequently bounded leaf-meet maps
preserve all mixed numerical meets. The converse follows immediately
from marker-fixed inducedness and full meet preservation. Add literal
full-TR finite unavoidability and the equivalence of the precise
finite map domains coloured in diaries_ramsey. These small adapters
are staged, pending CI, and avoid redoing the mixed-meet case analysis.


## Batch 45: simultaneous canonization compiled; statement-coverage adapters

CI 46179967341 compiled OptimalArityCanonical, including simultaneous
canonization, exact self-map copy ranges, and no_local_sharp_palette.
The only reported failures were the remaining simplification of the
false capped branch in CountableSupportClosure.lex_pullback, and
unfolding the candidateType projection in OptimalArityTheorem.
Replace the former by an explicit iff proof and expose the target
relation maps in the latter. No new combinatorial premise is added.
All three regressions and the 372-file integrity scan passed.
Integrate the staged ReductTransfer, ReductCopyAdapters and
FiniteFullTREquivalence modules (with strict axiom and dependency roots).
The former make the arbitrary universal hypergraph scope explicit;
the latter identifies the finite leaf-meet map domain exactly with
bounded full TR maps, including mixed meets. New adapters await CI.
No claim of a completed whole-library audit until the integrated
build and both audits pass. Manuscript unchanged in this batch.


## Batch 46: main combinatorial endpoints compiled

CI 46180341248 compiled OptimalArityTheorem (no_arity_seven_bigRamsey),
CountableSupportClosure, FiniteLeafReductExistence and
FiniteFullTREquivalence. All three regressions and the source integrity
scan of 375 active files passed. Only ReductTransfer reported errors:
explicit relation parameter in the ordinary labelled degree statement,
and unfolding membership in a set comprehension. Repair both, also
anticipate the same inference issue in the two adapter headers. No
mathematical statement changed. ReductCopyAdapters has not yet run.
Integrated axiom and proof-dependency audits remain pending.


## Batch 47: only the finite-set projection instance mismatch remained

CI 46183645462 compiled ReductTransfer, including both ordinary
copy-domain palette invariance statements and the exact leaf-reduct
relation isomorphism. All three computational regressions and the
375-file source integrity scan passed. The only reported failures
were two uses of Finset.mem_image in copyAdapter_vertices: vertices
is defined uniformly with classical decidable equality, whereas
the specialized carrier inferred the subtype instance. Install the
matching local instance explicitly. The final ordinary-domain degree
adapter has not yet compiled as a module. Add the two direct endpoint
wrappers for relative TR universality with avoidance and finite-source
flip absorption. The source proofs of these wrappers use previously
compiled endpoints; the wrappers themselves await CI.
Add the manuscript statement map, which distinguishes compiled
endpoints, component proofs, computational regressions and the
pending whole-library axiom/proof-term audit. Make a detected legacy
proof dependency a CI failure, not just a warning. No manuscript
statement or TeX source changed. Current manuscript blob
f03855911f5bd7158f53740b21450d2838132d91.

### Staged converse of the flip orientation lemma

FlipConstruction constructs an actual role edge table for any global
singleton reversal and independent pair reversal. Use the original
actual partitions as a schedule, prove that the modified incidences
have the same equality tests on each class, and verify all schedule
axioms including leaf events and split witnesses. The resulting
RoleDiary has exactly the original leaf meets and the prescribed
orientations. This is an independent non-Ramsey proof of the converse
of lem:flips, staged off the green build and not yet checked by Lean.


## Batch 48: GREEN integrated baseline

Exact-head GitHub Actions run 46183952950 for
8c909d76af10f457f0c94614d34426d584e1ff60 completed successfully.
The entire DenseMatrix library compiled, including ReductCopyAdapters,
relative_TR_universality_avoiding and finite_flip_absorption. All
1,016 declared axiom endpoints were checked; the only axioms were
Classical.choice, Quot.sound and propext. All 27 proof-term roots
passed the strict archived-module exclusion, including fullTR_Ramsey,
countable_unavoidability, universal_hypergraph_degrees, bigRamsey and
no_arity_seven_bigRamsey. The 375-file integrity scan and all three
regressions passed. This is the first complete green baseline for
all principal main-text endpoints, not merely individual modules.
The manuscript coverage map has been updated with this exact evidence.
Further auxiliary coverage is staged on validation/dense-matrix-supplements
rather than overwriting the green active branch. Converse flip construction
is implemented there, pending validation. The precise sharp split counts,
three-leaf enumeration certificate and full TeX build remain separate.

### Staged finite partition accounting for sharp split bounds

PartitionCount introduces least-ranked representatives of a finite
equivalence relation. Refinement retains representatives; a strict
refinement increases their number, and one binary split adds exactly
one. A frozen-class relation retains the classes of objects whose
terminal event has passed. Its step lemma isolates all changes in
the surviving binary test. These generic lemmas will be applied to
singleton and pair types of an embedded finite diary. They are staged
and uncompiled, not a new numerical count result. Enable CI on the
supplement branch only, retaining the exact green main baseline.

### Staged sharp split-count applications

SharpSplitCounts applies frozen partition accounting to all selected
leaves and ordered pairs of leaves in a countable diary. The event sets
are the distinct singleton meets and the genuine pair-split meets.
The tests are only enabled at events occurring in the selected support;
else the surviving classes cannot separate (by the first-difference
meet lemma). At the final cut the singleton partition is discrete,
and the pair partition has at most binomial(m,2) classes. The intended
endpoints are singleton_split_count (m-1) and pair_split_bound. These
source proofs are staged, pending Lean, and the remaining finite-frame
adapter will identify the event sets with the actual source splits.

### Staged sharp finite-frame adapter

SharpFiniteFrameCounts identifies the two actual finite-frame split
sets with the distinct singleton meet levels and genuine pair-split
meet levels of the image leaves in a countable completion. The
finite_sharp_split_counts statement is precisely the manuscript's
m-1 and binomial(m,2) bounds (with truncated subtraction for m=0).
The finite_sharp_size_bound corollary gives 3+m+(m-1)+binomial(m,2).
This completes the intended source proof of the auxiliary sharp
counting corollary, pending actual compiler checks. No main theorem
or existing counting definition is modified.

### Staged executable three-leaf recursion certificate

ThreeLeafRecursion implements the printed three-leaf counting
recursion directly with two partitions of the three leaves and
three ordered leaf pairs. Singleton refinements are consecutive in
the chosen lexicographic order; pair refinements enumerate oriented
nonempty proper subsets; deletion checks the class and column
conditions. Seven events suffice for a three-leaf diary once the
sharp pair count is improved by the initial nonempty class. The
intended kernel computations are the six counts, total 94 and
multiplication by 6. The computation has not yet passed Lean, and
its equivalence to genuineDiaryTypes still needs a formal bijection.
Do not claim that the numerical BRD example itself is certified
from these computation lemmas alone.

The pair bound is sharpened further to binomial(m,2)-1 with truncated
subtraction: a nonempty pair set already has an initial class. This
supports the seven-event bound used by the three-leaf recursion.
The manuscript's weaker bound follows immediately. Pending CI.

### Staged exact finite diary checker

FiniteDiaryCheck defines a computable finite Boolean table, bounded
singleton and pair agreement tests, and actual greatest-cut meets.
The proof identifies these with the classical numerical meets, and
checks all V/E/S clauses using only finite quantifiers. The intended
check_iff endpoint is equivalent to the genuine finite block axioms;
decode_encode and check_encode ensure every actual diary is included.
This provides a direct route to an independent finite enumeration
certificate rather than trusting a partition-program count. Staged
pending CI. The enumerator and cardinal equivalence are not yet
implemented; the general degree theorem remains fully verified at
8c909d7 independently of these additions.


## Supplement batch 49: partition accounting compiled

CI 46185002245 completed a clean rebuild (the supplement branch needed
its own cache). PartitionCount compiled, including the exact binary
split increment and frozen-class transition. All original regressions
and the integrity scan passed. Only FlipConstruction failed: doc comments
before include directives and one local let-bound arithmetic inference.
Repair all three. Integrate the staged SharpSplitCounts,
SharpFiniteFrameCounts, ThreeLeafRecursion and FiniteDiaryCheck modules
in one new run. The actual finite diary checker reflects the bounded
V/E/S axioms using computed full meets, pending Lean.

The independent Python regression check_three_leaf_diaries.py was run
locally: 6124 distinct candidate tables for each leaf edge bit, 94
actual V/E/S diaries in each case, counts 34,7,6,7,6,34. This is an
exhaustive direct check of bounded actual tables using the sharp split
bounds and sign determination, not just a second implementation of the
partition recursion. It does not itself certify the Lean cardinal
statement. The compression/finite enumeration proof remains separate.
The main branch remains at fully green 8c909d7; no manuscript changes.


## Supplement batch 50: converse flip construction compiled

CI 46186318577 compiled FlipConstruction, including the prescribed
arbitrary flip and the exact singleton/pair meet preservation. The
381-file integrity audit and four regressions passed. The actual
three-leaf table regression reported 6124 tested candidates and 94
accepted diaries for each bit, with the printed six counts. The Lean
ThreeLeafRecursion file reported only a redundant final decide after
rw [count_total]; counts_at_seven and count_total themselves compiled.
SharpSplitCounts reported four elaboration/API failures (explicit
unfolding of the selected event set before omega, noncomputable
filter, Finset.product membership and implicit cardinal lemma input).
FiniteDiaryCheck reported one decidability instance failure, not any
reported error in its logical reflection lemmas. Provide explicit
computable instances and a larger synthesis budget. The integrated
supplement audit remains pending. No changes to the verified baseline.

### Staged exact compact-code counting adapter

CompactDiaryCodes establishes a literal equivalence between normalized
small finite Boolean tables satisfying the actual finite V/E/S checks
and the padded genuineDiaryTypes domain of the principal degree theorem.
The pack map retains the length and actual graph; normalized tables
eliminate all redundant bits, and every genuine shape is decoded.
The three-leaf sharp bound gives a maximum length ten. The intended
three_leaf_compact_card endpoint is an exact cardinal reduction, not
an assumed enumeration bijection. Pending CI on the staging branch;
the compact enumeration and its own correctness proof remain separate.

### Staged necessary restrictions for exhaustive finite enumeration

FiniteEnumerationConditions proves that genuine finite split events
have nonempty positive and negative active sides, that the first
singleton separation controls the marker sign of every leaf pair,
and that the entire literal finite edge table is determined by the
roles and permitted incidence tables. These are the soundness and
exhaustiveness restrictions used by the small direct numerical search.
They are staged pending CI and not yet a certified enumeration.

### Staged direct executable compact candidate generator

ThreeLeafCandidates enumerates the 3 leaf positions, 2 singleton
positions, remaining pair splits, and nontrivial active positive masks
using List.sublists and sublistsLen. The first singleton separation
computes the sign, rather than treating signs as independent extra
bits. The intended candidate_counts certificate checks 28/480/5616
candidates by length (6124 total). Filtered-mask enumeration has a
generic completeness lemma and accepted_sound uses the exact checker.
Full finite-frame reconstruction and accepted cardinal evaluation
remain separate, pending compilation. No main baseline change.


## Supplement batch 51: sharp counts and numerical recursion compiled

CI 46186624175 compiled SharpSplitCounts and SharpFiniteFrameCounts,
including the exact m-1 singleton count, stronger pair bound
binomial(m,2)-1 (truncated at zero), and actual finite-frame size
bound. ThreeLeafRecursion compiled completely, including all six
counts and numerical totals 94 and 564 by kernel reduction.
FlipConstruction remained compiled. The 381-file integrity audit
and four computational regressions passed. The sole reported
failure was the large nested Decidable instance in FiniteDiaryCheck.
Replace the automatic whole-predicate search with explicit decidable
conjunction, implication, and bounded universal/existential combinators.
Integrate staged CompactDiaryCodes, FiniteEnumerationConditions,
and ThreeLeafCandidates. Their precise cardinal correspondence and
actual generator coverage/computation still need compiler checks.
The verified principal theorem baseline is unchanged.


## Supplement batch 52: manuscript/statement audit

CI 46187033284 compiled FiniteDiaryCheck, including the exact bounded
V/E/S reflection and computable check. CompactDiaryCodes failed only at
the concrete three-leaf specialization due to maximum recursion depth;
its general packing, injectivity, surjectivity and compact cardinal
arguments reported no errors. Avoid unfolding the large padded Boolean
universe at a numeral: factor the finite role-count bound once, use it
for the stronger carrier bound, and specialize the generic theorem.
This also removes duplicated proof code. Remaining candidate modules
must be checked after that repair.

The adversarial manuscript audit is recorded in
DENSE-MATRIX-MANUSCRIPT-COVERAGE.md and DENSE-MATRIX-ADVERSARIAL-AUDIT.md.
Strengthen provenance checks: reject any imported SuccessorTree module,
inventory all actual reachable local/external boundary modules, audit
all new theorem/definition/opaque declarations for the strict axiom
allowlist in addition to the named manifest, and reject native_decide
in the source scan. Share visited dependencies across roots instead of
repeating thousands of common proof dependencies at every endpoint.
These additional CI checks await execution. The previously green
8c909d7 baseline remains unchanged, as do all principal theorem
statements. Manuscript revised separately.
