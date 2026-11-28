# Adversarial validation and manuscript audit — 2026-11-28

## Revisions and evidence

Manuscript revision: `f58b262d047955aaba2797604c3eb4dec82fde8d`
(blob `77cd4d94826052577943e1b2abc2265dd4ac15af`).
The two editorial commits are `418ac107` and `f58b262d`.
The original main.tex was not changed. This report accompanies the
new full-history dense-matrix proof, not the earlier ATR manuscript.

The fully green proof baseline is `8c909d76`, run 46183952950.
Its 1,016 named axiom checks and 27 selected proof-dependency
checks passed; the source scan covered 375 files. The supplement
run 46187033284 passed the 384-file scan and four regressions,
and compiled FiniteDiaryCheck, but failed in CompactDiaryCodes
before integrated axiom/dependency auditing. No pending module
is reported as fully verified. See the coverage table for
module-level evidence from earlier supplement jobs.

## 1. Statement equivalence and adversarial checks

- The type-respecting theorem is genuinely about full singleton and
  full pair types and exact meets. It is not the weaker assertion
  about auxiliary types alone. The finite source is represented by
  tuples of bounded length; the prefix agreement and nonempty
  finite colour set are explicit. The empty-domain and all-prefix
  cases are vacuous/trivial as in the English proof.
- The actual leaf reduct existence endpoints give an isomorphism
  for finite and countable input, not just containment in a
  universal structure.
- The finite diary embedding interface requires the genuine
  diary roles, full meet preservation and exact fixed marker
  conventions. The uniqueness and finite-support statements
  ensure that the counted shapes are not artificially enriched
  by arbitrary coding choices.
- The leaf-range unavoidability hypothesis is an embedding of
  the unordered generic hypergraph into that range. It is not
  an assumed ordered copy or a density hypothesis on a
  prescribed set of coding vertices.
- The canonical partition proof formalizes an increasing generic
  realization in the universal leaf range. This is legitimate:
  each finite extension type is realized infinitely often in
  a generic copy, so choose its image above the earlier choices.
  The manuscript now uses this same route.
- The degree theorem uses the actual labelled induced-embedding
  domain and actual unlabelled image-copy domain. The ordered
  presentation sum is over distinct presentations, and the
  automorphism factor comes from the marking fibre. The
  isomorphism transfer is an explicit theorem on an arbitrary
  universal reduct. Neither the six small numerical counts nor
  a certificate of a particular finite catalogue is needed for
  this general theorem.
- The finite relational expansion is a real Mathlib model.
  Comparison tests have at most eight variables; incidence tests
  have at most six; the base symmetric edge relation is retained.
  Invalid terms are guarded and tuple arguments may repeat.
  Equality/order reconstruct the support, marker/leaf and meet
  descriptions identify roles, and the permitted edge shapes
  determine all remaining nonedges. The paper now gives this
  reconstruction explicitly. The alternative language of all
  marked diary types has the same finite types and embeddings;
  that equivalence is an English reconstruction, not a second
  separately implemented infinite-signature model.
- Optimality applies to an arbitrary relational language whose
  symbols have arity at most seven, even infinitely many such
  symbols, provided the finite realized type cardinalities and
  unavoidability are those required of a big Ramsey structure.
  The checked contradiction uses actual eight-leaf witnesses,
  proper subtuple types and simultaneous canonization.
  Its formal carrier is the universal diary leaf subtype;
  passing to an arbitrary isomorphic universal hypergraph is
  the ordinary transport of relation interpretations. It would
  be useful to package that final transport explicitly in Lean.

## 2. Proof-route distinctions and provenance

The principal Ramsey proof invokes the pinned general-tree
Milliken theorem through the three-coordinate common-root wedge.
It does not invoke the archived high-level ATR Ramsey,
stabilization or degree endpoints excluded by the dependency
audit. It DOES reuse older local definitions and lemmas,
including some whose module names contain ATR. In particular,
some finite-to-countable completion and local finite auxiliary
embedding lemmas are reused and converted to full TR statements.
Independence means independence from the old high-level theorem
route, not an absence of all previously verified local code.

The general vector Milliken statement in the manuscript is broader
than the specific wedge instance needed and checked here. The
higher-uniformity remark is not separately validated. Nor is a
line-by-line transcription of every argument claimed.

The current batch strengthens the audit by sharing the visited
dependency set across roots, rejecting imported SuccessorTree
modules, reporting the actual reachable module inventory, checking
all new DenseMatrix theorem/definition/opaque declarations for
axiom dependencies in addition to the named manifest (now 1,107
names), and rejecting native_decide in the active source scan.
These new audit commands themselves still need to pass CI.
They do not retroactively turn the old selected-root audit
into an exhaustive audit. The previously green baseline is
preserved.

## 3. Simplification and manuscript changes

- Explicit endpoint conventions for finite sources, cuts, positive
  numbers of colours, and empty coordinates in history pictures.
- Root and finite-avoidance explanations made more explicit.
- Sharp number of pair splits: initial pair class count must be
  subtracted; the simpler uniform bound is max(0, binomial(m,2)-1).
  The sharp split-count statements compiled in the supplement.
  Factored the common role-count carrier estimate in Lean so
  compact enumeration does not unfold the enormous padded type
  universe when specializing to three leaves.
- Replaced the partial numerical calculation by a first-event
  table. Two independent computational enumerations agree.
- Checked all sixteen displayed non-edge edge tables against
  the literal role, coherence, witness, full meet and lexicographic
  axioms. Their full leaf-meet signatures are distinct. Exhaustion
  of 6,124 candidate tables gives 94 valid diaries partitioned
  into precisely those sixteen flip classes: one class of size
  two, seven of size four, and eight of size eight. This is a
  useful independent cross-check of the counting recursion.
  Drawings themselves were not rendered.
- Clarified the support reconstruction and guarded test language,
  and aligned the canonical partition proof with the checked
  increasing generic realization.
- Separated complete block-cut notation from the end-column
  notation and labelled the pre-embedding corollary.
- No main conclusion was weakened to fit the validation.

## 4. Appendix

The infinite-dimensional appendix has been read, but does not
have an integrated kernel verification. Its A.1–A.4 argument
for full reservoirs, transfer to intrinsic approximations,
complete-block anchored factorization, and obstruction/ideal
arguments need separate formalization. Do not mark the appendix
as verified on the basis of the finite Ramsey theorem. The
local Borel/analytic conclusion and failure of the stated
depth-preserving amalgamation convention are distinct claims.

The ideal obstruction uses necessary conditions only. Definition
6.5 of Dobrinen–Zucker, arXiv:2303.04246v2, also requires
prefix-preserving density and an output ideal pair; the manuscript
explicitly recalls only weaker conditions, which suffice for a
negative result. Definition 6.4's branching criterion is the
two distinct one-step extensions criterion used in the appendix.
This checks the citation and intended scope, not the entire
appendix proof.

## 5. Open items and release gates

1. Finish compact finite code cardinal identification and the
   exhaustive candidate enumeration bridge. Numerical values
   94 and 564 are already computed by a compiled kernel recursion,
   and independently verified by direct enumeration; the
   equality of that numerical count with genuineDiaryTypes
   remains to be proved and checked.
2. Obtain a green integrated supplement build, including the
   strengthened audit commands. Until then cite B for the
   integrated principal theorem validation and the individual
   successful module compilations for supplementary claims.
3. Package the elementary statement adapters where useful:
   arbitrary-domain optimality transport, finite schedule and
   finite flip variants, and optionally a separate concrete
   formalization of the full marked-type language.
4. Build and review the TeX. Static checks succeeded on the
   exact revised manuscript: 100 labels, zero duplicates or
   unresolved references, 15 citation keys all present,
   matching environments, sixteen drawing/edge input pairs.
   Local LaTeX exists, but the private repository tree cannot
   be cloned directly from this environment. No successful
   TeX compile or visual audit is asserted.
5. Treat appendix verification and higher-uniformity work as
   separately scoped projects. The principal finite proof
   does not depend on them.
