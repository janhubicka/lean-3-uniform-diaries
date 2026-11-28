import DenseMatrix
import Lean.Util.FoldConsts

/-!
Audit actual declaration dependencies, not merely imported files.
Traverse every local declaration in the type and body (including
opaque theorem bodies and generated private constants). Stop at
external modules, which cannot depend on this repository.
Print a concrete chain if a new endpoint invokes an archived
Ramsey, stabilization or degree theorem. This is a strict provenance check:
the CI rejects any such chain even if the mathematical build passes.
-/
open Lean Elab Command

def forbiddenModules : Array String := #[
  "ThreeUniformDiaries.ActualFiniteAuxRamsey",
  "ThreeUniformDiaries.ActualFiniteAuxRamseyAll",
  "ThreeUniformDiaries.ActualFiniteAuxRamseyUnconditional",
  "ThreeUniformDiaries.DiaryCompleteNativeStabilisation",
  "ThreeUniformDiaries.DiaryUnorderedNativeStabilisation",
  "ThreeUniformDiaries.DiaryFusionStabilisation",
  "ThreeUniformDiaries.DiaryFinitePointedRamsey",
  "ThreeUniformDiaries.DiaryUpperBoundSharpUnconditional",
  "ThreeUniformDiaries.DiaryExactLabelledBigRamseyDegree",
  "ThreeUniformDiaries.DiaryExactLabelledBigRamseyDegreeNoGeneric",
  "ThreeUniformDiaries.DiaryExactUnlabelledBigRamseyDegree",
  "ThreeUniformDiaries.DiaryExactUnlabelledCopySubtypeDegree"
]

def declarationModule (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | none => ""
  | some idx => (env.allImportedModuleNames[idx]?.getD Name.anonymous).toString

def localModule (s : String) : Bool :=
  s.startsWith "DenseMatrix." || s.startsWith "ThreeUniformDiaries."

partial def scanDependencies (env : Environment) (todo : List (List Name))
    (seen : Std.HashSet Name) : Std.HashSet Name × Option (List Name) :=
  match todo with
  | [] => (seen, none)
  | [] :: rest => scanDependencies env rest seen
  | (n :: path) :: rest =>
    if seen.contains n then scanDependencies env rest seen
    else
      let seen := seen.insert n
      let mod := declarationModule env n
      if forbiddenModules.contains mod then (seen, some (n :: path).reverse)
      else if localModule mod then
        match env.find? n with
        | none => scanDependencies env rest seen
        | some c =>
          let names := c.type.getUsedConstants ++
            (match c.value? (allowOpaque := true) with
             | some v => v.getUsedConstants
             | none => #[])
          scanDependencies env (names.toList.map (fun v => v :: n :: path) ++ rest) seen
      else scanDependencies env rest seen

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let roots := [
    `ThreeUniformDiaries.DenseMatrix.fullTR_Ramsey,
    `ThreeUniformDiaries.DenseMatrix.TypeStabilization.exists_stabilised,
    `ThreeUniformDiaries.DenseMatrix.countable_flip_absorption,
    `ThreeUniformDiaries.DenseMatrix.countable_unavoidability,
    `ThreeUniformDiaries.DenseMatrix.finite_unavoidability,
    `ThreeUniformDiaries.DenseMatrix.finite_support_fullTR,
    `ThreeUniformDiaries.DenseMatrix.CanonicalPartition.canonical,
    `ThreeUniformDiaries.DenseMatrix.unmarked_diary_degree,
    `ThreeUniformDiaries.DenseMatrix.marked_diary_degree,
    `ThreeUniformDiaries.DenseMatrix.actual_labelled_degree,
    `ThreeUniformDiaries.DenseMatrix.actual_unlabelled_degree,
    `ThreeUniformDiaries.DenseMatrix.FiniteDiaryRamsey.diaries_ramsey,
    `ThreeUniformDiaries.DenseMatrix.SupportTestLift.exists_unique_lift,
    `ThreeUniformDiaries.DenseMatrix.SupportLanguage.preserves_lift,
    `ThreeUniformDiaries.DenseMatrix.FiniteAtomicTypes.sameType_support,
    `ThreeUniformDiaries.DenseMatrix.BigRamseyStructure.bigRamsey,
    `ThreeUniformDiaries.DenseMatrix.BigRamseyStructure.expanded_ramsey,
    `ThreeUniformDiaries.DenseMatrix.OptimalArity.actual_witness_pair,
    `ThreeUniformDiaries.DenseMatrix.OptimalArity.no_arity_seven_bigRamsey,
    `ThreeUniformDiaries.DenseMatrix.CountableSupport.countable_support,
    `ThreeUniformDiaries.DenseMatrix.CountableSupport.exists_countable_diary,
    `ThreeUniformDiaries.DenseMatrix.CountableSupport.exists_finite_diary,
    `ThreeUniformDiaries.DenseMatrix.ReductTransfer.universal_hypergraph_degrees,
    `ThreeUniformDiaries.DenseMatrix.finite_embedding_iff_fullTR,
    `ThreeUniformDiaries.DenseMatrix.finite_unavoidability_fullTR,
    `ThreeUniformDiaries.DenseMatrix.relative_TR_universality_avoiding,
    `ThreeUniformDiaries.DenseMatrix.finite_flip_absorption,
    `ThreeUniformDiaries.DenseMatrix.FlipConstruction.flip,
    `ThreeUniformDiaries.DenseMatrix.SharpSplitCounts.finite_sharp_split_counts,
    `ThreeUniformDiaries.DenseMatrix.SharpSplitCounts.finite_sharp_size_bound,
    `ThreeUniformDiaries.DenseMatrix.FiniteDiaryCheck.check_iff,
    `ThreeUniformDiaries.DenseMatrix.CompactDiaryCodes.three_leaf_compact_card
  ]
  for n in roots do
    unless (env.find? n).isSome do
      throwError "Missing dependency audit endpoint {n}"
    let (seen, hit) := scanDependencies env [[n]] {}
    match hit with
    | none => logInfo m!"DEPENDENCY PASS {n}: {seen.size} reachable constants"
    | some path =>
      let msg := String.intercalate " -> " (path.map fun x => s!"{x} [{declarationModule env x}]")
      logError m!"LEGACY PROOF DEPENDENCY {n}: {msg}"
