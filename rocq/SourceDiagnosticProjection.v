(** Full source projection diagnostics, retaining the exact guard order.
    Missing entries distinguish out-of-range, indexed structures, and
    malformed subjects; an uninstantiable native entry is a decline. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall SourceIndex MajorPreparation
 CachedIndexedInference CoreInference DisplayName ScanTypes SourceDiagnosticResult.
Import ListNotations BlockInstallation.
Unset Implicit Arguments.
Module SourceDiagnosticProjection.
Module R:=SourceDiagnosticResult.
Definition text:=ScanTypes.bytes.
Definition unknown n:R.Result Expr:=if Name_eqb n sorryAxName then
 R.fail Unsupported UnresolvedConstant(text("use of the sorryAx axiom"%string))else
 R.fail Invalid UnresolvedConstant(text("unknown constant "%string)++DisplayName.render n).
Definition miss{A}find(hasTable:bool)T sn i nArgs:R.Result A:=
 if hasTable then R.fail Invalid FieldIndex(text("projection index out of range"%string))else
 if CachedIndexedInference.indexedStructLike find T sn i nArgs then
 R.fail Unsupported ContainerIndex(text("projection on an indexed structure-like type"%string))else
 R.fail Invalid MissingContainer(text("invalid projection: not a structure-like type, or no such field"%string)).
Definition projection fe sn i pe te:R.Result Expr:=match getAppFn te with
 |EConst T us=>match SourceIndex.findProj fe T i with
 |Some entry=>
 R.bind(R.guard(Name_eqb T sn)Invalid MissingContainer(text("invalid projection: the node names another structure"%string)))(fun _=>
 R.bind(R.guard(Nat.eqb(List.length(getAppArgs te))(pe_numParams entry))Invalid ParameterMismatch(text("projection parameter mismatch"%string)))(fun _=>
 if Nat.eqb(List.length us)(List.length(pe_levelParams entry))then
 R.bind(R.guard(MajorPreparation.entryFireOk entry us)Invalid LargePropElimination(text("projection from a propositional structure must be a proposition"%string)))(fun _=>
 R.ret(CachedIndexedInference.typeAtI entry us(getAppArgs te)pe))else
 R.fail Unsupported ContainerLevels(text("projection without a native entry"%string))))
 |None=>miss(SourceIndex.find fe)(isSome(SourceIndex.findTable fe T))T sn i(List.length(getAppArgs te))end
 |_=>R.fail Invalid MissingContainer(text("invalid projection: not a structure-like type, or no such field"%string))end.
Theorem unknown_erasure n:R.erase(unknown n)=CoreInference.unknownConstError n.
Proof. unfold unknown,CoreInference.unknownConstError;destruct(Name_eqb n sorryAxName);reflexivity. Qed.
Theorem miss_erasure A lookup hasTable T sn i nArgs:
 R.erase(@miss A lookup hasTable T sn i nArgs)=CachedIndexedInference.projectionMiss lookup hasTable T sn i nArgs.
Proof. unfold miss,CachedIndexedInference.projectionMiss;destruct hasTable;[reflexivity|];destruct(CachedIndexedInference.indexedStructLike lookup T sn i nArgs);reflexivity. Qed.
Theorem erasure fe sn i pe te:R.erase(projection fe sn i pe te)=CachedIndexedInference.projection fe sn i pe te.
Proof.
 unfold projection,CachedIndexedInference.projection;destruct(getAppFn te);try reflexivity.
 destruct(SourceIndex.findProj fe n i)as[entry|];[|apply miss_erasure].
 destruct(Name_eqb n sn);[|reflexivity].
 destruct(Nat.eqb(List.length(getAppArgs te))(pe_numParams entry));[|reflexivity].
 destruct(Nat.eqb(List.length l)(List.length(pe_levelParams entry)));[|reflexivity].
 destruct(MajorPreparation.entryFireOk entry l);reflexivity.
Qed.
End SourceDiagnosticProjection.
Print Assumptions SourceDiagnosticProjection.erasure.
