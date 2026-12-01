(** Projection inference queries its gated table before diagnostic
    fallback, including the source's repeated table check. Indexed
    structure checks read only the selected single constructor. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall SourceIndex MajorPreparation CachedIndexedInference
 SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticProjection SourcePromiseQueryProgram SourcePromiseState SourcePromiseIndexQueries.
Import ListNotations BlockInstallation.
Unset Implicit Arguments.
Module SourcePromiseProjection.
Module Q:=SourcePromiseQueryProgram.
Module S:=SourcePromiseState.
Module R:=SourceDiagnosticResult.
Module D:=SourceDiagnosticProjection.
Module I:=SourcePromiseIndexQueries.
Definition miss{A}(hasTable:bool) T sn i nArgs:Q.Program(R.Result A):=if hasTable then
 Q.ret(R.Result A)(R.fail Invalid FieldIndex(D.text("projection index out of range"%string)))else
 Q.bind bool(R.Result A)(I.indexed T sn i nArgs)(fun indexed=>Q.ret(R.Result A)(if indexed then
 R.fail Unsupported ContainerIndex(D.text("projection on an indexed structure-like type"%string))else
 R.fail Invalid MissingContainer(D.text("invalid projection: not a structure-like type, or no such field"%string)))).
Definition entry T sn pe te us item:R.Result Expr:=
 R.bind(R.guard(Name_eqb T sn)Invalid MissingContainer(D.text("invalid projection: the node names another structure"%string)))(fun _=>
 R.bind(R.guard(Nat.eqb(List.length(getAppArgs te))(pe_numParams item))Invalid ParameterMismatch(D.text("projection parameter mismatch"%string)))(fun _=>
 if Nat.eqb(List.length us)(List.length(pe_levelParams item))then
 R.bind(R.guard(MajorPreparation.entryFireOk item us)Invalid LargePropElimination(D.text("projection from a propositional structure must be a proposition"%string)))(fun _=>
 R.ret(CachedIndexedInference.typeAtI item us(getAppArgs te)pe))else
 R.fail Unsupported ContainerLevels(D.text("projection without a native entry"%string)))).
Definition program sn i pe te:Q.Program(R.Result Expr):=match getAppFn te with
 |EConst T us=>Q.bind(option ProjEntry)(R.Result Expr)(I.projection T i)(fun found=>match found with
 |Some item=>Q.ret(R.Result Expr)(entry T sn pe te us item)
 |None=>Q.bind(option ProjTable)(R.Result Expr)(I.table T)(fun table=>miss(isSome table)T sn i(List.length(getAppArgs te)))end)
 |_=>Q.ret(R.Result Expr)(R.fail Invalid MissingContainer(D.text("invalid projection: not a structure-like type, or no such field"%string)))end.
Definition projection sn i pe te:=S.query(program sn i pe te).
Theorem miss_exact A constants tables hasTable T sn i nArgs:
 Q.interpret(R.Result A)(@miss A hasTable T sn i nArgs)constants tables=@D.miss A constants hasTable T sn i nArgs.
Proof. unfold miss,D.miss;destruct hasTable;[reflexivity|rewrite Q.bind_interpret,I.indexed_exact;reflexivity]. Qed.
Theorem exact fe sn i pe te:Q.interpret(R.Result Expr)(program sn i pe te)(SourceIndex.find fe)(SourceIndex.rawTable fe)=D.projection fe sn i pe te.
Proof.
 unfold program,D.projection;destruct(getAppFn te);try reflexivity.
 rewrite Q.bind_interpret,I.projection_exact;destruct(SourceIndex.findProj fe n i)as[item|];[reflexivity|].
 rewrite Q.bind_interpret,I.table_exact;apply miss_exact.
Qed.
Theorem same fe sn i pe te:S.Same fe(projection sn i pe te)(SourceDiagnosticState.lift(D.projection fe sn i pe te)).
Proof. unfold projection;rewrite<-exact;apply S.query_same. Qed.
End SourcePromiseProjection.
Print Assumptions SourcePromiseProjection.exact.
Print Assumptions SourcePromiseProjection.same.
