(** Deferred-query spine preserves the full cached diagnostic source
    computation. Recursive entry relations will be discharged by the
    effectful knot; this component does not assume completed lookups. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import Syntax BlockInstall CoreInference ScanTypes
 SourceDiagnosticResult SourceDiagnosticSpine SourcePromiseState SourcePromiseCore SourcePromiseSyntax.
Import ListNotations BlockInstallation.
Unset Implicit Arguments.
Module SourcePromiseSpine.
Module R:=SourceDiagnosticResult.
Module S:=SourcePromiseState.
Module C:=SourcePromiseCore.
Module X:=SourcePromiseSyntax.
Definition defeqArg r d a ta ty:=if CoreInference.isEagerReduce a then C.defeqE r d ta ty else C.defeq r d ta ty.
Definition checkArg(full:bool)r d a ty:S.CheckCM unit:=if full then
 S.bind(C.infer r d a)(fun ta=>S.bind(defeqArg r d a ta ty)(fun ok=>
 if ok then S.ret tt else S.lift(R.fail Invalid ParameterMismatch(ScanTypes.bytes("application type mismatch"%string)))))else S.ret tt.
Fixpoint inferSpine full r d ty acc args:S.CheckCM Expr:=match args with
 |[]=>X.reverse ty acc 0
 |a::rest=>match ty with
 |EForall dom body=>S.bind(X.reverse dom acc 0)(fun dom'=>
 S.bind(checkArg full r d a dom')(fun _=>inferSpine full r d body(acc++[a])rest))
 |_=>S.bind(X.reverse ty acc 0)(fun ty'=>S.bind(C.whnf r d ty')(fun w=>match w with
 |EForall dom body=>S.bind(checkArg full r d a dom)(fun _=>inferSpine full r d body[a]rest)
 |_=>S.lift(R.fail Invalid FormerTelescope(ScanTypes.bytes("function expected"%string)))end))end end.
Theorem defeq_refines fe r q d a ta ty:C.Related fe r q->S.Same fe(defeqArg r d a ta ty)(SourceDiagnosticSpine.defeqArg q d a ta ty).
Proof. intro Same;unfold defeqArg,SourceDiagnosticSpine.defeqArg;destruct(CoreInference.isEagerReduce a);[apply(C.related_defeqE fe r q Same)|apply(C.related_defeq fe r q Same)]. Qed.
Theorem arg_refines fe full r q d a ty:C.Related fe r q->S.Same fe(checkArg full r d a ty)(SourceDiagnosticSpine.checkArg full q d a ty).
Proof.
 intro Same;unfold checkArg,SourceDiagnosticSpine.checkArg;destruct full;[|apply S.ret_same].
 apply S.bind_same;[apply(C.related_infer fe r q Same)|intro ta].
 apply S.bind_same;[apply defeq_refines;exact Same|intros[];intro s;reflexivity].
Qed.
Theorem spine_refines fe full r q d args:C.Related fe r q->forall ty acc,
 S.Same fe(inferSpine full r d ty acc args)(SourceDiagnosticSpine.inferSpine full q d ty acc args).
Proof.
 intro Same;induction args as[|a rest IH];intros ty acc;[apply X.reverse_same|].
 destruct ty;cbn[inferSpine SourceDiagnosticSpine.inferSpine].
 all:apply S.bind_same;[apply X.reverse_same|intro opened].
 all:try(apply S.bind_same;[apply arg_refines;exact Same|intro;apply IH]).
 all:apply S.bind_same;[apply(C.related_whnf fe r q Same)|intro w;destruct w;try(intro s;reflexivity)].
 all:apply S.bind_same;[apply arg_refines;exact Same|intro;apply IH].
Qed.
End SourcePromiseSpine.
Print Assumptions SourcePromiseSpine.spine_refines.
