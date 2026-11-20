(** Application inference retains the exact argument-mismatch and missing
    function diagnostics. The full grade infers and compares each argument;
    the IO grade omits those queries. Eager arguments select the eager slot. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import Syntax BlockInstall CoreInference CachedInferenceSpine
 ScanTypes SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticSyntax.
Import ListNotations BlockInstallation.
Unset Implicit Arguments.
Module SourceDiagnosticSpine.
Module R:=SourceDiagnosticResult.
Module S:=SourceDiagnosticState.
Module C:=SourceDiagnosticCore.
Module X:=SourceDiagnosticSyntax.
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
Theorem defeq_refines r q d a ta ty:C.Related r q->S.Refines(defeqArg r d a ta ty)(CachedInferenceSpine.defeqArgI q d a ta ty).
Proof. intro Same;unfold defeqArg,CachedInferenceSpine.defeqArgI;destruct(CoreInference.isEagerReduce a);[apply(C.related_defeqE r q Same)|apply(C.related_defeq r q Same)]. Qed.
Theorem arg_refines full r q d a ty:C.Related r q->S.Refines(checkArg full r d a ty)(CachedInferenceSpine.checkArgI full q d a ty).
Proof.
 intro Same;unfold checkArg,CachedInferenceSpine.checkArgI;destruct full;[|apply S.ret_refines].
 apply S.bind_refines;[apply(C.related_infer r q Same)|intro ta].
 apply S.bind_refines;[apply defeq_refines;exact Same|intros[];intro s;reflexivity].
Qed.
Theorem spine_refines full r q d args:C.Related r q->forall ty acc,
 S.Refines(inferSpine full r d ty acc args)(CachedInferenceSpine.inferSpine full q d ty acc args).
Proof.
 intro Same;induction args as[|a rest IH];intros ty acc;[apply X.reverse_refines|].
 destruct ty;cbn[inferSpine CachedInferenceSpine.inferSpine].
 all:apply S.bind_refines;[apply X.reverse_refines|intro opened].
 all:try(apply S.bind_refines;[apply arg_refines;exact Same|intro;apply IH]).
 all:apply S.bind_refines;[apply(C.related_whnf r q Same)|intro w;destruct w;try(intro s;reflexivity)].
 all:apply S.bind_refines;[apply arg_refines;exact Same|intro;apply IH].
Qed.
End SourceDiagnosticSpine.
Print Assumptions SourceDiagnosticSpine.spine_refines.
