(** Complete source diagnostic inference bodies, including the distinct
    full and hereditary IO grades. Recursive slot correspondence is local
    and pointwise, to be discharged by the complete recursive knot. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall SourceIndex CoreLiterals CachedState CachedPrimitiveSyntax CachedIndexedInference CachedInferenceBody
 DisplayName ScanTypes SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticCore
 SourceDiagnosticSyntax SourceDiagnosticStored SourceDiagnosticSpine SourceDiagnosticBinders
 SourceDiagnosticProjection.
Import ListNotations BlockInstallation.
Unset Implicit Arguments.
Module SourceDiagnosticInference.
Module R:=SourceDiagnosticResult.
Module S:=SourceDiagnosticState.
Module C:=SourceDiagnosticCore.
Module X:=SourceDiagnosticSyntax.
Definition peelFuel:=CachedInferenceBody.peelFuel.
Local Opaque peelFuel CachedInferenceBody.peelFuel.
Definition selected(full:bool)r:=if full then C.infer r else C.inferIO r.
Definition application full r d e:S.CheckCM Expr:=
  S.bind(selected full r d(getAppFn e))(fun tf=>SourceDiagnosticSpine.inferSpine full r d tf[](getAppArgs e)).
Definition projection full r fe d sn i pe:S.CheckCM Expr:=
  S.bind(selected full r d pe)(fun te=>S.bind(C.whnf r d te)(fun te'=>
    S.lift(SourceDiagnosticProjection.projection fe sn i pe te'))).
Definition letValue(full:bool)r d ty v b:S.CheckCM Expr:=
  let tail:=S.bind(X.inst1 b v 0)(selected full r d)in
  if full then S.bind(C.infer r d ty)(fun tty=>
    S.bind(C.ensureSort r d tty)(fun _=>
    S.bind(C.infer r d v)(fun tv=>S.bind(C.defeq r d tv ty)(fun ok=>
      if ok then tail else S.lift(R.fail Invalid ParameterMismatch(ScanTypes.bytes("let value type mismatch"%string)))))))else tail.
Definition ioLambda r d ty b:S.CheckCM Expr:=
  S.bind(X.inst1 b(EFVar d ty)0)(fun ob=>
  S.bind(C.inferIO r(S d)ob)(fun bt=>S.bind(X.abstract1 bt d)(fun ba=>S.ret(EForall ty ba)))).
Definition ioPi r d ty b:S.CheckCM Expr:=
  S.bind(C.inferIO r d ty)(fun tty=>S.bind(C.ensureSort r d tty)(fun u=>
  S.bind(X.inst1 b(EFVar d ty)0)(fun ob=>
  S.bind(C.inferIO r(S d)ob)(fun bt=>S.bind(C.ensureSort r(S d)bt)(fun v=>S.ret(ESort(LIMax u v))))))).
Definition body(full:bool)peel r fe d e:S.CheckCM Expr:=match e with
  |ESort u=>S.ret(ESort(LSucc u))
  |EFVar i ty=>if Nat.ltb i d then S.ret ty else S.lift(R.fail Invalid FreeVariable(ScanTypes.bytes("free variable out of scope"%string)))
  |EConst n us=>match SourceIndex.find fe n with
    |None=>S.lift(SourceDiagnosticProjection.unknown n)
    |Some ci=>if Nat.eqb(List.length us)(List.length(cv_lparams(toConstantVal ci)))then SourceDiagnosticStored.types fe n us
      else S.lift(R.fail Invalid ContainerLevels(ScanTypes.bytes("incorrect number of universe levels for "%string)++DisplayName.render n)) end
  |ELit(LitNat _)=>if CachedIndexedInference.natLitSupportedF fe then S.ret(EConst natName[])
    else S.lift(R.fail Invalid UnresolvedConstant(ScanTypes.bytes("Nat literal without the Nat basis declarations"%string)))
  |ELit(LitStr _)=>if CachedIndexedInference.strLitSupportedF fe then S.ret(EConst CoreLiterals.CoreLiterals.stringName[])
    else S.lift(R.fail Unsupported UnresolvedConstant(ScanTypes.bytes("string literals before the String support declarations"%string)))
  |ELam ty b=>if full then SourceDiagnosticBinders.lambda r peel d ty b else ioLambda r d ty b
  |EForall ty b=>if full then SourceDiagnosticBinders.pi r peel d ty b else ioPi r d ty b
  |EApp _ _=>application full r d e
  |EProj sn i pe=>projection full r fe d sn i pe
  |ELet ty v b=>letValue full r d ty v b
  |EBVar _=>S.lift(R.fail Unsupported CoreReductionUnsupported(ScanTypes.bytes("inferType beyond the supported fragment"%string))) end.
Definition inferBodyI:=body true peelFuel.
Definition inferBodyIOI:=body false peelFuel.

Theorem selected_refines full r q d e:C.Related r q->
 S.Refines(selected full r d e)(CachedInferenceBody.selected full q d e).
Proof. intro Same;unfold selected,CachedInferenceBody.selected;destruct full;[apply(C.related_infer r q Same)|apply(C.related_inferIO r q Same)]. Qed.
Theorem application_refines full r q d e:C.Related r q->
 S.Refines(application full r d e)(CachedInferenceBody.application full q d e).
Proof.
 intro Same;unfold application,CachedInferenceBody.application;apply S.bind_refines;
 [apply selected_refines;exact Same|intro;apply SourceDiagnosticSpine.spine_refines;exact Same].
Qed.
Theorem projection_refines full r q fe d sn i pe:C.Related r q->
 S.Refines(projection full r fe d sn i pe)(CachedInferenceBody.projection full q fe d sn i pe).
Proof.
 intro Same;unfold projection,CachedInferenceBody.projection;apply S.bind_refines;[apply selected_refines;exact Same|intro te].
 apply S.bind_refines;[apply(C.related_whnf r q Same)|intro te'].
 intro s;unfold S.erase,S.lift,CachedInferenceBody.liftResult;rewrite R.erase_bind,SourceDiagnosticProjection.erasure;reflexivity.
Qed.
Theorem let_refines full r q d ty v b:C.Related r q->
 S.Refines(letValue full r d ty v b)(CachedInferenceBody.letValue full q d ty v b).
Proof.
 intro Same;unfold letValue,CachedInferenceBody.letValue.
 assert(Tail:S.Refines(S.bind(X.inst1 b v 0)(selected full r d))
   (CachedState.bindC(CachedPrimitiveSyntax.CachedPrimitiveSyntax.inst1M b v 0)(CachedInferenceBody.selected full q d))).
 { apply S.bind_refines;[apply X.inst1_refines|intro;apply selected_refines;exact Same]. }
 destruct full;[|exact Tail].
 apply S.bind_refines;[apply(C.related_infer r q Same)|intro tty].
 apply S.bind_refines;[apply C.sort_refines;exact Same|intro].
 apply S.bind_refines;[apply(C.related_infer r q Same)|intro tv].
 apply S.bind_refines;[apply(C.related_defeq r q Same)|intros[];[exact Tail|intro s;reflexivity]].
Qed.
Theorem io_lambda_refines r q d ty b:C.Related r q->
 S.Refines(ioLambda r d ty b)(CachedInferenceBody.ioLambda q d ty b).
Proof.
 intro Same;unfold ioLambda,CachedInferenceBody.ioLambda.
 apply S.bind_refines;[apply X.inst1_refines|intro ob].
 apply S.bind_refines;[apply(C.related_inferIO r q Same)|intro bt].
 apply S.bind_refines;[apply X.abstract1_refines|intro;apply S.ret_refines].
Qed.
Theorem io_pi_refines r q d ty b:C.Related r q->
 S.Refines(ioPi r d ty b)(CachedInferenceBody.ioPi q d ty b).
Proof.
 intro Same;unfold ioPi,CachedInferenceBody.ioPi.
 apply S.bind_refines;[apply(C.related_inferIO r q Same)|intro tty].
 apply S.bind_refines;[apply C.sort_refines;exact Same|intro u].
 apply S.bind_refines;[apply X.inst1_refines|intro ob].
 apply S.bind_refines;[apply(C.related_inferIO r q Same)|intro bt].
 apply S.bind_refines;[apply C.sort_refines;exact Same|intro;apply S.ret_refines].
Qed.
Theorem body_refines full peel r q fe d e:C.Related r q->
 S.Refines(body full peel r fe d e)(CachedInferenceBody.body full peel q fe d e).
Proof.
 intro Same;destruct e;cbn[body CachedInferenceBody.body].
 - intro s;reflexivity.
 - destruct(Nat.ltb n d);intro s;reflexivity.
 - apply S.ret_refines.
 - destruct(SourceIndex.find fe n)as[ci|].
   + destruct(Nat.eqb(List.length l)(List.length(cv_lparams(toConstantVal ci))));[apply SourceDiagnosticStored.types_refine|intro s;reflexivity].
   + intro s;unfold S.erase,S.lift,CachedInferenceBody.liftResult;rewrite R.erase_bind,SourceDiagnosticProjection.unknown_erasure;reflexivity.
 - apply application_refines;exact Same.
 - destruct full;[apply SourceDiagnosticBinders.lambda_refines|apply io_lambda_refines];exact Same.
 - destruct full;[apply SourceDiagnosticBinders.pi_refines|apply io_pi_refines];exact Same.
 - apply let_refines;exact Same.
 - destruct l;cbn[body CachedInferenceBody.body];
   [destruct(CachedIndexedInference.CachedIndexedInference.natLitSupportedF fe)|destruct(CachedIndexedInference.CachedIndexedInference.strLitSupportedF fe)];intro s;reflexivity.
 - apply projection_refines;exact Same.
Qed.
End SourceDiagnosticInference.
Print Assumptions SourceDiagnosticInference.body_refines.
