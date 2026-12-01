(** Actual inference with deferred queries, including both full and IO
    grades. Source memo, diagnostic and query order are preserved. The
    recursive-slot relation is discharged by the complete core knot. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall SourceIndex CoreLiterals CachedIndexedInference CachedInferenceBody
 DisplayName ScanTypes SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticSyntax SourceDiagnosticProjection SourceDiagnosticStored SourceDiagnosticInference
 SourcePromiseQueryProgram SourcePromiseState SourcePromiseCore SourcePromiseSyntax SourcePromiseStored SourcePromiseSpine SourcePromiseBinders SourcePromiseProjection SourcePromiseGuardQueries.
Import ListNotations BlockInstallation.
Unset Implicit Arguments.
Module SourcePromiseInference.
Module R:=SourceDiagnosticResult.
Module S:=SourcePromiseState.
Module C:=SourcePromiseCore.
Module X:=SourcePromiseSyntax.
Definition peelFuel:=CachedInferenceBody.peelFuel.
Local Opaque peelFuel CachedInferenceBody.peelFuel.
Definition selected(full:bool)r:=if full then C.infer r else C.inferIO r.
Definition application full r d e:S.CheckCM Expr:=
  S.bind(selected full r d(getAppFn e))(fun tf=>SourcePromiseSpine.inferSpine full r d tf[](getAppArgs e)).
Definition projection full r d sn i pe:S.CheckCM Expr:=
  S.bind(selected full r d pe)(fun te=>S.bind(C.whnf r d te)(fun te'=>
    SourcePromiseProjection.projection sn i pe te')).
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
Definition constant n us:S.CheckCM Expr:=S.bind(S.constant n)(fun found=>match found with
 |None=>S.lift(SourceDiagnosticProjection.unknown n)
 |Some ci=>if Nat.eqb(List.length us)(List.length(cv_lparams(toConstantVal ci)))then SourcePromiseStored.types n us
 else S.lift(R.fail Invalid ContainerLevels(ScanTypes.bytes("incorrect number of universe levels for "%string)++DisplayName.render n))end).
Definition natural:S.CheckCM Expr:=S.bind(S.reads SourcePromiseGuardQueries.natSupport)(fun supported=>if supported then S.ret(EConst natName[])
 else S.lift(R.fail Invalid UnresolvedConstant(ScanTypes.bytes("Nat literal without the Nat basis declarations"%string)))).
Definition stringLiteral:S.CheckCM Expr:=S.bind(S.reads SourcePromiseGuardQueries.strSupport)(fun supported=>if supported then S.ret(EConst CoreLiterals.CoreLiterals.stringName[])
 else S.lift(R.fail Unsupported UnresolvedConstant(ScanTypes.bytes("string literals before the String support declarations"%string)))).
Definition body(full:bool)peel r d e:S.CheckCM Expr:=match e with
  |ESort u=>S.ret(ESort(LSucc u))
  |EFVar i ty=>if Nat.ltb i d then S.ret ty else S.lift(R.fail Invalid FreeVariable(ScanTypes.bytes("free variable out of scope"%string)))
  |EConst n us=>constant n us
  |ELit(LitNat _)=>natural
  |ELit(LitStr _)=>stringLiteral
  |ELam ty b=>if full then SourcePromiseBinders.lambda r peel d ty b else ioLambda r d ty b
  |EForall ty b=>if full then SourcePromiseBinders.pi r peel d ty b else ioPi r d ty b
  |EApp _ _=>application full r d e
  |EProj sn i pe=>projection full r d sn i pe
  |ELet ty v b=>letValue full r d ty v b
  |EBVar _=>S.lift(R.fail Unsupported CoreReductionUnsupported(ScanTypes.bytes("inferType beyond the supported fragment"%string))) end.
Definition inferBodyI:=body true peelFuel.
Definition inferBodyIOI:=body false peelFuel.

Theorem selected_refines fe full r q d e:C.Related fe r q->
 S.Same fe(selected full r d e)(SourceDiagnosticInference.selected full q d e).
Proof. intro Same;unfold selected,SourceDiagnosticInference.selected;destruct full;[apply(C.related_infer fe r q Same)|apply(C.related_inferIO fe r q Same)]. Qed.
Theorem application_refines fe full r q d e:C.Related fe r q->
 S.Same fe(application full r d e)(SourceDiagnosticInference.application full q d e).
Proof.
 intro Same;unfold application,SourceDiagnosticInference.application;apply S.bind_same;
 [apply selected_refines;exact Same|intro;apply SourcePromiseSpine.spine_refines;exact Same].
Qed.
Theorem projection_refines fe full r q d sn i pe:C.Related fe r q->
 S.Same fe(projection full r d sn i pe)(SourceDiagnosticInference.projection full q fe d sn i pe).
Proof.
 intro Same;unfold projection,SourceDiagnosticInference.projection;apply S.bind_same;[apply selected_refines;exact Same|intro te].
 apply S.bind_same;[apply(C.related_whnf fe r q Same)|intro te'].
 apply SourcePromiseProjection.same.
Qed.
Theorem let_refines fe full r q d ty v b:C.Related fe r q->
 S.Same fe(letValue full r d ty v b)(SourceDiagnosticInference.letValue full q d ty v b).
Proof.
 intro Same;unfold letValue,SourceDiagnosticInference.letValue.
 assert(Tail:S.Same fe(S.bind(X.inst1 b v 0)(selected full r d))
   (SourceDiagnosticState.bind(SourceDiagnosticSyntax.inst1 b v 0)(SourceDiagnosticInference.selected full q d))).
 { apply S.bind_same;[apply X.inst1_same|intro;apply selected_refines;exact Same]. }
 destruct full;[|exact Tail].
 apply S.bind_same;[apply(C.related_infer fe r q Same)|intro tty].
 apply S.bind_same;[apply C.sort_same;exact Same|intro].
 apply S.bind_same;[apply(C.related_infer fe r q Same)|intro tv].
 apply S.bind_same;[apply(C.related_defeq fe r q Same)|intros[];[exact Tail|intro s;reflexivity]].
Qed.
Theorem io_lambda_refines fe r q d ty b:C.Related fe r q->
 S.Same fe(ioLambda r d ty b)(SourceDiagnosticInference.ioLambda q d ty b).
Proof.
 intro Same;unfold ioLambda,SourceDiagnosticInference.ioLambda.
 apply S.bind_same;[apply X.inst1_same|intro ob].
 apply S.bind_same;[apply(C.related_inferIO fe r q Same)|intro bt].
 apply S.bind_same;[apply X.abstract1_same|intro;apply S.ret_same].
Qed.
Theorem io_pi_refines fe r q d ty b:C.Related fe r q->
 S.Same fe(ioPi r d ty b)(SourceDiagnosticInference.ioPi q d ty b).
Proof.
 intro Same;unfold ioPi,SourceDiagnosticInference.ioPi.
 apply S.bind_same;[apply(C.related_inferIO fe r q Same)|intro tty].
 apply S.bind_same;[apply C.sort_same;exact Same|intro u].
 apply S.bind_same;[apply X.inst1_same|intro ob].
 apply S.bind_same;[apply(C.related_inferIO fe r q Same)|intro bt].
 apply S.bind_same;[apply C.sort_same;exact Same|intro;apply S.ret_same].
Qed.
Theorem constant_same fe n us:S.Same fe(constant n us)
 (match SourceIndex.find fe n with
 |None=>SourceDiagnosticState.lift(SourceDiagnosticProjection.unknown n)
 |Some ci=>if Nat.eqb(List.length us)(List.length(cv_lparams(toConstantVal ci)))then SourceDiagnosticStored.types fe n us
 else SourceDiagnosticState.lift(R.fail Invalid ContainerLevels(ScanTypes.bytes("incorrect number of universe levels for "%string)++DisplayName.render n))end).
Proof.
 change(S.Same fe(constant n us)(SourceDiagnosticState.bind(SourceDiagnosticState.ret(SourceIndex.find fe n))(fun found=>match found with
 |None=>SourceDiagnosticState.lift(SourceDiagnosticProjection.unknown n)
 |Some ci=>if Nat.eqb(List.length us)(List.length(cv_lparams(toConstantVal ci)))then SourceDiagnosticStored.types fe n us
 else SourceDiagnosticState.lift(R.fail Invalid ContainerLevels(ScanTypes.bytes("incorrect number of universe levels for "%string)++DisplayName.render n))end))).
 unfold constant;apply S.bind_same;[apply S.constant_same|intros[ci|];[|apply S.lift_same]].
 destruct(Nat.eqb(List.length us)(List.length(cv_lparams(toConstantVal ci))));[apply SourcePromiseStored.types_same|apply S.lift_same].
Qed.
Theorem natural_same fe:S.Same fe natural(if CachedIndexedInference.natLitSupportedF fe then SourceDiagnosticState.ret(EConst natName[])
 else SourceDiagnosticState.lift(R.fail Invalid UnresolvedConstant(ScanTypes.bytes("Nat literal without the Nat basis declarations"%string)))).
Proof.
 rewrite<-SourcePromiseGuardQueries.nat_exact.
 change(S.Same fe natural(SourceDiagnosticState.bind(SourceDiagnosticState.ret(SourcePromiseQueryProgram.interpret bool SourcePromiseGuardQueries.natSupport(SourceIndex.find fe)(SourceIndex.rawTable fe)))
 (fun supported=>if supported then SourceDiagnosticState.ret(EConst natName[])else SourceDiagnosticState.lift(R.fail Invalid UnresolvedConstant(ScanTypes.bytes("Nat literal without the Nat basis declarations"%string)))))).
 unfold natural;apply S.bind_same;[apply S.reads_same|intros[];[apply S.ret_same|apply S.lift_same]].
Qed.
Theorem string_same fe:S.Same fe stringLiteral(if CachedIndexedInference.strLitSupportedF fe then SourceDiagnosticState.ret(EConst CoreLiterals.CoreLiterals.stringName[])
 else SourceDiagnosticState.lift(R.fail Unsupported UnresolvedConstant(ScanTypes.bytes("string literals before the String support declarations"%string)))).
Proof.
 rewrite<-SourcePromiseGuardQueries.str_exact.
 change(S.Same fe stringLiteral(SourceDiagnosticState.bind(SourceDiagnosticState.ret(SourcePromiseQueryProgram.interpret bool SourcePromiseGuardQueries.strSupport(SourceIndex.find fe)(SourceIndex.rawTable fe)))
 (fun supported=>if supported then SourceDiagnosticState.ret(EConst CoreLiterals.CoreLiterals.stringName[])else SourceDiagnosticState.lift(R.fail Unsupported UnresolvedConstant(ScanTypes.bytes("string literals before the String support declarations"%string)))))).
 unfold stringLiteral;apply S.bind_same;[apply S.reads_same|intros[];[apply S.ret_same|apply S.lift_same]].
Qed.
Theorem body_same fe full peel r q d e:C.Related fe r q->
 S.Same fe(body full peel r d e)(SourceDiagnosticInference.body full peel q fe d e).
Proof.
 intro Same;destruct e;cbn[body SourceDiagnosticInference.body].
 - apply S.lift_same.
 - destruct(Nat.ltb n d);[apply S.ret_same|apply S.lift_same].
 - apply S.ret_same.
 - apply constant_same.
 - apply application_refines;exact Same.
 - destruct full;[apply SourcePromiseBinders.lambda_refines|apply io_lambda_refines];exact Same.
 - destruct full;[apply SourcePromiseBinders.pi_refines|apply io_pi_refines];exact Same.
 - apply let_refines;exact Same.
 - destruct l;[apply natural_same|apply string_same].
 - apply projection_refines;exact Same.
Qed.
End SourcePromiseInference.
Print Assumptions SourcePromiseInference.body_same.
