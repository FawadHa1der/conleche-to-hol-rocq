(** Complete actual cached inference bodies. The full grade uses the
    telescope optimizations; the hereditary IO grade uses chained binders,
    unchecked application arguments and unchecked let annotations/values.
    The projection guards retain the source's distinct failure categories. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall SourceIndex CoreInference CachedState
  CachedCoreCalls CachedStored CachedPrimitiveSyntax CachedInferenceSpine
  CachedBinderInference CachedBinderFront CachedIndexedInference.
Import ListNotations.
Unset Implicit Arguments.
Module CachedInferenceBody.
Import BlockInstallation CachedState CachedCoreCalls.
Definition peelFuel:=16777216.
Local Opaque peelFuel.
Definition selected(full:bool)r:=if full then infer r else inferIO r.
Definition liftResult{A}(result:Result A):CheckCM A:=fun s=>bind result(fun a=>ret(a,s)).
Definition application full r d e:CheckCM Expr:=
  bindC(selected full r d(getAppFn e))(fun tf=>CachedInferenceSpine.inferSpine full r d tf[](getAppArgs e)).
Definition projection full r fe d sn i pe:CheckCM Expr:=
  bindC(selected full r d pe)(fun te=>bindC(whnf r d te)(fun te'=>
    liftResult(CachedIndexedInference.projection fe sn i pe te'))).
Definition letValue(full:bool)r d ty v b:CheckCM Expr:=
  let tail:=bindC(CachedPrimitiveSyntax.inst1M b v 0)(selected full r d)in
  if full then bindC(infer r d ty)(fun tty=>
    bindC(CachedBinderInference.ensureSortI r d tty)(fun _=>
    bindC(infer r d v)(fun tv=>bindC(defeq r d tv ty)(fun ok=>
      if ok then tail else fun _=>fail Invalid ParameterMismatch))))else tail.
Definition ioLambda r d ty b:CheckCM Expr:=
  bindC(CachedPrimitiveSyntax.inst1M b(EFVar d ty)0)(fun ob=>
  bindC(inferIO r(S d)ob)(fun bt=>bindC(CachedPrimitiveSyntax.abstract1M bt d)(fun ba=>retC(EForall ty ba)))).
Definition ioPi r d ty b:CheckCM Expr:=
  bindC(inferIO r d ty)(fun tty=>bindC(CachedBinderInference.ensureSortI r d tty)(fun u=>
  bindC(CachedPrimitiveSyntax.inst1M b(EFVar d ty)0)(fun ob=>
  bindC(inferIO r(S d)ob)(fun bt=>bindC(CachedBinderInference.ensureSortI r(S d)bt)(fun v=>retC(ESort(LIMax u v))))))).
Definition body(full:bool)peel r fe d e:CheckCM Expr:=match e with
  |ESort u=>retC(ESort(LSucc u))
  |EFVar i ty=>if Nat.ltb i d then retC ty else fun _=>fail Invalid FreeVariable
  |EConst n us=>match SourceIndex.find fe n with
    |None=>liftResult(CoreInference.unknownConstError n)
    |Some ci=>if Nat.eqb(length us)(length(cv_lparams(toConstantVal ci)))then CachedStored.constTyAtM fe n us
      else fun _=>fail Invalid ContainerLevels end
  |ELit(LitNat _)=>if CachedIndexedInference.natLitSupportedF fe then retC(EConst natName[])
    else fun _=>fail Invalid UnresolvedConstant
  |ELit(LitStr _)=>if CachedIndexedInference.strLitSupportedF fe then retC(EConst CoreLiterals.CoreLiterals.stringName[])
    else fun _=>fail Unsupported UnresolvedConstant
  |ELam ty b=>if full then CachedBinderFront.lambda r peel d ty b else ioLambda r d ty b
  |EForall ty b=>if full then CachedBinderFront.pi r peel d ty b else ioPi r d ty b
  |EApp _ _=>application full r d e
  |EProj sn i pe=>projection full r fe d sn i pe
  |ELet ty v b=>letValue full r d ty v b
  |EBVar _=>fun _=>fail Unsupported CoreReductionUnsupported end.
Definition inferBodyI:=body true peelFuel.
Definition inferBodyIOI:=body false peelFuel.
Theorem io_let:forall r fe d ty v b s,inferBodyIOI r fe d(ELet ty v b)s=
  inferIO r d(instantiate1 b v 0)s.
Proof. intros;cbn[inferBodyIOI body letValue selected];unfold bindC;rewrite CachedPrimitiveSyntax.inst1_wrapper;reflexivity. Qed.
Theorem io_lambda:forall r fe d ty b s,inferBodyIOI r fe d(ELam ty b)s=
  bindC(inferIO r(S d)(instantiate1 b(EFVar d ty)0))(fun bt=>retC(EForall ty(abstract1 bt d 0)))s.
Proof.
  intros;cbn[inferBodyIOI body];unfold ioLambda,bindC;rewrite CachedPrimitiveSyntax.inst1_wrapper;cbn[bind ret fst snd].
  destruct(inferIO r(S d)(instantiate1 b(EFVar d ty)0)s)as[error|[bt post]];[reflexivity|].
  cbn[bind ret fst snd];rewrite CachedPrimitiveSyntax.abstract1_wrapper;reflexivity.
Qed.
End CachedInferenceBody.
Print Assumptions CachedInferenceBody.io_let.
Print Assumptions CachedInferenceBody.io_lambda.
