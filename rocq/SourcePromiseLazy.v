(** Rich native/delta and projection self-tail equality loops. Internal
    exhaustion messages are distinct from level-comparison declines, and
    source operand/probe order is preserved. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall CoreDefEq CachedLazyNative CachedLazyLoop CachedLazyProjection
 ScanTypes SourceDiagnosticResult SourcePromiseState SourcePromiseCore SourcePromiseNative
 SourcePromiseEqualityBasics SourcePromiseDelta SourcePromiseHeadReduction SourceDiagnosticLazy.
Import ListNotations BlockInstallation CoreDefEq.
Unset Implicit Arguments.
Module SourcePromiseLazy.
Module R:=SourceDiagnosticResult.
Module S:=SourcePromiseState.
Module C:=SourcePromiseCore.
Module B:=SourcePromiseEqualityBasics.
Module D:=SourcePromiseDelta.
Module H:=SourcePromiseHeadReduction.
Local Opaque defeqLoopFuel.
Definition nativeI r d (fold:bool) a b(next:S.CheckCM DeltaStep):S.CheckCM DeltaStep:=
  S.bind(if fold then SourcePromiseNative.reduce r d a else S.ret None)(fun an=>match an with
  |Some a2=>S.bind(C.defeq r d a2 b)(fun v=>S.ret(CachedLazyNative.verdict v))
  |None=>S.bind(if fold then SourcePromiseNative.reduce r d b else S.ret None)(fun bn=>match bn with
    |Some b2=>S.bind(C.defeq r d a b2)(fun v=>S.ret(CachedLazyNative.verdict v))|None=>next end)end).
Definition stepI mode r d a b:S.CheckCM DeltaStep:=
  S.bind(B.defeqOffsetI r d a b)(fun off=>match off with
  |Some v=>S.ret(CachedLazyNative.verdict v)
  |None=>nativeI r d(CachedLazyLoop.foldGuard mode a b)a b(D.stepI mode r d a b)end).
Definition finishI(next:Expr->Expr->S.CheckCM LazyRes)a b q:=match q with
  |Cont a' b'=>next a' b'|Eq=>S.ret(Verdict true)|Diff=>S.ret(Verdict false)|Unknown=>S.ret(Stuck a b)end.
Fixpoint loopI mode r d budget a b:S.CheckCM LazyRes:=match budget with
  |0=>S.lift(R.fail Internal CoreWhnfLoopFuel(ScanTypes.bytes("fuel exhausted: defeq loop"%string)))
  |S n=>S.bind(stepI mode r d a b)(finishI(loopI mode r d n)a b)end.
Definition projectionFallback mode r d sn i a b:S.CheckCM bool:=
  S.bind(H.reduceProjCoreI mode r d sn i a)(fun x=>match x with
  |Some x=>S.bind(H.reduceProjCoreI mode r d sn i b)(fun y=>match y with
    |Some y=>C.defeq r d x y|None=>C.defeq r d a b end)
  |None=>C.defeq r d a b end).
Fixpoint projectionLoop mode r d sn i budget a b:S.CheckCM bool:=match budget with
  |0=>S.lift(R.fail Internal CoreWhnfLoopFuel(ScanTypes.bytes("fuel exhausted: lazy delta projection loop"%string)))
  |S n=>S.bind(D.stepI mode r d a b)(fun q=>match q with
    |Cont a' b'=>projectionLoop mode r d sn i n a' b'|Eq=>S.ret true|Diff|Unknown=>projectionFallback mode r d sn i a b end)end.
Definition pairI mode r d a b:S.CheckCM bool:=match a,b with
  |EProj s1 i1 e1,EProj s2 i2 e2=>if Name_eqb s1 s2&&(i1=?i2)then projectionLoop mode r d s1 i1 defeqLoopFuel e1 e2 else S.ret false
  |_,_=>S.ret false end.

Theorem native_refines r q fe d fold a b next old:C.Related fe r q->S.Same fe next old->
 S.Same fe(nativeI r d fold a b next)(SourceDiagnosticLazy.nativeI q fe d fold a b old).
Proof.
 intros Same Next;unfold nativeI,SourceDiagnosticLazy.nativeI.
 apply S.bind_same;[destruct fold;[apply SourcePromiseNative.same;exact Same|apply S.ret_same]|intros[a2|]].
 - apply S.bind_same;[apply(C.related_defeq fe r q Same)|intro;apply S.ret_same].
 - apply S.bind_same;[destruct fold;[apply SourcePromiseNative.same;exact Same|apply S.ret_same]|intros[b2|];[|exact Next]].
   apply S.bind_same;[apply(C.related_defeq fe r q Same)|intro;apply S.ret_same].
Qed.
Theorem step_refines mode r q fe d a b:C.Related fe r q->S.Same fe(stepI mode r d a b)(SourceDiagnosticLazy.stepI mode q fe d a b).
Proof.
 intro Same;unfold stepI,SourceDiagnosticLazy.stepI;apply S.bind_same;[apply B.offset_refines;exact Same|intros[v|];[apply S.ret_same|]].
 apply native_refines;[exact Same|apply D.step_same;exact Same].
Qed.
Theorem finish_refines fe next old a b result:(forall x y,S.Same fe(next x y)(old x y))->
 S.Same fe(finishI next a b result)(SourceDiagnosticLazy.finishI old a b result).
Proof. intro Next;destruct result;try apply S.ret_same;apply Next. Qed.
Theorem loop_refines mode r q fe d budget:C.Related fe r q->forall a b,
 S.Same fe(loopI mode r d budget a b)(SourceDiagnosticLazy.loopI mode q fe d budget a b).
Proof.
 intro Same;induction budget;intros a b;[intro s;reflexivity|].
 cbn[loopI SourceDiagnosticLazy.loopI];apply S.bind_same;[apply step_refines;exact Same|intro;apply finish_refines;exact IHbudget].
Qed.
Theorem projection_fallback_refines mode r q fe d sn i a b:C.Related fe r q->
 S.Same fe(projectionFallback mode r d sn i a b)(SourceDiagnosticLazy.projectionFallback mode q fe d sn i a b).
Proof.
 intro Same;unfold projectionFallback,SourceDiagnosticLazy.projectionFallback;apply S.bind_same;[apply H.projection_same;exact Same|intros[x|];[|apply(C.related_defeq fe r q Same)]].
 apply S.bind_same;[apply H.projection_same;exact Same|intros[y|];apply(C.related_defeq fe r q Same)].
Qed.
Theorem projection_loop_refines mode r q fe d sn i budget:C.Related fe r q->forall a b,
 S.Same fe(projectionLoop mode r d sn i budget a b)(SourceDiagnosticLazy.projectionLoop mode q fe d sn i budget a b).
Proof.
 intro Same;induction budget;intros a b;[intro s;reflexivity|].
 cbn[projectionLoop SourceDiagnosticLazy.projectionLoop];apply S.bind_same;[apply D.step_same;exact Same|intro result;destruct result;try apply S.ret_same;try apply IHbudget;apply projection_fallback_refines;exact Same].
Qed.
Theorem pair_refines mode r q fe d a b:C.Related fe r q->S.Same fe(pairI mode r d a b)(SourceDiagnosticLazy.pairI mode q fe d a b).
Proof.
 intro Same;destruct a;try apply S.ret_same;destruct b;try apply S.ret_same.
 cbn[pairI SourceDiagnosticLazy.pairI];destruct(Name_eqb n n1&&(n0=?n2));[apply projection_loop_refines;exact Same|apply S.ret_same].
Qed.
End SourcePromiseLazy.
Print Assumptions SourcePromiseLazy.loop_refines.
Print Assumptions SourcePromiseLazy.pair_refines.
