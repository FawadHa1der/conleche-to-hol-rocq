(** Rich native/delta and projection self-tail equality loops. Internal
    exhaustion messages are distinct from level-comparison declines, and
    source operand/probe order is preserved. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall CoreDefEq CachedLazyNative CachedLazyLoop CachedLazyProjection
 ScanTypes SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticNative
 SourceDiagnosticEqualityBasics SourceDiagnosticDelta SourceDiagnosticHeadReduction.
Import ListNotations BlockInstallation CoreDefEq.
Unset Implicit Arguments.
Module SourceDiagnosticLazy.
Module R:=SourceDiagnosticResult.
Module S:=SourceDiagnosticState.
Module C:=SourceDiagnosticCore.
Module B:=SourceDiagnosticEqualityBasics.
Module D:=SourceDiagnosticDelta.
Module H:=SourceDiagnosticHeadReduction.
Local Opaque defeqLoopFuel.
Definition nativeI r fe d (fold:bool) a b(next:S.CheckCM DeltaStep):S.CheckCM DeltaStep:=
  S.bind(if fold then SourceDiagnosticNative.reduce r fe d a else S.ret None)(fun an=>match an with
  |Some a2=>S.bind(C.defeq r d a2 b)(fun v=>S.ret(CachedLazyNative.verdict v))
  |None=>S.bind(if fold then SourceDiagnosticNative.reduce r fe d b else S.ret None)(fun bn=>match bn with
    |Some b2=>S.bind(C.defeq r d a b2)(fun v=>S.ret(CachedLazyNative.verdict v))|None=>next end)end).
Definition stepI mode r fe d a b:S.CheckCM DeltaStep:=
  S.bind(B.defeqOffsetI r d a b)(fun off=>match off with
  |Some v=>S.ret(CachedLazyNative.verdict v)
  |None=>nativeI r fe d(CachedLazyLoop.foldGuard mode a b)a b(D.stepI mode r fe d a b)end).
Definition finishI(next:Expr->Expr->S.CheckCM LazyRes)a b q:=match q with
  |Cont a' b'=>next a' b'|Eq=>S.ret(Verdict true)|Diff=>S.ret(Verdict false)|Unknown=>S.ret(Stuck a b)end.
Fixpoint loopI mode r fe d budget a b:S.CheckCM LazyRes:=match budget with
  |0=>S.lift(R.fail Internal CoreWhnfLoopFuel(ScanTypes.bytes("fuel exhausted: defeq loop"%string)))
  |S n=>S.bind(stepI mode r fe d a b)(finishI(loopI mode r fe d n)a b)end.
Definition projectionFallback mode r fe d sn i a b:S.CheckCM bool:=
  S.bind(H.reduceProjCoreI mode r fe d sn i a)(fun x=>match x with
  |Some x=>S.bind(H.reduceProjCoreI mode r fe d sn i b)(fun y=>match y with
    |Some y=>C.defeq r d x y|None=>C.defeq r d a b end)
  |None=>C.defeq r d a b end).
Fixpoint projectionLoop mode r fe d sn i budget a b:S.CheckCM bool:=match budget with
  |0=>S.lift(R.fail Internal CoreWhnfLoopFuel(ScanTypes.bytes("fuel exhausted: lazy delta projection loop"%string)))
  |S n=>S.bind(D.stepI mode r fe d a b)(fun q=>match q with
    |Cont a' b'=>projectionLoop mode r fe d sn i n a' b'|Eq=>S.ret true|Diff|Unknown=>projectionFallback mode r fe d sn i a b end)end.
Definition pairI mode r fe d a b:S.CheckCM bool:=match a,b with
  |EProj s1 i1 e1,EProj s2 i2 e2=>if Name_eqb s1 s2&&(i1=?i2)then projectionLoop mode r fe d s1 i1 defeqLoopFuel e1 e2 else S.ret false
  |_,_=>S.ret false end.

Theorem native_refines r q fe d fold a b next old:C.Related r q->S.Refines next old->
 S.Refines(nativeI r fe d fold a b next)(CachedLazyNative.runI q fe d fold a b old).
Proof.
 intros Same Next;unfold nativeI,CachedLazyNative.runI.
 apply S.bind_refines;[destruct fold;[apply SourceDiagnosticNative.reduce_refines;exact Same|apply S.ret_refines]|intros[a2|]].
 - apply S.bind_refines;[apply(C.related_defeq r q Same)|intro;apply S.ret_refines].
 - apply S.bind_refines;[destruct fold;[apply SourceDiagnosticNative.reduce_refines;exact Same|apply S.ret_refines]|intros[b2|];[|exact Next]].
   apply S.bind_refines;[apply(C.related_defeq r q Same)|intro;apply S.ret_refines].
Qed.
Theorem step_refines mode r q fe d a b:C.Related r q->S.Refines(stepI mode r fe d a b)(CachedLazyLoop.stepI mode q fe d a b).
Proof.
 intro Same;unfold stepI,CachedLazyLoop.stepI;apply S.bind_refines;[apply B.offset_refines;exact Same|intros[v|];[apply S.ret_refines|]].
 apply native_refines;[exact Same|apply D.step_refines;exact Same].
Qed.
Theorem finish_refines next old a b result:(forall x y,S.Refines(next x y)(old x y))->
 S.Refines(finishI next a b result)(CachedLazyLoop.finishI old a b result).
Proof. intro Next;destruct result;try apply S.ret_refines;apply Next. Qed.
Theorem loop_refines mode r q fe d budget:C.Related r q->forall a b,
 S.Refines(loopI mode r fe d budget a b)(CachedLazyLoop.loopI mode q fe d budget a b).
Proof.
 intro Same;induction budget;intros a b;[intro s;reflexivity|].
 cbn[loopI CachedLazyLoop.loopI];apply S.bind_refines;[apply step_refines;exact Same|intro;apply finish_refines;exact IHbudget].
Qed.
Theorem projection_fallback_refines mode r q fe d sn i a b:C.Related r q->
 S.Refines(projectionFallback mode r fe d sn i a b)(CachedLazyProjection.fallbackI mode q fe d sn i a b).
Proof.
 intro Same;unfold projectionFallback,CachedLazyProjection.fallbackI;apply S.bind_refines;[apply H.projection_refines;exact Same|intros[x|];[|apply(C.related_defeq r q Same)]].
 apply S.bind_refines;[apply H.projection_refines;exact Same|intros[y|];apply(C.related_defeq r q Same)].
Qed.
Theorem projection_loop_refines mode r q fe d sn i budget:C.Related r q->forall a b,
 S.Refines(projectionLoop mode r fe d sn i budget a b)(CachedLazyProjection.loopI mode q fe d sn i budget a b).
Proof.
 intro Same;induction budget;intros a b;[intro s;reflexivity|].
 cbn[projectionLoop CachedLazyProjection.loopI];apply S.bind_refines;[apply D.step_refines;exact Same|intro result;destruct result;try apply S.ret_refines;try apply IHbudget;apply projection_fallback_refines;exact Same].
Qed.
Theorem pair_refines mode r q fe d a b:C.Related r q->S.Refines(pairI mode r fe d a b)(CachedLazyProjection.pairI mode q fe d a b).
Proof.
 intro Same;destruct a;try apply S.ret_refines;destruct b;try apply S.ret_refines.
 cbn[pairI CachedLazyProjection.pairI];destruct(Name_eqb n n1&&(n0=?n2));[apply projection_loop_refines;exact Same|apply S.ret_refines].
Qed.
End SourceDiagnosticLazy.
Print Assumptions SourceDiagnosticLazy.loop_refines.
Print Assumptions SourceDiagnosticLazy.pair_refines.
