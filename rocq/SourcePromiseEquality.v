(** Complete rich definitional-equality body. All recursive diagnostics,
    cache successors, normalization grades, short circuits and self-tail
    fuel errors are retained. The recursive knot discharges slot relatedness. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax CoreLiteralGuards CoreDefEq CachedPairNormalization CachedEqualityTail CachedEqualityBody
 SourcePromiseState SourcePromiseCore SourcePromiseEqualityBasics SourcePromiseQuick SourcePromiseStructures SourcePromiseLazy SourcePromiseStuck SourceDiagnosticEquality.
Import CoreLiteralGuards CoreDefEq.
Unset Implicit Arguments.
Module SourcePromiseEquality.
Module S:=SourcePromiseState.
Module C:=SourcePromiseCore.
Module Q:=SourcePromiseQuick.
Module F:=SourcePromiseStructures.
Module L:=SourcePromiseLazy.
Local Opaque defeqLoopFuel.
Definition normalizePair r cheap d(next:Expr->Expr->S.CheckCM bool)a b:S.CheckCM bool:=
  S.bind(C.whnfCore r cheap d a)(fun a'=>
  S.bind(C.whnfCore r cheap d b)(fun b'=>next a' b')).
Definition afterI mode r d a b a2 b2:=if eqExpr a2 a&&eqExpr b2 b then
  SourcePromiseStuck.stuckI mode r d a b else C.defeq r d a2 b2.
Definition fallbackI mode r d a b:=if negb(headIsProj a)&&negb(headIsProj b)then
  SourcePromiseStuck.stuckI mode r d a b else normalizePair r false d(afterI mode r d a b)a b.
Definition tailI mode r d a b:=F.orElseI(L.pairI mode r d a b)(fallbackI mode r d a b).
Definition lazyI mode r d a b:S.CheckCM bool:=S.bind(L.loopI mode r d defeqLoopFuel a b)(fun lr=>
  match lr with Verdict v=>S.ret v|Stuck a1 b1=>tailI mode r d a1 b1 end).
Definition normalizedI mode r d a b:=Q.runI mode r d a b(lazyI mode r d a b).
Definition normalizeI mode r d a b:=normalizePair r true d(normalizedI mode r d)a b.
Definition propI mode r d a b:=F.orElseI(F.propI r d a b)(normalizeI mode r d a b).
Definition frontI mode r d a b:=Q.runI mode r d a b(propI mode r d a b).
Definition boolI mode r d a b:=if isBoolTrue b&&(eager mode||negb(hasFvar a))then SourcePromiseEqualityBasics.boolTrueShortcutI r d a else S.ret false.
Definition bodyI mode r d a b:=if eqExpr a b then S.ret true else F.orElseI(boolI mode r d a b)(frontI mode r d a b).

Theorem pair_refines fe r q cheap d next old a b:C.Related fe r q->
 (forall x y,S.Same fe(next x y)(old x y))->S.Same fe(normalizePair r cheap d next a b)(SourceDiagnosticEquality.normalizePair q cheap d old a b).
Proof.
 intros Same Next;unfold normalizePair,SourceDiagnosticEquality.normalizePair;apply S.bind_same;[apply(C.related_whnfCore fe r q Same)|intro a2].
 apply S.bind_same;[apply(C.related_whnfCore fe r q Same)|intro;apply Next].
Qed.
Theorem after_refines mode r q fe d a b a2 b2:C.Related fe r q->S.Same fe(afterI mode r d a b a2 b2)(SourceDiagnosticEquality.afterI mode q fe d a b a2 b2).
Proof.
 intro Same;unfold afterI,SourceDiagnosticEquality.afterI;destruct(eqExpr a2 a&&eqExpr b2 b);[apply SourcePromiseStuck.stuck_refines;exact Same|apply(C.related_defeq fe r q Same)].
Qed.
Theorem fallback_refines mode r q fe d a b:C.Related fe r q->S.Same fe(fallbackI mode r d a b)(SourceDiagnosticEquality.fallbackI mode q fe d a b).
Proof.
 intro Same;unfold fallbackI,SourceDiagnosticEquality.fallbackI;destruct(negb(headIsProj a)&&negb(headIsProj b));[apply SourcePromiseStuck.stuck_refines;exact Same|].
 apply pair_refines;[exact Same|intros;apply after_refines;exact Same].
Qed.
Theorem tail_refines mode r q fe d a b:C.Related fe r q->S.Same fe(tailI mode r d a b)(SourceDiagnosticEquality.tailI mode q fe d a b).
Proof.
 intro Same;unfold tailI,SourceDiagnosticEquality.tailI;apply F.or_refines;[apply L.pair_refines|apply fallback_refines];exact Same.
Qed.
Theorem lazy_refines mode r q fe d a b:C.Related fe r q->S.Same fe(lazyI mode r d a b)(SourceDiagnosticEquality.lazyI mode q fe d a b).
Proof.
 intro Same;unfold lazyI,SourceDiagnosticEquality.lazyI;apply S.bind_same;[apply L.loop_refines;exact Same|intro lr;destruct lr;[apply S.ret_same|apply tail_refines;exact Same]].
Qed.
Theorem normalized_refines mode r q fe d a b:C.Related fe r q->S.Same fe(normalizedI mode r d a b)(SourceDiagnosticEquality.normalizedI mode q fe d a b).
Proof. intro Same;apply Q.run_refines;[exact Same|apply lazy_refines;exact Same]. Qed.
Theorem normalize_refines mode r q fe d a b:C.Related fe r q->S.Same fe(normalizeI mode r d a b)(SourceDiagnosticEquality.normalizeI mode q fe d a b).
Proof. intro Same;apply pair_refines;[exact Same|intros;apply normalized_refines;exact Same]. Qed.
Theorem prop_refines mode r q fe d a b:C.Related fe r q->S.Same fe(propI mode r d a b)(SourceDiagnosticEquality.propI mode q fe d a b).
Proof. intro Same;apply F.or_refines;[apply F.prop_refines|apply normalize_refines];exact Same. Qed.
Theorem front_refines mode r q fe d a b:C.Related fe r q->S.Same fe(frontI mode r d a b)(SourceDiagnosticEquality.frontI mode q fe d a b).
Proof. intro Same;apply Q.run_refines;[exact Same|apply prop_refines;exact Same]. Qed.
Theorem bool_refines fe mode r q d a b:C.Related fe r q->S.Same fe(boolI mode r d a b)(SourceDiagnosticEquality.boolI mode q d a b).
Proof.
 intro Same;unfold boolI,SourceDiagnosticEquality.boolI;destruct(isBoolTrue b&&(eager mode||negb(hasFvar a)));[apply SourcePromiseEqualityBasics.bool_refines;exact Same|apply S.ret_same].
Qed.
Theorem body_refines mode r q fe d a b:C.Related fe r q->S.Same fe(bodyI mode r d a b)(SourceDiagnosticEquality.bodyI mode q fe d a b).
Proof.
 intro Same;unfold bodyI,SourceDiagnosticEquality.bodyI;destruct(eqExpr a b);[apply S.ret_same|].
 apply F.or_refines;[apply bool_refines|apply front_refines];exact Same.
Qed.
End SourcePromiseEquality.
Print Assumptions SourcePromiseEquality.body_refines.
