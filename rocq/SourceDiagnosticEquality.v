(** Complete rich definitional-equality body. All recursive diagnostics,
    cache successors, normalization grades, short circuits and self-tail
    fuel errors are retained. The recursive knot discharges slot relatedness. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax CoreLiteralGuards CoreDefEq CachedPairNormalization CachedEqualityTail CachedEqualityBody
 SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticEqualityBasics SourceDiagnosticQuick SourceDiagnosticStructures SourceDiagnosticLazy SourceDiagnosticStuck.
Import CoreLiteralGuards CoreDefEq.
Unset Implicit Arguments.
Module SourceDiagnosticEquality.
Module S:=SourceDiagnosticState.
Module C:=SourceDiagnosticCore.
Module Q:=SourceDiagnosticQuick.
Module F:=SourceDiagnosticStructures.
Module L:=SourceDiagnosticLazy.
Local Opaque defeqLoopFuel.
Definition normalizePair r cheap d(next:Expr->Expr->S.CheckCM bool)a b:S.CheckCM bool:=
  S.bind(C.whnfCore r cheap d a)(fun a'=>
  S.bind(C.whnfCore r cheap d b)(fun b'=>next a' b')).
Definition afterI mode r fe d a b a2 b2:=if eqExpr a2 a&&eqExpr b2 b then
  SourceDiagnosticStuck.stuckI mode r fe d a b else C.defeq r d a2 b2.
Definition fallbackI mode r fe d a b:=if negb(headIsProj a)&&negb(headIsProj b)then
  SourceDiagnosticStuck.stuckI mode r fe d a b else normalizePair r false d(afterI mode r fe d a b)a b.
Definition tailI mode r fe d a b:=F.orElseI(L.pairI mode r fe d a b)(fallbackI mode r fe d a b).
Definition lazyI mode r fe d a b:S.CheckCM bool:=S.bind(L.loopI mode r fe d defeqLoopFuel a b)(fun lr=>
  match lr with Verdict v=>S.ret v|Stuck a1 b1=>tailI mode r fe d a1 b1 end).
Definition normalizedI mode r fe d a b:=Q.runI mode r d a b(lazyI mode r fe d a b).
Definition normalizeI mode r fe d a b:=normalizePair r true d(normalizedI mode r fe d)a b.
Definition propI mode r fe d a b:=F.orElseI(F.propI r fe d a b)(normalizeI mode r fe d a b).
Definition frontI mode r fe d a b:=Q.runI mode r d a b(propI mode r fe d a b).
Definition boolI mode r d a b:=if isBoolTrue b&&(eager mode||negb(hasFvar a))then SourceDiagnosticEqualityBasics.boolTrueShortcutI r d a else S.ret false.
Definition bodyI mode r fe d a b:=if eqExpr a b then S.ret true else F.orElseI(boolI mode r d a b)(frontI mode r fe d a b).

Theorem pair_refines r q cheap d next old a b:C.Related r q->
 (forall x y,S.Refines(next x y)(old x y))->S.Refines(normalizePair r cheap d next a b)(CachedPairNormalization.runI q cheap d old a b).
Proof.
 intros Same Next;unfold normalizePair,CachedPairNormalization.runI;apply S.bind_refines;[apply(C.related_whnfCore r q Same)|intro a2].
 apply S.bind_refines;[apply(C.related_whnfCore r q Same)|intro;apply Next].
Qed.
Theorem after_refines mode r q fe d a b a2 b2:C.Related r q->S.Refines(afterI mode r fe d a b a2 b2)(CachedEqualityTail.afterI mode q fe d a b a2 b2).
Proof.
 intro Same;unfold afterI,CachedEqualityTail.afterI;destruct(eqExpr a2 a&&eqExpr b2 b);[apply SourceDiagnosticStuck.stuck_refines;exact Same|apply(C.related_defeq r q Same)].
Qed.
Theorem fallback_refines mode r q fe d a b:C.Related r q->S.Refines(fallbackI mode r fe d a b)(CachedEqualityTail.fallbackI mode q fe d a b).
Proof.
 intro Same;unfold fallbackI,CachedEqualityTail.fallbackI;destruct(negb(headIsProj a)&&negb(headIsProj b));[apply SourceDiagnosticStuck.stuck_refines;exact Same|].
 apply pair_refines;[exact Same|intros;apply after_refines;exact Same].
Qed.
Theorem tail_refines mode r q fe d a b:C.Related r q->S.Refines(tailI mode r fe d a b)(CachedEqualityTail.tailI mode q fe d a b).
Proof.
 intro Same;unfold tailI,CachedEqualityTail.tailI;apply F.or_refines;[apply L.pair_refines|apply fallback_refines];exact Same.
Qed.
Theorem lazy_refines mode r q fe d a b:C.Related r q->S.Refines(lazyI mode r fe d a b)(CachedEqualityBody.lazyI mode q fe d a b).
Proof.
 intro Same;unfold lazyI,CachedEqualityBody.lazyI;apply S.bind_refines;[apply L.loop_refines;exact Same|intro lr;destruct lr;[apply S.ret_refines|apply tail_refines;exact Same]].
Qed.
Theorem normalized_refines mode r q fe d a b:C.Related r q->S.Refines(normalizedI mode r fe d a b)(CachedEqualityBody.normalizedI mode q fe d a b).
Proof. intro Same;apply Q.run_refines;[exact Same|apply lazy_refines;exact Same]. Qed.
Theorem normalize_refines mode r q fe d a b:C.Related r q->S.Refines(normalizeI mode r fe d a b)(CachedEqualityBody.normalizeI mode q fe d a b).
Proof. intro Same;apply pair_refines;[exact Same|intros;apply normalized_refines;exact Same]. Qed.
Theorem prop_refines mode r q fe d a b:C.Related r q->S.Refines(propI mode r fe d a b)(CachedEqualityBody.propI mode q fe d a b).
Proof. intro Same;apply F.or_refines;[apply F.prop_refines|apply normalize_refines];exact Same. Qed.
Theorem front_refines mode r q fe d a b:C.Related r q->S.Refines(frontI mode r fe d a b)(CachedEqualityBody.frontI mode q fe d a b).
Proof. intro Same;apply Q.run_refines;[exact Same|apply prop_refines;exact Same]. Qed.
Theorem bool_refines mode r q d a b:C.Related r q->S.Refines(boolI mode r d a b)(CachedEqualityBody.boolI mode q d a b).
Proof.
 intro Same;unfold boolI,CachedEqualityBody.boolI;destruct(isBoolTrue b&&(eager mode||negb(hasFvar a)));[apply SourceDiagnosticEqualityBasics.bool_refines;exact Same|apply S.ret_refines].
Qed.
Theorem body_refines mode r q fe d a b:C.Related r q->S.Refines(bodyI mode r fe d a b)(CachedEqualityBody.bodyI mode q fe d a b).
Proof.
 intro Same;unfold bodyI,CachedEqualityBody.bodyI;destruct(eqExpr a b);[apply S.ret_refines|].
 apply F.or_refines;[apply bool_refines|apply front_refines];exact Same.
Qed.
End SourceDiagnosticEquality.
Print Assumptions SourceDiagnosticEquality.body_refines.
