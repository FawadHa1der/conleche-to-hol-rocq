(** Local declaration/table pushes and rule overlays transport all six
    query-core entries. Recursive checks see their actual historical local
    view; only unresolved external reads reach the base promise query. *)
From ConLeche Require Import Syntax SourceIndex SourceIndexBelow SourceDiagnosticCore SourceDiagnosticExecutable
 SourcePromiseQueryProgram SourcePromiseState SourcePromiseCore SourcePromiseExecutable
 SourcePromiseLocalIndex SourcePromiseLocalQueries SourcePromiseOverlayQueries.
Unset Implicit Arguments.
Module SourcePromiseCoreViews.
Module Q:=SourcePromiseQueryProgram.
Module S:=SourcePromiseState.
Module C:=SourcePromiseCore.
Definition transform(translate:forall A,Q.Program A->Q.Program A)(r:C.CoreFns):C.CoreFns:=C.mkCoreFns
 (fun cheap d e cache=>translate _ (C.whnfCore r cheap d e cache))
 (fun d e cache=>translate _ (C.whnf r d e cache))
 (fun d e cache=>translate _ (C.infer r d e cache))
 (fun d a b cache=>translate _ (C.defeq r d a b cache))
 (fun d a b cache=>translate _ (C.defeqE r d a b cache))
 (fun d e cache=>translate _ (C.inferIO r d e cache)).
Theorem related translate fe shifted r q:
 (forall A program,Q.interpret A(translate A program)(SourceIndex.find fe)(SourceIndex.rawTable fe)=
 Q.interpret A program(SourceIndex.find shifted)(SourceIndex.rawTable shifted))->
 C.Related shifted r q->C.Related fe(transform translate r)q.
Proof.
 intros Reads Same;constructor;intros;intro cache;unfold S.interpret;cbn[transform C.whnfCore C.whnf C.infer C.defeq C.defeqE C.inferIO].
 all:rewrite Reads.
 - apply(C.related_whnfCore shifted r q Same).
 - apply(C.related_whnf shifted r q Same).
 - apply(C.related_infer shifted r q Same).
 - apply(C.related_defeq shifted r q Same).
 - apply(C.related_defeqE shifted r q Same).
 - apply(C.related_inferIO shifted r q Same).
Qed.
Definition pushed r added:=transform(fun A program=>SourcePromiseLocalQueries.pushed A added program)r.
Definition tables r items:=transform(fun A program=>SourcePromiseLocalQueries.withTables A items program)r.
Definition overlaid r added:=transform(fun A program=>SourcePromiseOverlayQueries.withOverlay A added program)r.
Theorem pushed_related fe added r q:SourceIndexBelow.Below fe->
 C.Related(SourcePromiseLocalIndex.extend fe added)r q->C.Related fe(pushed r added)q.
Proof. intros Below Same;apply related with(shifted:=SourcePromiseLocalIndex.extend fe added);[intros;apply SourcePromiseLocalQueries.pushed_exact;exact Below|exact Same]. Qed.
Theorem tables_related fe items r q:C.Related(SourceIndex.pushTables items fe)r q->C.Related fe(tables r items)q.
Proof. intro Same;apply related with(shifted:=SourceIndex.pushTables items fe);[intros;apply SourcePromiseLocalQueries.tables_exact|exact Same]. Qed.
Theorem overlay_related fe added r q:SourceIndexBelow.Below fe->
 C.Related(SourceIndex.overlay fe added)r q->C.Related fe(overlaid r added)q.
Proof. intros Below Same;apply related with(shifted:=SourceIndex.overlay fe added);[intros;apply SourcePromiseOverlayQueries.exact;exact Below|exact Same]. Qed.
Theorem pushed_knot fe added mode fuel:SourceIndexBelow.Below fe->
 C.Related fe(pushed(SourcePromiseExecutable.knot mode fuel)added)
 (SourceDiagnosticExecutable.knot mode(SourcePromiseLocalIndex.extend fe added)fuel).
Proof. intro Below;apply pushed_related;[exact Below|apply SourcePromiseExecutable.knot_related]. Qed.
Theorem rule_knot fe added overlay mode fuel:SourceIndexBelow.Below fe->
 C.Related fe(pushed(overlaid(SourcePromiseExecutable.knot mode fuel)overlay)added)
 (SourceDiagnosticExecutable.knot mode(SourceIndex.overlay(SourcePromiseLocalIndex.extend fe added)overlay)fuel).
Proof.
 intro Below;apply pushed_related;[exact Below|apply overlay_related;[apply SourcePromiseLocalIndex.below;exact Below|apply SourcePromiseExecutable.knot_related]].
Qed.
End SourcePromiseCoreViews.
Print Assumptions SourcePromiseCoreViews.pushed_knot.
Print Assumptions SourcePromiseCoreViews.rule_knot.
