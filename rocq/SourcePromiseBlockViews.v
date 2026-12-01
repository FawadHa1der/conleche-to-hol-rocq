(** Generated rule checks use their exact rule-less overlay while the
    enclosing diagnostic query program remains in its historical base view. *)
From ConLeche Require Import SourceIndex SourceIndexBelow SourceDiagnosticBlockOps
 SourcePromiseState SourcePromiseQueryProgram SourcePromiseBlockOps SourcePromiseOverlayQueries.
Unset Implicit Arguments.
Module SourcePromiseBlockViews.
Module Q:=SourcePromiseQueryProgram.
Module S:=SourcePromiseState.
Definition transform(translate:forall A,Q.Program A->Q.Program A)(ops:SourcePromiseBlockOps.Ops):SourcePromiseBlockOps.Ops:=SourcePromiseBlockOps.mkOps
 (fun d e cache=>translate _ (SourcePromiseBlockOps.opInfer ops d e cache))
 (fun d a b cache=>translate _ (SourcePromiseBlockOps.opDefEq ops d a b cache))
 (fun d e cache=>translate _ (SourcePromiseBlockOps.opEnsureSort ops d e cache))
 (fun d e cache=>translate _ (SourcePromiseBlockOps.opWhnf ops d e cache)).
Theorem related translate fe shifted r q:
 (forall A program,Q.interpret A(translate A program)(SourceIndex.find fe)(SourceIndex.rawTable fe)=
 Q.interpret A program(SourceIndex.find shifted)(SourceIndex.rawTable shifted))->
 SourcePromiseBlockOps.Related shifted r q->SourcePromiseBlockOps.Related fe(transform translate r)q.
Proof.
 intros Reads Same;constructor;intros;intro cache;unfold S.interpret;
 cbn[transform SourcePromiseBlockOps.opInfer SourcePromiseBlockOps.opDefEq SourcePromiseBlockOps.opEnsureSort SourcePromiseBlockOps.opWhnf];rewrite Reads.
 - apply(SourcePromiseBlockOps.related_infer shifted r q Same).
 - apply(SourcePromiseBlockOps.related_defeq shifted r q Same).
 - apply(SourcePromiseBlockOps.related_sort shifted r q Same).
 - apply(SourcePromiseBlockOps.related_whnf shifted r q Same).
Qed.
Definition overlaid ops added:=transform(fun A program=>SourcePromiseOverlayQueries.withOverlay A added program)ops.
Theorem overlay_related fe added r q:SourceIndexBelow.Below fe->
 SourcePromiseBlockOps.Related(SourceIndex.overlay fe added)r q->SourcePromiseBlockOps.Related fe(overlaid r added)q.
Proof.
 intros Below Same;apply related with(shifted:=SourceIndex.overlay fe added);
 [intros;apply SourcePromiseOverlayQueries.exact;exact Below|exact Same].
Qed.
Theorem rule_overlay fe added mode fuel:SourceIndexBelow.Below fe->
 SourcePromiseBlockOps.Related fe(overlaid(SourcePromiseBlockOps.rule mode fuel)added)(SourceDiagnosticBlockOps.rule mode fuel(SourceIndex.overlay fe added)).
Proof. intro Below;apply overlay_related;[exact Below|apply SourcePromiseBlockOps.rule_related]. Qed.
End SourcePromiseBlockViews.
Print Assumptions SourcePromiseBlockViews.rule_overlay.
