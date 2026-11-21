(** Complete actual former/constructor/class/positivity pass at twins.
    Output metadata are equal; the installed former index has the same
    concrete ordered delta. No semantic or callback-equality oracle. *)
From ConLeche Require Import Syntax SourceDiagnosticBlockTail BlockPositivity SourceIndex SourceIndexTwin SourcePushedFrom SourceNestContextTwin
 SourceStoredRulesTwin CachedBlockTail SourceDiagnosticPointwise SourceDiagnosticRelRun SourceDiagnosticViewBlockOps SourceDiagnosticTwinBlockInds
 SourceDiagnosticViewConstructorChecks SourceDiagnosticViewNestContext SourceDiagnosticViewClassReads SourceDiagnosticViewBlockPositivity SourceDiagnosticViewNestRoot.
Unset Implicit Arguments.
Module SourceDiagnosticTwinBlockPass.
Import CachedBlockTail.
Definition payload q:=(passFormers q,passShape q,passCtors q,passSorts q,passKinds q,passNormals q,
 passParams q,passReading q,passClasses q,passTable q).
Definition Related a b(x y:Pass):=SourcePushedFrom.Pushed a b(passEnv x)(passEnv y)/\payload x=payload y.
Theorem check mode fuel a b shape isRec:SourceIndexTwin.Twin a b->
 SourceDiagnosticRelRun.Rel(Related a b)(SourceDiagnosticBlockTail.checkBlockPass mode fuel a shape isRec)(SourceDiagnosticBlockTail.checkBlockPass mode fuel b shape isRec).
Proof.
 intro Twin;unfold SourceDiagnosticBlockTail.checkBlockPass.
 apply(SourceDiagnosticRelRun.bind _ _ (SourceDiagnosticTwinBlockInds.Related a b)).
 - apply SourceDiagnosticTwinBlockInds.check;[apply SourceDiagnosticViewBlockOps.shared;[exact(SourceIndexTwin.find a b Twin)|exact(SourceIndexTwin.table a b Twin)]|exact(SourceIndexTwin.find a b Twin)].
 - intros[x[cvs p]][y[cvs' p']][Pushed Equal];cbn[fst snd]in *;injection Equal;intros;subst cvs' p'.
   pose proof(SourcePushedFrom.twin a b x y Twin Pushed)as Next.
   pose proof(SourceIndexTwin.find x y Next)as Read.
   pose proof(SourceDiagnosticViewBlockOps.shared mode fuel x y Read(SourceIndexTwin.table x y Next))as Ops.
   apply SourceDiagnosticRelRun.bind_same;[apply SourceDiagnosticPointwise.reflexive|intro].
   apply SourceDiagnosticRelRun.bind_same;[apply SourceDiagnosticViewConstructorChecks.block;assumption|intro cs].
   apply(SourceDiagnosticRelRun.bind _ _ SourceDiagnosticViewNestContext.Related);[apply SourceDiagnosticViewNestContext.block;exact Read|].
   intros[ctxA hsA][ctxB hsB][Ctx Holes];cbn[fst snd]in *;subst hsB.
   rewrite(SourceNestContextTwin.params ctxA ctxB Ctx).
   apply SourceDiagnosticRelRun.bind_same;[apply SourceDiagnosticViewClassReads.classes;assumption|intro cls].
   apply SourceDiagnosticRelRun.bind_same;[apply SourceDiagnosticViewBlockPositivity.check;assumption|intros[kinds[nfs st]]].
   rewrite(SourceStoredRulesTwin.seeds ctxA ctxB hsA(snd cls)Ctx).
   apply SourceDiagnosticRelRun.bind_same;[apply SourceDiagnosticViewNestRoot.seeds;assumption|intro post].
   apply SourceDiagnosticRelRun.pure;split;[exact Pushed|reflexivity].
Qed.
End SourceDiagnosticTwinBlockPass.
Print Assumptions SourceDiagnosticTwinBlockPass.check.
