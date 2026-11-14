(** Complete actual former/constructor/class/positivity pass at twins.
    Output metadata are equal; the installed former index has the same
    concrete ordered delta. No semantic or callback-equality oracle. *)
From ConLeche Require Import Syntax BlockPositivity SourceIndex SourceIndexTwin SourcePushedFrom SourceNestContextTwin
 SourceStoredRulesTwin CachedBlockTail CachedPointwise CachedRelRun CachedViewBlockOps CachedTwinBlockInds
 CachedViewConstructorChecks CachedViewNestContext CachedViewClassReads CachedViewBlockPositivity CachedViewNestRoot.
Unset Implicit Arguments.
Module CachedTwinBlockPass.
Import CachedBlockTail.
Definition payload q:=(passFormers q,passShape q,passCtors q,passSorts q,passKinds q,passNormals q,
 passParams q,passReading q,passClasses q,passTable q).
Definition Related a b(x y:Pass):=SourcePushedFrom.Pushed a b(passEnv x)(passEnv y)/\payload x=payload y.
Theorem check mode fuel a b shape isRec:SourceIndexTwin.Twin a b->
 CachedRelRun.Rel(Related a b)(checkBlockPass mode fuel a shape isRec)(checkBlockPass mode fuel b shape isRec).
Proof.
 intro Twin;unfold checkBlockPass.
 apply(CachedRelRun.bind _ _ (CachedTwinBlockInds.Related a b)).
 - apply CachedTwinBlockInds.check;[apply CachedViewBlockOps.shared;[exact(SourceIndexTwin.find a b Twin)|exact(SourceIndexTwin.table a b Twin)]|exact(SourceIndexTwin.find a b Twin)].
 - intros[x[cvs p]][y[cvs' p']][Pushed Equal];cbn[fst snd]in *;injection Equal;intros;subst cvs' p'.
   pose proof(SourcePushedFrom.twin a b x y Twin Pushed)as Next.
   pose proof(SourceIndexTwin.find x y Next)as Read.
   pose proof(CachedViewBlockOps.shared mode fuel x y Read(SourceIndexTwin.table x y Next))as Ops.
   apply CachedRelRun.bind_same;[apply CachedPointwise.reflexive|intro].
   apply CachedRelRun.bind_same;[apply CachedViewConstructorChecks.block;assumption|intro cs].
   apply(CachedRelRun.bind _ _ CachedViewNestContext.Related);[apply CachedViewNestContext.block;exact Read|].
   intros[ctxA hsA][ctxB hsB][Ctx Holes];cbn[fst snd]in *;subst hsB.
   rewrite(SourceNestContextTwin.params ctxA ctxB Ctx).
   apply CachedRelRun.bind_same;[apply CachedViewClassReads.classes;assumption|intro cls].
   apply CachedRelRun.bind_same;[apply CachedViewBlockPositivity.check;assumption|intros[kinds[nfs st]]].
   rewrite(SourceStoredRulesTwin.seeds ctxA ctxB hsA(snd cls)Ctx).
   apply CachedRelRun.bind_same;[apply CachedViewNestRoot.seeds;assumption|intro post].
   apply CachedRelRun.pure;split;[exact Pushed|reflexivity].
Qed.
End CachedTwinBlockPass.
Print Assumptions CachedTwinBlockPass.check.
