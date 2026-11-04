(** Generated rule checks preserve pure results across the indexed
    rule-less-recursors overlay, including both inference flushes. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  SourceIndex CachedState CachedGuards CachedDeclarationChecks CachedBlockOps CachedBlockRecCheck CachedBlockErasure.
Import ListNotations.
Unset Implicit Arguments.
Module CachedRecursorRulesErasure.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck CachedState CachedBlockErasure.
Module B:=InductiveBlocks.
Module K:=CachedBlockRecCheck.
Ltac step:=apply binds;[|intro].
Definition ruleOps(o:CheckerOps):CachedBlockOps.Ops:=let plain:=ops o in CachedBlockOps.mkOps
  (fun fe d e=>bindC flushC(fun _=>bindC(CachedBlockOps.opInfer plain fe d e)(fun t=>bindC flushC(fun _=>retC t))))
  (CachedBlockOps.opDefEq plain)(CachedBlockOps.opEnsureSort plain)(CachedBlockOps.opWhnf plain).
Theorem inference:forall o fe env,SourceIndex.environment fe=env->forall d e,
  Erases(CachedBlockOps.opInfer(ruleOps o)fe d e)(opInfer o env d e).
Proof.
  intros o fe env he d e;unfold ruleOps;cbn[CachedBlockOps.opInfer].
  change(Erases(bindC flushC(fun _=>bindC(CachedDeclarationChecks.lift(opInfer o(SourceIndex.environment fe)d e))
    (fun t=>bindC flushC(fun _=>retC t))))(opInfer o env d e)).
  rewrite he;intro s;unfold erase,bindC,flushC,CachedDeclarationChecks.lift;destruct(opInfer o env d e);reflexivity.
Qed.
Section Rules.
Variables(o:CheckerOps)(cr:CachedBlockOps.Ops)(feT feR:SourceIndex.Indexed)(envT envR:Env).
Hypothesis lookupT:forall n,SourceIndex.find feT n=Env_find envT n.
Hypothesis lookupR:forall n,SourceIndex.find feR n=Env_find envR n.
Hypothesis inferR:forall d e,Erases(CachedBlockOps.opInfer cr feR d e)(opInfer o envR d e).
Theorem rule:forall cv n gen,Erases(K.classRuleOk cr feT feR cv n gen)(classRuleOk o envT envR cv n gen).
Proof.
  intros;unfold K.classRuleOk,classRuleOk.
  rewrite(CachedGuards.resolution_corresponds feR envR lookupR).
  step;[apply guard|];step;[apply guard|];step;[apply guard|];step;[apply inferR|];step;[apply unwrap|].
  assert(he:forall xs,forallb(CachedGuards.constsResolveFP feT)xs=forallb(constsResolve envT)xs).
  { intro xs;induction xs as[|x xs ih];[reflexivity|];cbn[forallb];rewrite(CachedGuards.resolution_corresponds feT envT lookupT),ih;reflexivity. }
  rewrite he;step;[apply guard|apply returns].
Qed.
Theorem rules:forall g recOf cv c xs,
  Erases(K.classRulesOk cr feT feR g recOf cv c xs)(classRulesOk o envT envR g recOf cv c xs).
Proof.
  intros g recOf cv c xs;induction xs;cbn[K.classRulesOk classRulesOk];[apply returns|].
  step;[apply unwrap|];step;[apply rule|];step;[exact IHxs|apply returns].
Qed.
Theorem recursors:forall g recOf cvs cs,
  Erases(K.classRecsRulesOk cr feT feR g recOf cvs cs)(classRecsRulesOk o envT envR g recOf cvs cs).
Proof.
  intros g recOf cvs;induction cvs;intros[|c cs];cbn[K.classRecsRulesOk classRecsRulesOk];try apply returns.
  step;[apply rules|];step;[apply IHcvs|apply returns].
Qed.
End Rules.
End CachedRecursorRulesErasure.
Print Assumptions CachedRecursorRulesErasure.inference.
Print Assumptions CachedRecursorRulesErasure.recursors.
