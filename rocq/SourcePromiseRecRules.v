(** Generated rule checking distinguishes the old constructor view
    from the rule-less recursor overlay. Only body resolution/inference
    uses the overlay; lambda domains use the original type environment. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
 SourceIndex CachedGuards SourceDiagnosticState SourceDiagnosticBlockOps SourceDiagnosticRecChecks
 SourcePromiseState SourcePromiseBlockOps SourcePromiseRecTypes SourcePromiseQueryProgram
 SourcePromiseQueryGuard SourcePromiseReductionQueries DisplayName ScanTypes.
Import ListNotations BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck SourcePromiseBlockOps SourcePromiseRecTypes.
Unset Implicit Arguments.
Module SourcePromiseRecRules.
Module S:=SourcePromiseState.
Module B:=InductiveBlocks.
Module Q:=SourcePromiseQueryProgram.
Definition text:=ScanTypes.bytes.
Local Open Scope promise_block_scope.
Definition classRuleOk ops resolveT resolveR cv n gen : S.CheckCM Expr :=
  guard (looseBVarsBounded 0 gen && negb (hasFvar gen)) Internal LooseVariable(named("generated recursor: a rule of "%string)cv(" is not closed"%string)) ;;
  guard (allLevelParamsDefined (cv_lparams cv) gen) Internal UndeclaredLevel(named("generated recursor: a rule of "%string)cv(" names an undeclared universe parameter"%string)) ;;
  SourcePromiseQueryGuard.guard (resolveR gen) (if B.mentionsAnyConst [sorryAxName] gen then Unsupported else Invalid) UnresolvedConstant(unresolved(named("generated rule of "%string)cv(""%string))gen) ;;
  opInfer ops 0 gen ;;
  q <- unwrap Internal CtorTelescope(named("generated recursor: a rule of "%string)cv(" is not a "%string)++[955]++text("-telescope over the recursor's prefix and the constructor's fields"%string)) (stripLams n gen) ;;
  SourcePromiseQueryGuard.guard (SourcePromiseReductionQueries.all resolveT(fst q)) (if B.mentionsAnyConst [sorryAxName] gen then Unsupported else Invalid) UnresolvedConstant(unresolved(named("the domains of a generated rule of "%string)cv(""%string))gen) ;;
  ret gen.
Fixpoint classRulesOk ops resolveT resolveR g recOf cv c xs : S.CheckCM (list Expr) :=
  match xs with [] => ret [] | x::xs =>
    gen <- unwrap Invalid MissingContainer(named("generated recursor: the rule of "%string)(ctorVal x)(" calls a class whose recursor the stream omits (official: unknown constant)"%string)) (classGenRule g recOf (map LParam (cv_lparams cv)) c x) ;;
    r <- classRuleOk ops resolveT resolveR cv (genNumParams g+List.length (genSlots g)+ctorNumFields x) gen ;;
    rs <- classRulesOk ops resolveT resolveR g recOf cv c xs ;; ret (r::rs) end.
Fixpoint classRecsRulesOk ops resolveT resolveR g recOf cvs cs : S.CheckCM (list (ConstantVal*(TargetMajor*list Expr))) :=
  match cvs,cs with cv::cvs,c::cs =>
    rhss <- classRulesOk ops resolveT resolveR g recOf cv c (nth c (genCtors g) []) ;;
    xs <- classRecsRulesOk ops resolveT resolveR g recOf cvs cs ;;
    ret ((cv,(nth c (genClasses g) defaultMajor,rhss))::xs)
  | _,_ => ret [] end.
Section Correspondence.
Variables fe feT feR:SourceIndex.Indexed.
Variables resolveT resolveR:Expr->Q.Program bool.
Hypothesis ReadsT:forall e,Q.interpret _ (resolveT e)(SourceIndex.find fe)(SourceIndex.rawTable fe)=CachedGuards.constsResolveFP feT e.
Hypothesis ReadsR:forall e,Q.interpret _ (resolveR e)(SourceIndex.find fe)(SourceIndex.rawTable fe)=CachedGuards.constsResolveFP feR e.
Variables(r:SourcePromiseBlockOps.Ops)(q:SourceDiagnosticBlockOps.Ops).
Hypothesis Same:SourcePromiseBlockOps.Related fe r q.
Lemma domains_exact es:Q.interpret _ (SourcePromiseReductionQueries.all resolveT es)(SourceIndex.find fe)(SourceIndex.rawTable fe)=forallb(CachedGuards.constsResolveFP feT)es.
Proof. rewrite SourcePromiseReductionQueries.all_exact;induction es;[reflexivity|cbn[forallb];rewrite ReadsT,IHes;reflexivity]. Qed.
Ltac step:=apply S.bind_same;[|intro].
Theorem rule:forall cv n gen,S.Same fe(classRuleOk r resolveT resolveR cv n gen)(SourceDiagnosticRecChecks.classRuleOk q feT feR cv n gen).
Proof.
 intros;unfold classRuleOk,SourceDiagnosticRecChecks.classRuleOk.
 do 2(step;[apply SourcePromiseBlockOps.guard_same|]).
 step;[apply SourcePromiseQueryGuard.same;apply ReadsR|].
 step;[apply(SourcePromiseBlockOps.related_infer fe r q Same)|];step;[apply SourcePromiseBlockOps.unwrap_same|].
 step;[apply SourcePromiseQueryGuard.same;apply domains_exact|apply SourcePromiseBlockOps.ret_same].
Qed.
Theorem rules:forall g recOf cv c xs,S.Same fe(classRulesOk r resolveT resolveR g recOf cv c xs)(SourceDiagnosticRecChecks.classRulesOk q feT feR g recOf cv c xs).
Proof.
 intros g recOf cv c xs;induction xs;cbn[classRulesOk SourceDiagnosticRecChecks.classRulesOk];[apply SourcePromiseBlockOps.ret_same|].
 step;[apply SourcePromiseBlockOps.unwrap_same|];step;[apply rule|];step;[exact IHxs|apply SourcePromiseBlockOps.ret_same].
Qed.
Theorem recursors:forall g recOf cvs cs,S.Same fe(classRecsRulesOk r resolveT resolveR g recOf cvs cs)(SourceDiagnosticRecChecks.classRecsRulesOk q feT feR g recOf cvs cs).
Proof.
 intros g recOf cvs;induction cvs;intros[|c cs];cbn[classRecsRulesOk SourceDiagnosticRecChecks.classRecsRulesOk];try apply SourcePromiseBlockOps.ret_same.
 step;[apply rules|];step;[apply IHcvs|apply SourcePromiseBlockOps.ret_same].
Qed.
End Correspondence.
End SourcePromiseRecRules.
Print Assumptions SourcePromiseRecRules.recursors.
