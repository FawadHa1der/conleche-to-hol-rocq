(** Select an own-constructor rule from the actual final recursor output.
    The declaration/type loop, class constructor loop, generated RHS loop
    and stored rule are aligned at their real source positions. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockRecursorFacts
  RecursorBatchFacts GeneratedRecursorLevels AcceptedRecursorStages AcceptedFormerDomains ClassOwnMetadata.
Import ListNotations.
Unset Implicit Arguments.
Module InstalledRuleSelection.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Lemma classRecOf_exists:forall classes gens i c,nth_error classes i=Some c->i<length gens->
  exists name,classRecOf classes gens c=Some name.
Proof.
  intros classes gens i c hc hi;unfold classRecOf;destruct(find _ _)as[j|]eqn:hf.
  - exists(cv_name(nth j gens InductiveBlocks.defaultCV));reflexivity.
  - exfalso;pose proof(@find_none nat(fun r=>nth r classes 0=?c)(seq 0(length gens))hf i ltac:(apply in_seq;lia))as h;
      cbn beta in h;rewrite(nth_error_nth _ _ 0 hc),Nat.eqb_refl in h;discriminate.
Qed.
Section Selection.
Variables(ops:CheckerOps)(env envR:Env)(p:InductiveBlocks.BlockShape)(block:list ConstantInfo)(g:ClassGen)(rd:ClassRead)
  (tys:list Expr)(classes:list nat)(gens:list ConstantVal)(out:list(ConstantVal*(TargetMajor*list Expr))).
Hypothesis pins:targetRecPins p block=ret tt.
Hypothesis types_run:classRecTysOk ops env g(InductiveBlocks.blockK p)(InductiveBlocks.bs_recs p)
  (map InductiveBlocks.rs_cvR(InductiveBlocks.bs_recs p))classes=ret gens.
Hypothesis rules_run:classRecsRulesOk ops env envR g(classRecOf classes gens)gens classes=ret out.
Hypothesis classctors_run:classesCtors ops env p tys rd(genClasses g)0(genClasses g)=ret(genCtors g).
Theorem own_rule:forall i cv major rhss m j ctor nf,
  nth_error out i=Some(cv,(major,rhss))->majorMember major=Some m->nth_error(majorCtors major)j=Some(ctor,nf)->
  exists c rc incoming x rhs rule,
  nth_error(InductiveBlocks.bs_recs p)i=Some rc /\ nth_error classes i=Some c /\
  classRecTyOk ops env g(InductiveBlocks.blockK p)rc incoming c=ret cv /\
  major=nth c(genClasses g)defaultMajor /\ InductiveBlocks.recTgtAt p i=m /\
  cv_lparams cv=GeneratedRecursorLevels.params p /\
  nth_error(nth c(genCtors g)[])j=Some x /\ classCtorOf ops env p tys rd(genClasses g)c(ctor,nf)=ret x /\
  nth_error rhss j=Some rhs /\
  classGenRule g(classRecOf classes gens)(map LParam(GeneratedRecursorLevels.params p))c x=Some rhs /\
  BlockRecursorFacts.RuleChecked ops env envR cv(genNumParams g+length(genSlots g)+ctorNumFields x)rhs /\
  nth_error(tgtStoredRules(Env_find env)cv(InductiveBlocks.rulePrefixAt p i)major rhss)j=Some rule /\
  rr_ctor rule=cv_name ctor /\ rr_nfields rule=nf /\ rr_ctorParams rule=majorNumParams major /\
  rr_rhs rule=rhs /\ rr_fire rule=FirePlain.
Proof.
  intros i cv major rhss m j ctor nf hout hown hctor.
  destruct(RecursorBatchFacts.rules_indexed _ _ _ _ _ _ _ _ rules_run i cv major rhss hout)as[c[hcv[hcl[hmajor hrules]]]].
  destruct(RecursorBatchFacts.types_indexed _ _ _ _ _ _ _ _ types_run i cv hcv)as[rc[incoming[c'[hrc[hinc[hcl' htype]]]]]].
  rewrite hcl in hcl';inversion hcl';subst c'.
  assert(hcb:c<length(genClasses g)).
  { destruct(Nat.lt_ge_cases c(length(genClasses g)));[assumption|rewrite hmajor,nth_overflow in hown by assumption;discriminate]. }
  destruct(proj2(AcceptedRecursorStages.classes_ctor_runs _ _ _ _ _ _ _ _ _ classctors_run)c _
    (nth_error_nth' (genClasses g)defaultMajor hcb))as[xs[hxs hxrun]];cbn[Nat.add]in hxrun.
  rewrite <-hmajor in hxrun.
  destruct(proj2(AcceptedFormerDomains.map_runs _ _ _ _ _ hxrun)j(ctor,nf)hctor)as[x[hx hclass]].
  assert(hx':nth_error(nth c(genCtors g)[])j=Some x)by(rewrite(nth_error_nth _ _ []hxs);exact hx).
  destruct(BlockRecursorFacts.classRulesOk_indexed _ _ _ _ _ _ _ _ _ j x hrules hx')as[rhs[hrhs[hgen hchecked]]].
  destruct(BlockRecursorFacts.classRecTyOk_generated _ _ _ _ _ _ _ _ htype)as[htarget[_[_[_[hlps rest]]]]].
  assert(hlevels:cv_lparams cv=GeneratedRecursorLevels.params p).
  { rewrite hlps;exact(GeneratedRecursorLevels.pins_levels p block pins rc(nth_error_In _ _ hrc)). }
  rewrite hlevels in hgen.
  destruct(BlockRecursorFacts.tgtStoredRules_indexed(Env_find env)cv(InductiveBlocks.rulePrefixAt p i)major rhss j ctor nf rhs hctor hrhs)
    as[rule[hrule[hn[hf[hp[he hfire]]]]]].
  rewrite hown in hfire.
  exists c,rc,incoming,x,rhs,rule;split;[exact hrc|split;[exact hcl|split;[exact htype|split;[exact hmajor|split]]]].
  - unfold InductiveBlocks.recTgtAt;rewrite(nth_error_nth _ _ InductiveBlocks.defaultRec hrc),htarget,<-hmajor,hown;reflexivity.
  - split;[exact hlevels|split;[exact hx'|split;[exact hclass|split;[exact hrhs|split;[exact hgen|split;[exact hchecked|]]]]]].
    split;[exact hrule|split;[exact hn|split;[exact hf|split;[exact hp|split;[exact he|exact hfire]]]]].
Qed.
End Selection.
End InstalledRuleSelection.
Print Assumptions InstalledRuleSelection.own_rule.
