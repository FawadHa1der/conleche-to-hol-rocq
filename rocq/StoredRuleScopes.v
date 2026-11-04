(** Every stored rule retains the actual generated-rule closure and
    declared-universe guards, including auxiliary rules whose fire metadata
    is transformed. The output loop's exact indexed declaration supplies
    the recursor's declaration-local universe names. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  BlockRecursorFacts RecursorBatchFacts GeneratedRecursorLevels.
Import ListNotations.
Unset Implicit Arguments.
Module StoredRuleScopes.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Definition Scope ks e:=looseBVarsBounded 0 e=true /\ hasFvar e=false /\ allLevelParamsDefined ks e=true.
Lemma sum_rules:forall find np cs rhss ks,Forall(Scope ks)rhss->Forall(fun r=>Scope ks(rr_rhs r))(sumRules find np cs rhss).
Proof.
  intros find np cs;induction cs as[|[cv nf]cs ih];intros[|rhs rhss]ks hr;cbn[sumRules].
  - constructor.
  - constructor.
  - constructor.
  - inversion hr;subst;constructor;[assumption|apply ih;assumption].
Qed.
Lemma stored:forall find cv rp major rhss ks,Forall(Scope ks)rhss->
  Forall(fun r=>Scope ks(rr_rhs r))(tgtStoredRules find cv rp major rhss).
Proof.
  intros find cv rp major rhss ks hr;unfold tgtStoredRules;destruct(majorMember major);[apply sum_rules;exact hr|].
  apply Forall_map;exact(sum_rules find(majorNumParams major)(majorCtors major)rhss ks hr).
Qed.
Lemma generated:forall ops env envR g recOf cv c xs rhss,
  classRulesOk ops env envR g recOf cv c xs=ret rhss->Forall(Scope(cv_lparams cv))rhss.
Proof.
  intros ops env envR g recOf cv c xs rhss hr.
  pose proof(BlockRecursorFacts.classRulesOk_generated _ _ _ _ _ _ _ _ _ hr)as hgen;clear hr;induction hgen;[constructor|].
  constructor;[destruct H as[_[hb[hf[hu _]]]];repeat split;assumption|exact IHhgen].
Qed.
Theorem entry:forall ops env envR p block g classes gens out,
  targetRecPins p block=ret tt->
  classRecTysOk ops env g(InductiveBlocks.blockK p)(InductiveBlocks.bs_recs p)
    (map InductiveBlocks.rs_cvR(InductiveBlocks.bs_recs p))classes=ret gens->
  classRecsRulesOk ops env envR g(classRecOf classes gens)gens classes=ret out->
  forall i cv major rhss,nth_error out i=Some(cv,(major,rhss))->
  cv_lparams cv=GeneratedRecursorLevels.params p /\
  Forall(fun r=>Scope(GeneratedRecursorLevels.params p)(rr_rhs r))
    (tgtStoredRules(Env_find env)cv(InductiveBlocks.rulePrefixAt p i)major rhss).
Proof.
  intros ops env envR p block g classes gens out hp ht hr i cv major rhss hout.
  destruct(RecursorBatchFacts.rules_indexed _ _ _ _ _ _ _ _ hr i cv major rhss hout)as[c[hcv[hcl[hm hrr]]]].
  destruct(RecursorBatchFacts.types_indexed _ _ _ _ _ _ _ _ ht i cv hcv)as[rc[incoming[c'[hrc[hinc[hcl' htype]]]]]].
  destruct(BlockRecursorFacts.classRecTyOk_generated _ _ _ _ _ _ _ _ htype)as[_[_[_[_[hlevels _]]]]].
  assert(hks:cv_lparams cv=GeneratedRecursorLevels.params p).
  { rewrite hlevels;exact(GeneratedRecursorLevels.pins_levels p block hp rc(nth_error_In _ _ hrc)). }
  split;[exact hks|rewrite <-hks;apply stored;exact(generated _ _ _ _ _ _ _ _ _ hrr)].
Qed.
End StoredRuleScopes.
Print Assumptions StoredRuleScopes.entry.
