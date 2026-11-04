(** Every accepted stored RHS is syntactically closed, and the actual
    recursive installation preserves that invariant for cached iota. This
    uses the executed rule guards for both ordinary and auxiliary classes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax Semantics EnvExtend BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  RecursorBatchFacts StoredRuleScopes SourceFrame.
Import ListNotations.
Unset Implicit Arguments.
Module StoredRhsScopeInstall.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Definition RhsScope env:=forall c cv mi rp rules,Env_find env c=Some(CIRec cv mi rp rules)->
  Forall(fun rule=>hasFvar(rr_rhs rule)=false /\bvarBound(rr_rhs rule)=0)rules.
Definition InfoScope ci:=match ci with CIRec cv mi rp rules=>
  Forall(fun rule=>hasFvar(rr_rhs rule)=false /\bvarBound(rr_rhs rule)=0)rules|_=>True end.
Definition info find p i entry:=CIRec(fst entry)(InductiveBlocks.majorIdxAt p i)(InductiveBlocks.rulePrefixAt p i)
  (tgtStoredRules find(fst entry)(InductiveBlocks.rulePrefixAt p i)(fst(snd entry))(snd(snd entry))).
Theorem cons:forall env ci,RhsScope env->InfoScope ci->RhsScope(mkEnv(ci::env_consts env)(env_tables env)).
Proof.
  intros env ci henv hci c cv mi rp rules hf.
  destruct(Env_find_prepend_inv env ci(CIRec cv mi rp rules)c hf)as[[he hc]|[hne hold]];
    [subst ci;exact hci|exact(henv c cv mi rp rules hold)].
Qed.
Theorem batch:forall find p entries start env,RhsScope env->
  (forall j entry,nth_error entries j=Some entry->InfoScope(info find p(start+j)entry))->
  RhsScope(consBlockRecsT find p start entries env).
Proof.
  intros find p entries;induction entries as[|[cv[major rhss]]entries ih];intros start env he hi;[exact he|].
  cbn[consBlockRecsT];apply ih.
  - apply cons;[exact he|pose proof(hi 0(cv,(major,rhss))eq_refl)as h;rewrite Nat.add_0_r in h;exact h].
  - intros j entry hj;pose proof(hi(S j)entry hj)as h;replace(start+S j)with(S start+j)in h by lia;exact h.
Qed.
Theorem entry:forall ops env envR g recOf gens classes out,
  classRecsRulesOk ops env envR g recOf gens classes=ret out->
  forall i cv major rhss,nth_error out i=Some(cv,(major,rhss))->forall find rp,
  Forall(fun rule=>hasFvar(rr_rhs rule)=false /\bvarBound(rr_rhs rule)=0)(tgtStoredRules find cv rp major rhss).
Proof.
  intros ops env envR g recOf gens classes out hr i cv major rhss hout find rp.
  destruct(RecursorBatchFacts.rules_indexed _ _ _ _ _ _ _ _ hr i cv major rhss hout)as[c[hcv[hcl[hm hrr]]]].
  pose proof(StoredRuleScopes.stored find cv rp major rhss(cv_lparams cv)(StoredRuleScopes.generated _ _ _ _ _ _ _ _ _ hrr))as hs.
  apply Forall_forall;intros rule hin;destruct(proj1(Forall_forall _ _)hs rule hin)as[hb[hf hl]].
  split;[exact hf|apply SourceFrame.bounded_spec in hb;lia].
Qed.
Theorem accepted:forall ops envT envR g recOf gens classes out find p start env,
  classRecsRulesOk ops envT envR g recOf gens classes=ret out->RhsScope env->
  RhsScope(consBlockRecsT find p start out env).
Proof.
  intros ops envT envR g recOf gens classes out find p start env hr hs;apply batch;[exact hs|].
  intros j[cv[major rhss]]hj;exact(entry _ _ _ _ _ _ _ _ hr j cv major rhss hj find(InductiveBlocks.rulePrefixAt p(start+j))).
Qed.
End StoredRhsScopeInstall.
Print Assumptions StoredRhsScopeInstall.accepted.
