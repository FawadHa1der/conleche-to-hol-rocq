(** Accepted stored recursor installation preserves the raw rule scopes
    needed by cached iota. RulesScope is definitionally the predicate used
    by CachedStoredFrames, without importing the executable cached checker. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax Semantics EnvExtend BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  StoredNestedPins StoredRecursorLayout InductiveStageScopes SourceScopes.
Import ListNotations.
Unset Implicit Arguments.
Module StoredRulesScopeInstall.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Definition RulesScope env:=forall c cv mi rp rules,Env_find env c=Some(CIRec cv mi rp rules)->
  rp<=mi+1 /\forall rule levels pins,In rule rules->rr_fire rule=FireNested levels pins->
    Forall(fun pin=>hasFvar pin=false /\bvarBound pin<=rp)pins.
Definition InfoScope ci:=match ci with CIRec cv mi rp rules=>rp<=mi+1 /\Forall(StoredNestedPins.Pins rp)rules|_=>True end.
Definition info find p i entry:=CIRec(fst entry)(InductiveBlocks.majorIdxAt p i)(InductiveBlocks.rulePrefixAt p i)
  (tgtStoredRules find(fst entry)(InductiveBlocks.rulePrefixAt p i)(fst(snd entry))(snd(snd entry))).
Theorem cons:forall env ci,RulesScope env->InfoScope ci->RulesScope(mkEnv(ci::env_consts env)(env_tables env)).
Proof.
  intros env ci henv hci c cv mi rp rules hf.
  destruct(Env_find_prepend_inv env ci(CIRec cv mi rp rules)c hf)as[[he hc]|[hne hold]].
  - subst ci;destruct hci as[hl hs];split;[exact hl|intros rule levels pins hin hh;exact(proj1(Forall_forall _ _)hs rule hin levels pins hh)].
  - exact(henv c cv mi rp rules hold).
Qed.
Theorem batch:forall find p entries start env,RulesScope env->
  (forall j entry,nth_error entries j=Some entry->InfoScope(info find p(start+j)entry))->
  RulesScope(consBlockRecsT find p start entries env).
Proof.
  intros find p entries;induction entries as[|[cv[major rhss]]entries ih];intros start env he hi;[exact he|].
  cbn[consBlockRecsT];apply ih.
  - apply cons;[exact he|pose proof(hi 0(cv,(major,rhss))eq_refl)as h;rewrite Nat.add_0_r in h;exact h].
  - intros j entry hj;pose proof(hi(S j)entry hj)as h;replace(start+S j)with(S start+j)in h by lia;exact h.
Qed.
Theorem accepted:forall ops env1 env2 envR p params ctors rd initial ms tys table g gens out,
  checkBlockClasses ops env1 p params ctors=ret(rd,initial)->
  classesNfs ops env2 p tys table initial=ret ms->genClasses g=ms->genNumParams g=InductiveBlocks.bs_nP p->
  classRecTysOk ops env2 g(InductiveBlocks.blockK p)(InductiveBlocks.bs_recs p)
    (map InductiveBlocks.rs_cvR(InductiveBlocks.bs_recs p))(readClasses rd)=ret gens->
  classRecsRulesOk ops env2 envR g(classRecOf(readClasses rd)gens)gens(readClasses rd)=ret out->
  RulesScope env2->RulesScope(consBlockRecsT(Env_find env2)p 0 out env2).
Proof.
  intros ops env1 env2 envR p params ctors rd initial ms tys table g gens out hc hn hg hnp ht hr hs.
  apply batch;[exact hs|intros j[cv[major rhss]]hj;cbn[Nat.add info fst snd];split].
  - pose proof(StoredRecursorLayout.accepted ops env2 envR p g(readClasses rd)gens out ht hr j cv major rhss hj)as[_[_ hl]];lia.
  - exact(StoredNestedPins.accepted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc hn hg hnp ht hr j cv major rhss hj).
Qed.
Theorem scopes:forall ops env1 env2 envR p params ctors rd initial ms tys table g gens out,
  checkBlockClasses ops env1 p params ctors=ret(rd,initial)->
  classesNfs ops env2 p tys table initial=ret ms->genClasses g=ms->genNumParams g=InductiveBlocks.bs_nP p->
  classRecTysOk ops env2 g(InductiveBlocks.blockK p)(InductiveBlocks.bs_recs p)
    (map InductiveBlocks.rs_cvR(InductiveBlocks.bs_recs p))(readClasses rd)=ret gens->
  classRecsRulesOk ops env2 envR g(classRecOf(readClasses rd)gens)gens(readClasses rd)=ret out->
  RulesScope env2->SourceScopes.Scoped env2->
  RulesScope(consBlockRecsT(Env_find env2)p 0 out env2) /\SourceScopes.Scoped(consBlockRecsT(Env_find env2)p 0 out env2).
Proof.
  intros ops env1 env2 envR p params ctors rd initial ms tys table g gens out hc hn hg hnp ht hr hs hsc;
    split;[exact(accepted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc hn hg hnp ht hr hs)|].
  eapply InductiveStageScopes.recursors;eassumption.
Qed.
End StoredRulesScopeInstall.
Print Assumptions StoredRulesScopeInstall.scopes.
