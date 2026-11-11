(** Every stored rule retains its exact constructor and generated body
    position. Auxiliary firing metadata changes neither source position.
    This inverse complements the forward tgtStoredRules_indexed theorem. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockRecursor BlockRecursorFacts.
Import ListNotations.
Unset Implicit Arguments.
Module StoredRuleOrigins.
Import BlockInstallation BlockRecursors.
Lemma sum:forall find np cs rhss j rule,
  nth_error(sumRules find np cs rhss)j=Some rule->
  exists ctor nf rhs,nth_error cs j=Some(ctor,nf) /\nth_error rhss j=Some rhs /\
    rr_ctor rule=cv_name ctor /\rr_nfields rule=nf /\rr_ctorParams rule=np /\rr_rhs rule=rhs /\rr_fire rule=FirePlain.
Proof.
  intros find np cs;induction cs as[|[ctor nf]cs ih];intros[|rhs rhss][|j]rule hr;
    cbn[sumRules nth_error]in hr;try discriminate.
  - inversion hr;subst rule;exists ctor,nf,rhs;repeat split;reflexivity.
  - exact(ih rhss j rule hr).
Qed.
Theorem indexed:forall find cv rp major rhss j rule,
  nth_error(tgtStoredRules find cv rp major rhss)j=Some rule->
  exists ctor nf rhs,nth_error(majorCtors major)j=Some(ctor,nf) /\nth_error rhss j=Some rhs /\
    rr_ctor rule=cv_name ctor /\rr_nfields rule=nf /\rr_ctorParams rule=majorNumParams major /\rr_rhs rule=rhs /\
    rr_fire rule=match majorMember major with Some _=>FirePlain|None=>auxRuleFire major rp end.
Proof.
  intros find cv rp major rhss j rule hr;unfold tgtStoredRules in hr;destruct(majorMember major)eqn:hm.
  - exact(sum find(majorNumParams major)(majorCtors major)rhss j rule hr).
  - rewrite nth_error_map in hr;destruct(nth_error(sumRules find(majorNumParams major)(majorCtors major)rhss)j)
      as[original|]eqn:ho;[|discriminate].
    inversion hr;subst rule;destruct(sum _ _ _ _ _ _ ho)as[ctor[nf[rhs[hc[hb[hn[hf[hp[hv hfire]]]]]]]]].
    exists ctor,nf,rhs;repeat split;assumption.
Qed.
Theorem member:forall find cv rp major rhss rule,
  In rule(tgtStoredRules find cv rp major rhss)->
  exists j ctor nf rhs,nth_error(tgtStoredRules find cv rp major rhss)j=Some rule /\
    nth_error(majorCtors major)j=Some(ctor,nf) /\nth_error rhss j=Some rhs /\
    rr_ctor rule=cv_name ctor /\rr_nfields rule=nf /\rr_ctorParams rule=majorNumParams major /\rr_rhs rule=rhs /\
    rr_fire rule=match majorMember major with Some _=>FirePlain|None=>auxRuleFire major rp end.
Proof.
  intros find cv rp major rhss rule hr;apply In_nth_error in hr as[j hj].
  destruct(indexed _ _ _ _ _ _ _ hj)as[ctor[nf[rhs rest]]];exists j,ctor,nf,rhs;split;assumption.
Qed.
End StoredRuleOrigins.
Print Assumptions StoredRuleOrigins.member.
