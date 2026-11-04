(** Recover the exact constructor position from the runtime rule-name
    search. The proof follows the stored list, retaining its actual RHS and
    metadata rather than inferring a position from global name equality. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockRecursor.
Import ListNotations.
Unset Implicit Arguments.
Module StoredRuleSelection.
Import BlockRecursors.
Theorem sum_at:forall find np cs rhss j rule,nth_error(sumRules find np cs rhss)j=Some rule->
  exists cv nf rhs,nth_error cs j=Some(cv,nf) /\ nth_error rhss j=Some rhs /\
    rr_ctor rule=cv_name cv /\ rr_nfields rule=nf /\ rr_ctorParams rule=np /\ rr_rhs rule=rhs /\ rr_fire rule=FirePlain.
Proof.
  intros find np cs;induction cs as[|[cv nf]cs ih];intros[|rhs rhss][|j]rule hr;try discriminate.
  - cbn[sumRules nth_error]in hr;inversion hr;subst rule;exists cv,nf,rhs;repeat split;reflexivity.
  - exact(ih rhss j rule hr).
Qed.
Theorem own_selected:forall find cv rp major rhss m name rule,
  majorMember major=Some m->List.find(fun r=>Name_eqb(rr_ctor r)name)(tgtStoredRules find cv rp major rhss)=Some rule->
  exists j ctor nf rhs,nth_error(majorCtors major)j=Some(ctor,nf) /\ nth_error rhss j=Some rhs /\
    nth_error(tgtStoredRules find cv rp major rhss)j=Some rule /\ cv_name ctor=name /\
    rr_nfields rule=nf /\ rr_ctorParams rule=majorNumParams major /\ rr_rhs rule=rhs /\ rr_fire rule=FirePlain.
Proof.
  intros find cv rp major rhss m name rule hm hr.
  apply find_some in hr as[hin hn];apply Name_eqb_eq in hn;apply In_nth_error in hin as[j hj].
  pose proof hj as hsum;unfold tgtStoredRules in hsum;rewrite hm in hsum.
  destruct(sum_at find(majorNumParams major)(majorCtors major)rhss j rule hsum)as[ctor[nf[rhs[hc[hb[hn'[hf[hp[he hfire]]]]]]]]].
  exists j,ctor,nf,rhs;split;[exact hc|split;[exact hb|split;[exact hj|split;[congruence|]]]];
    repeat split;assumption.
Qed.
End StoredRuleSelection.
Print Assumptions StoredRuleSelection.own_selected.
