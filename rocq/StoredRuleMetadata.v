(** Rule metadata retained by the actual stored-rule construction. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockRecursor.
Import ListNotations.
Unset Implicit Arguments.
Module StoredRuleMetadata.
Import BlockRecursors.
Lemma sum_params:forall find np cs rhss,Forall(fun r=>rr_ctorParams r=np)(sumRules find np cs rhss).
Proof. intros find np cs;induction cs as[|[cv nf]cs ih];intros[|rhs rhss];cbn[sumRules];constructor;auto. Qed.
Theorem parameters:forall find cv rp major rhss rule,
  In rule(tgtStoredRules find cv rp major rhss)->rr_ctorParams rule=majorNumParams major.
Proof.
  intros find cv rp major rhss rule hr;unfold tgtStoredRules in hr;destruct(majorMember major).
  - exact(proj1(Forall_forall _ _)(sum_params find(majorNumParams major)(majorCtors major)rhss)rule hr).
  - apply in_map_iff in hr as[r[he hr]];subst rule;cbn[rr_ctorParams];
      exact(proj1(Forall_forall _ _)(sum_params find(majorNumParams major)(majorCtors major)rhss)r hr).
Qed.
End StoredRuleMetadata.
Print Assumptions StoredRuleMetadata.parameters.
