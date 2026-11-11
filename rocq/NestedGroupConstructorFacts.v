(** Exact coverage of the executable reached-group constructor list.
    A parameter-count mismatch is allowed only for an empty member list,
    exactly as the source groupCtors guard specifies. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity NestedPosDeriv.
Import ListNotations.
Unset Implicit Arguments.
Module NestedGroupConstructorFacts.
Import BlockInstallation BlockPositivity NestedPositivity.
Theorem specification:forall ctx np names cs,groupCtors ctx np names=Some cs->
  (forall x,In x cs->exists n npar entries,In n names/\nestContainer ctx n=Some(npar,entries)/\
    (npar=np\/entries=[])/\In x entries)/\
  (forall n,In n names->exists npar entries,nestContainer ctx n=Some(npar,entries)/\
    (npar=np\/entries=[])/\forall x,In x entries->In x cs).
Proof.
  intros ctx np names;induction names as[|n names IH];intros cs run.
  - inversion run;split;intros x impossible;contradiction.
  - cbn[groupCtors]in run;destruct(nestContainer ctx n)as[[npar entries]|]eqn:container;try discriminate.
    destruct((npar=?np)||(length entries=?0))eqn:test;try discriminate.
    destruct(groupCtors ctx np names)as[rest|]eqn:tail;try discriminate;inversion run;subst cs.
    assert(count:npar=np\/entries=[]).
    { apply orb_true_iff in test as[equal|empty];[left;apply Nat.eqb_eq;exact equal|right].
      apply Nat.eqb_eq in empty;apply length_zero_iff_nil;exact empty. }
    destruct(IH rest eq_refl)as[origin complete];split.
    + intros x member;apply in_app_iff in member as[member|member].
      * exists n,npar,entries;split;[left;reflexivity|auto].
      * destruct(origin x member)as[name[params[ctors[inside facts]]]];exists name,params,ctors;split;[right;exact inside|exact facts].
    + intros name[<-|inside].
      * exists npar,entries;split;[exact container|split;[exact count|intros x member;apply in_app_iff;left;exact member]].
      * destruct(complete name inside)as[params[ctors[found[bound members]]]];exists params,ctors;split;[exact found|split;[exact bound|]].
        intros x member;apply in_app_iff;right;exact(members x member).
Qed.
End NestedGroupConstructorFacts.
Print Assumptions NestedGroupConstructorFacts.specification.
