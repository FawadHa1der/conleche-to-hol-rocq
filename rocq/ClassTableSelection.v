(** The executed class table filter retains every matching recorded
    constructor. This direction is essential when a nested visit has a
    different occurrence record from the canonical constructor entry. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck.
Import ListNotations.
Unset Implicit Arguments.
Module ClassTableSelection.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Theorem retained:forall ops env p tys pfvs us ds cs es out,
  targetMajorNfs ops env p tys pfvs us ds cs es=ret out->
  forall e,In e es->(exists cv nf,In(cv,nf)cs /\cv_name cv=nfCtor e)->
  targetClassMatch ops env p tys pfvs us ds(nfLevels e)(nfArgs e)=ret true->In e out.
Proof.
  intros ops env p tys pfvs us ds cs es;induction es as[|head es IH];
    intros out run e inside named matched;[contradiction|].
  cbn[targetMajorNfs]in run;apply bind_ok in run as[rest[tail run]].
  destruct inside as[<-|inside].
  - assert(found:existsb(fun c=>Name_eqb(cv_name(fst c))(nfCtor head))cs=true).
    { apply existsb_exists;destruct named as[cv[nf[member equal]]];exists(cv,nf);split;[exact member|].
      cbn[fst];apply Name_eqb_eq;exact equal. }
    rewrite found,matched in run;cbn[bind]in run;inversion run;left;reflexivity.
  - pose proof(IH rest tail e inside named matched)as kept.
    destruct(existsb _ cs)eqn:found.
    + apply bind_ok in run as[ok[matchHead run]];destruct ok;inversion run;subst out;
        [right;exact kept|exact kept].
    + inversion run;subst out;exact kept.
Qed.
Theorem row:forall ops env p tys table ms out,
  classesNfs ops env p tys table ms=ret out->forall m,In m out->
  targetMajorNfs ops env p tys(majorOpeners m)(majorLevels m)(majorArgs m)(majorCtors m)table=ret(majorNfs m).
Proof.
  intros ops env p tys table ms;induction ms as[|head ms IH];intros out run m inside;
    cbn[classesNfs]in run.
  - inversion run;subst out;contradiction.
  - apply bind_ok in run as[es[selected run]];apply bind_ok in run as[rest[tail run]].
    inversion run;subst out;destruct inside as[<-|inside];[exact selected|exact(IH rest tail m inside)].
Qed.
Theorem checked:forall ops env p tys table ms out,
  classesNfs ops env p tys table ms=ret out->forall m,In m out->forall e,
  In e table->(exists cv nf,In(cv,nf)(majorCtors m) /\cv_name cv=nfCtor e)->
  targetClassMatch ops env p tys(majorOpeners m)(majorLevels m)(majorArgs m)(nfLevels e)(nfArgs e)=ret true->
  In e(majorNfs m).
Proof.
  intros ops env p tys table ms out run m inside e recorded named matched.
  exact(retained ops env p tys _ _ _ _ table _ (row ops env p tys table ms out run m inside)e recorded named matched).
Qed.
Theorem origin:forall ops env p tys table ms out,
  classesNfs ops env p tys table ms=ret out->forall m,In m out->
  exists original entries,In original ms /\m=majorWithNfs original entries.
Proof.
  intros ops env p tys table ms;induction ms as[|head ms IH];intros out run m inside;cbn[classesNfs]in run.
  - inversion run;subst out;contradiction.
  - apply bind_ok in run as[es[selected run]];apply bind_ok in run as[rest[tail run]];inversion run;subst out.
    destruct inside as[<-|inside];[exists head,es;split;[left;reflexivity|reflexivity]|].
    destruct(IH rest tail m inside)as[original[entries[member equal]]];exists original,entries;split;[right;exact member|exact equal].
Qed.
End ClassTableSelection.
Print Assumptions ClassTableSelection.checked.
