(** Selected constructor and field visits retain their actual position
    in the executed forest. This uses derivation structure, not normal-form
    functionality, since equal normal forms need not determine visit trees. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity NestedPosDeriv SourcePosTree NestedVisitOrder.
Import ListNotations.
Unset Implicit Arguments.
Module NestedVisitRoots.
Import BlockInstallation BlockPositivity NestedPositivity.
Definition Included(small large:list PosTree):=forall t,In t small->In t large.
Lemma forest:forall small large,Included small large->NestedVisitOrder.Included small large.
Proof. intros small large included t inside;apply SourcePosTree.in_forest in inside as[r[belongs reached]].
  apply SourcePosTree.in_forest;exists r;split;[exact(included r belongs)|exact reached]. Qed.
Lemma left:forall small large,Included small(small++large).
Proof. intros small large t inside;apply in_or_app;left;exact inside. Qed.
Lemma right:forall small large,Included large(small++large).
Proof. intros small large t inside;apply in_or_app;right;exact inside. Qed.
Section Selection.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx).
Definition Constructor j trees:=match j with
  |ctors prog hi us ds names holes cs=>forall cv nf,In(cv,nf)cs->exists crest kinds fields res visits,
    nestCrest names us ds holes(instantiateLevels(cv_lparams cv)us(cv_type cv))=Some crest /\
    PosD ops env ctx(tele prog hi nf 0 crest kinds fields res)visits /\Included visits trees
  |_=>True end.
Theorem constructor:forall j trees,PosD ops env ctx j trees->Constructor j trees.
Proof.
  intros j trees deriv;induction deriv;cbn[Constructor];try exact I.
  - intros cv nf impossible;contradiction.
  - intros cv' nf'[equal|inside].
    + inversion equal;subst cv' nf';exists crest,ks,nds,cur,ts;split;[exact H0|split;[exact deriv1|apply left]].
    + destruct(IHderiv2 cv' nf' inside)as[input[kinds[fields[res[visits[crestRun[walk included]]]]]]].
      exists input,kinds,fields,res,visits;split;[exact crestRun|split;[exact walk|]].
      intros t member;apply right;exact(included t member).
Qed.
Definition Field j trees:=match j with
  |tele prog base nf offset cur kinds fields res=>forall i nd,nth_error fields i=Some nd->
    exists input kind visits,nth_error kinds i=Some kind /\
      PosD ops env ctx(field prog(base+offset+i)0 input kind nd)visits /\Included visits trees
  |_=>True end.
Theorem field:forall j trees,PosD ops env ctx j trees->Field j trees.
Proof.
  intros j trees deriv;induction deriv;cbn[Field];try exact I.
  - intros i nd impossible;destruct i;discriminate.
  - intros[|i]out selected;cbn[nth_error]in selected.
    + inversion selected;subst out;exists a,kind,ts;split;[reflexivity|split;[rewrite Nat.add_0_r;exact deriv1|apply left]].
    + destruct(IHderiv2 i out selected)as[input[tag[visits[found[walk included]]]]].
      exists input,tag,visits;split;[exact found|split;[replace(base+j+S i)with(base+S j+i)by lia;exact walk|]].
      intros t member;apply right;exact(included t member).
Qed.
End Selection.
End NestedVisitRoots.
Print Assumptions NestedVisitRoots.constructor.
Print Assumptions NestedVisitRoots.field.
