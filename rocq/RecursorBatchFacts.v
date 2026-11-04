(** Source-indexed alignment of the type loop, generated RHS loop and
    final consBlockRecsT list. In particular, successful checking cannot
    truncate the list or reorder its recursor declarations. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  BlockRecursorFacts FormerCheckFacts.
Import ListNotations.
Unset Implicit Arguments.
Module RecursorBatchFacts.
Import BlockInstallation BlockRecursors GeneratedRecursorCheck.
Module B:=InductiveBlocks.
Theorem types_indexed:forall ops env g k rcs incoming classes generated,
  classRecTysOk ops env g k rcs incoming classes=ret generated->
  forall i cv,nth_error generated i=Some cv->exists rc vi c,
    nth_error rcs i=Some rc /\ nth_error incoming i=Some vi /\ nth_error classes i=Some c /\
    classRecTyOk ops env g k rc vi c=ret cv.
Proof.
  intros ops env g k rcs;induction rcs as[|rc rcs ih];intros incoming classes generated hr i cv hi.
  - cbn[classRecTysOk]in hr;inversion hr;subst;destruct i;discriminate.
  - destruct incoming as[|vi incoming];[discriminate|];destruct classes as[|c classes];[discriminate|].
    cbn[classRecTysOk]in hr;apply bind_ok in hr as[x[hx hr]];apply bind_ok in hr as[xs[hxs hr]];inversion hr;subst generated.
    destruct i as[|i];cbn[nth_error]in hi|-*.
    + inversion hi;subst;exists rc,vi,c;repeat split;assumption||reflexivity.
    + exact(ih incoming classes xs hxs i cv hi).
Qed.
Theorem types_names:forall ops env g k rcs incoming classes generated,
  classRecTysOk ops env g k rcs incoming classes=ret generated->
  map cv_name generated=map(fun rc=>cv_name(B.rs_cvR rc))rcs.
Proof.
  intros ops env g k rcs;induction rcs as[|rc rcs ih];intros incoming classes generated hr.
  - cbn[classRecTysOk]in hr;inversion hr;reflexivity.
  - destruct incoming as[|vi incoming];[discriminate|];destruct classes as[|c classes];[discriminate|].
    cbn[classRecTysOk]in hr;apply bind_ok in hr as[x[hx hr]];apply bind_ok in hr as[xs[hxs hr]];inversion hr;subst generated.
    cbn[map];f_equal;[|exact(ih incoming classes xs hxs)].
    destruct(BlockRecursorFacts.classRecTyOk_generated _ _ _ _ _ _ _ _ hx)as[_[_[_[hn rest]]]];exact hn.
Qed.
Theorem rules_indexed:forall ops envT envR g recOf cvs classes out,
  classRecsRulesOk ops envT envR g recOf cvs classes=ret out->
  forall i cv major rhss,nth_error out i=Some(cv,(major,rhss))->exists c,
    nth_error cvs i=Some cv /\ nth_error classes i=Some c /\ major=nth c(genClasses g)defaultMajor /\
    classRulesOk ops envT envR g recOf cv c(nth c(genCtors g)[])=ret rhss.
Proof.
  intros ops envT envR g recOf cvs;induction cvs as[|cv cvs ih];intros classes out hr i v major rhss hi;
    destruct classes as[|c classes];cbn[classRecsRulesOk]in hr.
  - inversion hr;subst;destruct i;discriminate.
  - inversion hr;subst;destruct i;discriminate.
  - inversion hr;subst;destruct i;discriminate.
  - apply bind_ok in hr as[rs[hrs hr]];apply bind_ok in hr as[rest[hrest hr]];inversion hr;subst out.
    destruct i as[|i];cbn[nth_error]in hi|-*.
    + inversion hi;subst;exists c;repeat split;assumption||reflexivity.
    + exact(ih classes rest hrest i v major rhss hi).
Qed.
Theorem aligned:forall ops envT envR g k rcs incoming classes generated recOf out,
  classRecTysOk ops envT g k rcs incoming classes=ret generated->
  classRecsRulesOk ops envT envR g recOf generated classes=ret out->
  length out=length rcs /\ map cv_name(map fst out)=map(fun rc=>cv_name(B.rs_cvR rc))rcs /\
  forall i cv major rhss,nth_error out i=Some(cv,(major,rhss))->exists rc vi c,
    nth_error rcs i=Some rc /\ nth_error classes i=Some c /\
    classRecTyOk ops envT g k rc vi c=ret cv /\ major=nth c(genClasses g)defaultMajor.
Proof.
  intros ops envT envR g k rcs incoming classes generated recOf out ht hr.
  destruct(BlockRecursorFacts.classRecTysOk_checked _ _ _ _ _ _ _ _ ht)as[hlen[_[hcs hc]]].
  pose proof(proj2(BlockRecursorFacts.classRecsRulesOk_generated _ _ _ _ _ _ _ _ hr))as he.
  rewrite firstn_all2 in he by lia;split.
  - rewrite <-hlen,<-he,length_map;reflexivity.
  - split;[rewrite he;exact(types_names _ _ _ _ _ _ _ _ ht)|].
    intros i cv major rhss hi;destruct(rules_indexed _ _ _ _ _ _ _ _ hr i cv major rhss hi)as[c[hv[hcl[hm hrr]]]].
    destruct(types_indexed _ _ _ _ _ _ _ _ ht i cv hv)as[rc[vi[c'[hri[hvi[hcl' hty]]]]]].
    rewrite hcl in hcl';inversion hcl';subst c';exists rc,vi,c;repeat split;assumption.
Qed.
Lemma pins_unique:forall p block,targetRecPins p block=ret tt->
  NoDup(map(fun rc=>cv_name(B.rs_cvR rc))(B.bs_recs p)).
Proof.
  intros p block hr;unfold targetRecPins in hr.
  do 4(apply bind_ok in hr as[[][_ hr]]).
  apply bind_ok in hr as[[][hu hr]];apply guard_ok in hu as[hu _].
  apply FormerCheckFacts.name_nodup_true;exact hu.
Qed.
End RecursorBatchFacts.
Print Assumptions RecursorBatchFacts.aligned.
