(** Recover a dictionary-independent criterion on actual first-visible
    declarations. Positions are only needed when going back to graphs. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData PickTable.
From Joint Require PickRead AppendPickCore AppendPickBatch.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
From Joint Require Import SliceNames AppendPickCore.
From Joint Require PickCert.

Definition title d :=
  match d with InputDefinition _ n _ _ _ _=>n | _=>NameAnon end.
Definition formed a ns r :=
  exists n xs,r=input a n xs /\ incl xs ns.

Lemma headers ns a old more : length (more++old)<=length ns ->
  firstn (length old) ns++map title (requests ns a old more)=firstn (length (more++old)) ns.
Proof.
  induction more as [|w gs ih];intro len;[cbn;now rewrite app_nil_r|].
  cbn [requests List.app length] in *. rewrite map_app,app_assoc,ih,PickCert.prefix by lia.
  reflexivity.
Qed.

Lemma bodies ns a old more : Forall (below (length ns)) more ->
  Forall (formed a ns) (requests ns a old more).
Proof.
  induction 1 as [|w gs small _ ih];[constructor|].
  cbn [requests]. apply Forall_app. split;[assumption|].
  constructor;[|constructor]. exists (at_name ns (length (gs++old))),(map (at_name ns) w).
  split;[unfold request,input,value,body_of;now rewrite translate|now apply part].
Qed.

Lemma assemble p a old rs : length old=length p ->
  forall ns,firstn (length old+length rs) ns=p++map title rs ->
    Forall (formed a ns) rs ->
    exists more,length more=length rs /\ Forall (below (length ns)) more /\
      rs=requests ns a old more.
Proof.
  intro len. induction rs as [|r rs ih] using rev_ind;intros ns names ok.
  - exists []. repeat split;constructor.
  - rewrite Forall_app in ok. destruct ok as [prev last].
    inversion last as [|? ? [n [xs [eq sub]]] _];subst r.
    rewrite length_app,map_app,app_assoc in names.
    set (i:=length old+length rs).
    assert (lt:i<length ns).
    { pose proof (f_equal (@length name) names) as measure.
      rewrite length_firstn,!length_app,length_map in measure. cbn [map length] in measure. unfold i. lia. }
    replace (length old+(length rs+length [input a n xs])) with (S i) in names
      by (cbn [length];unfold i;lia).
    rewrite PickCert.prefix in names by assumption.
    change (firstn i ns++[at_name ns i]=(p++map title rs)++[n]) in names.
    apply app_inj_tail in names as [front back].
    destruct (ih ns front prev) as (gs & size & bound & rest).
    destruct (translate_back sub) as (w & small & ws).
    exists (w::gs). split;[rewrite length_app;cbn [length];lia|]. split;[now constructor|].
    cbn [requests]. rewrite <-rest,length_app.
    replace (length gs+length old) with i by (unfold i;lia).
    unfold request,input,value,body_of. rewrite <-ws,translate,back. reflexivity.
Qed.

Theorem raw p a env rs :
  AppendPickBatch.grammar p a env rs <->
  readable p a env /\ Forall (formed a (p++map title rs)) rs.
Proof.
  split.
  - intros (ns & old & more & first & read & size & bound & ->).
    split;[now exists old|].
    rewrite first,headers,size,firstn_all by lia. now apply bodies.
  - intros [[old read] forms].
    pose proof read as prev. apply PickRead.slice in prev as [_ [len _]].
    set (ns:=p++map title rs) in *.
    assert (size:length ns=length old+length rs) by (unfold ns;rewrite length_app,length_map;lia).
    destruct (@assemble p a old rs len ns ltac:(rewrite <-size,firstn_all;reflexivity) forms)
      as (more & n & bound & matched).
    exists ns,old,more. split.
    + unfold ns. rewrite firstn_app,len,firstn_all,Nat.sub_diag. now rewrite app_nil_r.
    + split;[assumption|]. split;[rewrite length_app;lia|auto].
Qed.

Print Assumptions headers.
Print Assumptions bodies.
Print Assumptions assemble.
Print Assumptions raw.
