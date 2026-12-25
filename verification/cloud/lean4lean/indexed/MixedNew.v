(** Read mixed request roots through the ordinary forwarding grammar.
    The projection is for syntax and dependency selection only.
    Public checking and execution must keep the original requests. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData PickTable
  NeutralRead NeutralAdmit NeutralBatch.
From Joint Require NeutralRaw SliceNames SliceRaw PickCert SliceDemand.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

(** SliceRaw.title reads a name only on definitions. Keep even a
    malformed assumption's name in the projected sequence and give it
    a non-lambda body so it cannot pass the syntax check. The full
    header stays intact, including the product codomain. *)
Definition project (r:input_decl) :=
  match r with
  | InputAxiom n ps ty unsafe=>
    let val:=match unsafe,ps,ty with
      | false,[],EPi _ _ domain _=>ELam NameAnon BDefault domain (EBVar 0)
      | _,_,_=>EBVar 0
      end in
    InputDefinition HintOpaque n ps ty val InputSafe
  | _=>r
  end.

Lemma titles rs :
  map SliceRaw.title (map project rs) = map NeutralRaw.title rs.
Proof.
  induction rs as [|r rs ih];[reflexivity|].
  cbn [map]. rewrite ih. destruct r;reflexivity.
Qed.

Lemma uses r : SliceDemand.uses (project r) = SliceDemand.uses r.
Proof.
  destruct r as [n ps ty unsafe| | | | ];try reflexivity.
  destruct unsafe;[reflexivity|]. destruct ps;[destruct ty|];reflexivity.
Qed.

Lemma needed rs :
  SliceDemand.needed (map project rs) =
    filter (SliceDemand.outside (map NeutralRaw.title rs)) (flat_map SliceDemand.uses rs).
Proof.
  unfold SliceDemand.needed. rewrite titles. f_equal.
  induction rs as [|r rs ih];[reflexivity|].
  cbn [map flat_map]. now rewrite uses,ih.
Qed.

Lemma forward ns a i o : bound (length ns) o ->
  SliceRaw.formed a ns (project (ask ns a i o)).
Proof.
  intro ok. destruct o as [w|].
  - exists (at_name ns i),(map (at_name ns) w). split.
    + unfold ask,request,value,SliceNames.input,SliceNames.body_of.
      now rewrite SliceNames.translate.
    + now apply SliceNames.part.
  - exists (at_name ns i),[]. split;[reflexivity|]. intros n bad. contradiction.
Qed.

Lemma recover ns a i r : at_name ns i=NeutralRaw.title r ->
  SliceRaw.formed a ns (project r) ->
  exists o,r=ask ns a i o /\ bound (length ns) o.
Proof.
  intros back (n & calls & eq & sub). destruct r as [k ps ty unsafe|h k ps ty val safety| | | ];
    try discriminate.
  - cbn [NeutralRaw.title] in back. unfold SliceNames.input,exposed,submit in eq.
    cbn [project] in eq. destruct unsafe;[discriminate|].
    injection eq as _ params header _. subst ps ty. exists None.
    split;[unfold ask;now rewrite back|exact I].
  - cbn [project] in eq. rewrite eq in back.
    destruct (SliceNames.translate_back sub) as (w & scope & spell).
    exists (Some w). split;[|exact scope].
    rewrite eq. change (at_name ns i=n) in back.
    unfold ask,request,value,SliceNames.input,SliceNames.body_of.
    now rewrite <-spell,SliceNames.translate,back.
Qed.

Lemma bodies ns a xs more : Forall (bound (length ns)) more ->
  Forall (SliceRaw.formed a ns) (map project (requests ns a xs more)).
Proof.
  induction 1 as [|o ys ok _ ih];[constructor|].
  cbn [requests]. rewrite map_app. apply Forall_app. split;[exact ih|].
  constructor;[now apply forward|constructor].
Qed.

Lemma assemble p a xs rs : length (xs:rows)=length (p:list name) ->
  forall ns,firstn (length xs+length rs) ns=NeutralRaw.names p rs ->
    Forall (SliceRaw.formed a ns) (map project rs) ->
    exists more,length more=length rs /\ Forall (bound (length ns)) more /\
      rs=requests ns a xs more.
Proof.
  intro len. induction rs as [|r rs ih] using rev_ind;intros ns names ok.
  - exists []. repeat split;constructor.
  - rewrite map_app,Forall_app in ok. destruct ok as [prev last].
    unfold NeutralRaw.names in names.
    rewrite length_app,map_app,app_assoc in names.
    set (i:=length xs+length rs).
    assert (lt:i<length ns).
    { pose proof (f_equal (@length name) names) as measure.
      rewrite length_firstn,!length_app,length_map in measure.
      cbn [map length] in measure. unfold i. lia. }
    replace (length xs+(length rs+length [r])) with (S i) in names
      by (cbn [length];unfold i;lia).
    rewrite PickCert.prefix in names by assumption.
    apply app_inj_tail in names as [front back].
    destruct (ih ns front prev) as (ys & size & scope & equal).
    destruct (@recover ns a i r back (Forall_inv last)) as [o [same small]].
    exists (o::ys). split;[rewrite length_app;cbn [length];lia|]. split;[now constructor|].
    cbn [requests]. rewrite <-equal,length_app.
    replace (length ys+length xs) with i by (unfold i;lia).
    now rewrite same.
Qed.

Theorem batch p a rs xs : length (xs:rows)=length (p:list name) ->
  ((exists more,rs=NeutralBatch.requests (NeutralRaw.names p rs) a xs more /\
      Forall (NeutralAdmit.bound (length (NeutralRaw.names p rs))) more) <->
   Forall (SliceRaw.formed a (NeutralRaw.names p rs)) (map project rs)).
Proof.
  intro len. set (ns:=NeutralRaw.names p rs).
  split.
  - intros [more [eq scope]]. rewrite eq. now apply bodies.
  - intro ok.
    assert (size:length ns=length xs+length rs) by
      (unfold ns,NeutralRaw.names;rewrite length_app,length_map;lia).
    destruct (@assemble p a xs rs len ns ltac:(rewrite <-size,firstn_all;reflexivity) ok)
      as (more & _ & scope & eq).
    now exists more.
Qed.

Print Assumptions titles.
Print Assumptions uses.
Print Assumptions needed.
Print Assumptions forward.
Print Assumptions recover.
Print Assumptions bodies.
Print Assumptions assemble.
Print Assumptions batch.
