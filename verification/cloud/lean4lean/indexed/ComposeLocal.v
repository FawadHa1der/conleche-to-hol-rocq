(** The public check of a nonempty chain differs from that of its
    local argument by just one constraint on fuel, independent of
    the length, choice or expansion cost of the referenced constants.
    Recover visibility and well-typedness from successful public calls. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping TypingLemmas StrongTyping PatternConfluence EnvDeclTheory
  InjectivityPreservation.
From Joint Require Import Arrows LabelledProgram CallReader BottomWorld BottomView
  PrefixMatchAlias PrefixMatch PrefixMatchBridge PrefixMatchStream MotiveDeclHistory
  ComposeData ComposeTable ComposeTyped AtomCost.
From Joint Require ComposeCert ComposeInfer ComposeAdmit BottomCheck BottomCost
  BottomPublic BottomCompare SpineInfer SpineType.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Lemma bill a b : BottomCompare.same a b=true ->
  BottomCompare.bill a b=BottomCompare.bill a a /\
  BottomCompare.bill b a=BottomCompare.bill a a /\
  paint a=paint b.
Proof.
  rewrite BottomCompare.agrees. revert b.
  induction a as [i|a ia b ib];intros [j|x y] eq;try discriminate.
  - repeat split.
  - injection eq as l r.
    destruct (ia x l) as [p [q u]]. destruct (ib y r) as [s [t v]].
    assert (both:paint (arr a b)=paint (arr x y)) by (cbn [paint];now rewrite u,v).
    cbn [BottomCompare.bill]. rewrite <-both,p,q,s,t.
    rewrite (proj2 (BottomCompare.agrees a x) l),(proj2 (BottomCompare.agrees x a) (eq_sym l)),
      (proj2 (BottomCompare.agrees a a) eq_refl). repeat split.
Qed.

Definition passes a f s :=
  BottomCheck.price s a<=f /\ BottomCheck.decision s a=Accept tt.

Lemma supply a f s : passes a f (BottomCost.supplied a a s) <->
  passes a f s /\ S (BottomCompare.bill a a)<=f.
Proof.
  unfold passes. destruct s as [k [b|e]];unfold BottomCost.supplied;cbn [fst snd].
  - destruct (BottomCompare.same a b) eqn:ok.
    + destruct (@bill a b ok) as [p [q _]].
      apply BottomCompare.agrees in ok.
      unfold BottomCheck.price,BottomCheck.decision,require. cbn [fst snd].
      rewrite p,q,(proj2 (BottomCompare.agrees b a) (eq_sym ok)),
        (proj2 (BottomCompare.agrees a a) eq_refl). intuition lia.
    + assert (miss:BottomCompare.same b a=false).
      { destruct (BottomCompare.same b a) eqn:m;[|reflexivity].
        apply BottomCompare.agrees in m. apply eq_sym,BottomCompare.agrees in m. congruence. }
      unfold BottomCheck.decision,require. cbn [snd]. rewrite miss. intuition discriminate.
  - unfold BottomCheck.decision. cbn [snd]. intuition discriminate.
Qed.

Lemma cost a G w t f : passes a f (SpineInfer.cost (edges a w) G t) <->
  passes a f (BottomCost.analyze G t) /\ S (ComposeInfer.level a w)<=f.
Proof.
  induction w as [|i w ih].
  - change (passes a f (BottomCost.analyze G t) <-> passes a f (BottomCost.analyze G t) /\ 1<=f).
    unfold passes,BottomCheck.price. intuition lia.
  - change (passes a f (BottomCost.supplied a a (SpineInfer.cost (edges a w) G t)) <->
      passes a f (BottomCost.analyze G t) /\ S (BottomCompare.bill a a)<=f).
    rewrite supply,ih. destruct w;cbn [ComposeInfer.level];intuition lia.
Qed.

Lemma visible a gs G w t f :
  check f (table a gs) [] (ctx G) (calls w (body t)) (paint a)=Accept tt ->
  below (length gs) w.
Proof.
  unfold check. rewrite BottomCheck.sort. destruct f as [|[|n]];try discriminate.
  cbn [Syntax.bind Nat.leb]. destruct (forallb (fun i=>i<?length gs) w) eqn:see.
  - intro. now apply ComposeInfer.inside.
  - assert (bad:~below (length gs) w) by now rewrite <-ComposeInfer.inside,see.
    assert (miss:infer (S (S n)) (table a gs) [] (ctx G) (calls w (body t))=Reject UnknownConstant)
      by exact (@ComposeInfer.missing a gs w _ n (ctx G) bad).
    now rewrite miss.
Qed.

Lemma test a f s :
  ((if BottomCheck.price s a<=?f then BottomCheck.decision s a else Decline OutOfFuel)=Accept tt <->
   passes a f s).
Proof.
  unfold passes. destruct (Nat.leb_spec (BottomCheck.price s a) f);[tauto|].
  split;[discriminate|intros [bad _];lia].
Qed.

Theorem checking a gs G w t f :
  check f (table a gs) [] (ctx G) (calls w (body t)) (paint a)=Accept tt <->
  below (length gs) w /\
  check f (table a gs) [] (ctx G) (body t) (paint a)=Accept tt /\
  S (ComposeInfer.level a w)<=f.
Proof.
  destruct (forallb (fun i=>i<?length gs) w) eqn:see.
  - apply ComposeInfer.inside in see.
    rewrite (spine a),(@SpineInfer.checking _ _ G t a f (@found a gs w see)),BottomCheck.public,
      !test,cost. tauto.
  - assert (bad:~below (length gs) w) by now rewrite <-ComposeInfer.inside,see.
    split;[intro yes;contradict bad;exact (@visible a gs G w t f yes)|tauto].
Qed.

Definition price a gs G w t :=
  Nat.max (ComposeAdmit.limit a gs)
    (Nat.max (BottomCheck.price (BottomCost.analyze G t) a) (S (ComposeInfer.level a w))).
Definition executes a gs G w t f :=
  exists e, check_declarations f [] (inputs a gs)=Accept e /\
    check f e [] (ctx G) (calls w (body t)) (paint a)=Accept tt.

Theorem correspondence a gs G w t f :
  executes a gs G w t f <->
  price a gs G w t<=f /\
  exists tr E, certified (table a gs) tr E /\
    VHasType E 0 (telescope G) (ComposeCert.invoke w (labelled B t)) (A a).
Proof.
  unfold executes,price. rewrite !Nat.max_lub_iff.
  split.
  - intros [e [hist yes]]. apply ComposeAdmit.public in hist as [ok [limit ->]].
    destruct (proj2 (ComposeCert.cert a gs) ok) as (tr & E & state).
    apply checking in yes as [vis [local enough]].
    apply (@BottomPublic.checking (table a gs) E (VEnvDeclsWF_to_VEnvWF (history state))
      (safe state) 0 G t a f) in local as [lo ty].
    split;[auto|]. exists tr,E. exact (conj state (@ComposeCert.checked a gs tr E state G w _ vis ty)).
  - intros [[limit [lo enough]] (tr & E & state & ty)].
    pose proof (proj1 (ComposeCert.cert a gs) (ex_intro _ tr (ex_intro _ E state))) as ok.
    pose proof (@ComposeCert.necessary a gs tr E state G w _ (ex_intro _ _ ty)) as vis.
    exists (table a gs). rewrite ComposeAdmit.public,checking. split;[auto|].
    split;[exact vis|]. split;[|exact enough].
    rewrite (@BottomPublic.checking (table a gs) E (VEnvDeclsWF_to_VEnvWF (history state))
      (safe state) 0 G t a f). split;[exact lo|].
    set (k:=BottomCheck.price (SpineInfer.cost (edges a w) G t) a).
    apply (@from_call a gs tr E G state w t k vis).
    rewrite (spine a),(@SpineType.checking _ tr E state _ G t a k (@found a gs w vis)),same.
    exact (conj (Nat.le_refl k) ty).
Qed.

Theorem run a gs G w t f : executes a gs G w t f ->
  exists tr E, certified (table a gs) tr E /\ behavior a gs E G w t.
Proof.
  intros [e [hist yes]]. apply ComposeAdmit.public in hist as [ok [_ ->]].
  destruct (proj2 (ComposeCert.cert a gs) ok) as (tr & E & state).
  exists tr,E. split;[assumption|].
  exact (@checked_call a gs tr E G state w t f (@visible a gs G w t f yes) yes).
Qed.

Print Assumptions bill.
Print Assumptions supply.
Print Assumptions cost.
Print Assumptions visible.
Print Assumptions test.
Print Assumptions checking.
Print Assumptions correspondence.
Print Assumptions run.
