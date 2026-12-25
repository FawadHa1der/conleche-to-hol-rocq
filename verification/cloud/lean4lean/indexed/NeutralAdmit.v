(** A prefix may contain forwarding definitions and assumptions.
    All selected old names have the same unary type. Everything
    else, except the future titles, is irrelevant to public checking. *)
From Stdlib Require Import List Arith Bool Lia NArith.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomView BottomSelf PrefixMatchAlias SeedTower ComposeData.
From Joint Require SpineInfer.
From Joint Require Import PickTable AtomCost ComposeInfer ComposeAdmit.
From Joint Require BottomCost BottomCheck BottomCompare BottomInfer
  BottomSelfBill CrossBase ReferenceInfer.

From Joint Require Import AppendPickCore.
From Joint Require PickInfer PickRead.

From Joint Require Import NeutralRead.
From Joint Require PickAdmit BottomEntry HorizonAdmit GateAdmit PickCert.

Definition ready ns a env xs :=
  visible ns a env xs /\ clear_at ns env (length xs) (length ns).
Definition bound n (o:option word) := match o with Some w=>below n w | None=>True end.
Definition fee a (o:option word) := match o with Some w=>price a w | None=>2 end.
Definition ask ns a i (o:option word) :=
  match o with
  | Some w=>request ns a i w
  | None=>submit assumption (at_name ns i) [] (paint (D a)) (EBVar 0)
  end.
Definition put ns a i (o:option word) :=
  match o with Some w=>node ns a i w | None=>ax ns a i end.

Section Prefix.
Variables (ns:list name) (a:Arrows.tree) (gs:rows) (env:environment).
Hypothesis state:ready ns a env gs.

Lemma missing w x n g : below (length ns) w -> ~below (length gs) w ->
  BottomInfer.step env (S n) g (calls ns w x)=Reject UnknownConstant.
Proof.
  intro bound. induction bound as [|j u lt _ ih];intro bad;[exfalso;apply bad;constructor|].
  change ((ty <- BottomInfer.step env (S n) g (ReferenceInfer.ref (at_name ns j)) ;;
     BottomInfer.use env (S n) g ty (calls ns u x))=Reject UnknownConstant).
  unfold BottomInfer.step at 1. destruct (lt_dec j (length gs)) as [ok|later].
  - destruct (@NeutralRead.lookup ns a env gs j (proj1 state) ok) as [o hit].
    assert (one:exists s v,find_decl (at_name ns j) env=Some (entry s (at_name ns j) [] (paint (D a)) v)).
    { destruct o as [w|].
      - exists exposed,(value ns a w). exact (proj2 hit).
      - exists assumption,(EBVar 0). exact hit. }
    destruct one as [s [v get]]. rewrite (@ReferenceInfer.lookup _ _ s _ v (S n) g true get).
    cbn [Syntax.bind]. unfold BottomInfer.use. cbn [D paint].
    rewrite CrossBase.whnf_pi. cbn [Syntax.bind]. rewrite ih;[reflexivity|].
    intro rest. apply bad. now constructor.
  - unfold ReferenceInfer.ref. cbn [infer_step]. unfold get_constant.
    rewrite ((proj2 state) j ltac:(lia) lt). reflexivity.
Qed.

Lemma inner w n : below (length ns) w ->
  BottomInfer.step env (S n) (ctx [a]) (calls ns w (EBVar 0))=
    BottomCost.answer (S n) (sample_of a (map (fun _=>[]) gs) w).
Proof.
  intro bound. unfold sample_of. rewrite length_map. destruct (forallb _ w) eqn:test.
  - apply inside in test. change (EBVar 0) with (body (var 0)).
    rewrite (spine ns a),(@SpineInfer.step _ _ [a] (var 0) (S n)
      (@NeutralRead.found ns a env gs w (proj1 state) test)),PickInfer.cost. reflexivity.
  - rewrite missing;[reflexivity|assumption|]. now rewrite <-inside,test.
Qed.

Lemma inference w n : below (length ns) w ->
  infer (S (S n)) env [] empty_context (value ns a w)=
  if test (length gs) w then
    if Nat.max 1 (level a w)<=?S n then Accept (paint (D a)) else Decline OutOfFuel
  else Reject UnknownConstant.
Proof.
  intro bound.
  pose proof (@BottomInfer.binding env (S n) empty_context a _
    (sample_of a (map (fun _=>[]) gs) w) (@inner w n bound)) as run.
  change (infer (S (S n)) env [] empty_context (value ns a w)=
    BottomCost.answer (S n) (bind_cost a (sample_of a (map (fun _=>[]) gs) w))) in run.
  rewrite run. unfold BottomCost.answer,sample_of,test. rewrite length_map.
  destruct (forallb _ w);reflexivity.
Qed.

Theorem checking w f : below (length ns) w ->
  check f env [] empty_context (value ns a w) (paint (D a))=
    if 2<=?f then
      if test (length gs) w then
        if price a w<=?f then Accept tt else Decline OutOfFuel
      else Reject UnknownConstant
    else Decline OutOfFuel.
Proof.
  intro bound.
  unfold check. rewrite BottomCheck.sort.
  destruct f as [|[|n]];try reflexivity. cbn [Syntax.bind Nat.leb].
  rewrite (@inference w n bound). destruct (test _ _);[|reflexivity].
  unfold price. destruct (Nat.leb_spec (Nat.max 1 (level a w)) (S n)).
  - cbn [Syntax.bind]. rewrite BottomCheck.conversion,(proj2 (BottomCompare.agrees _ _) eq_refl).
    destruct (Nat.leb_spec (BottomCompare.bill (D a) (D a)) (S (S n))),
      (Nat.leb_spec (Nat.max (S (Nat.max 1 (level a w))) (BottomCompare.bill (D a) (D a))) (S (S n)));
      try lia;reflexivity.
  - destruct (Nat.leb_spec (Nat.max (S (Nat.max 1 (level a w))) (BottomCompare.bill (D a) (D a))) (S (S n)));[lia|reflexivity].
Qed.


Lemma guard o f out : admit f env (ask ns a (length gs) o)=Accept out ->
  PickAdmit.ordinary (at_name ns (length gs)) /\ find_decl (at_name ns (length gs)) env=None /\
  out=put ns a (length gs) o::env.
Proof.
  destruct o as [w|];[apply PickAdmit.guard|]. cbn [ask put].
  intro ok. pose proof (BottomEntry.necessary ok) as free.
  unfold submit,admit,checked_constant in ok. rewrite free,BottomEntry.head in ok.
  destruct (find_decl _ env);[discriminate|]. destruct (2<=?f);[|discriminate].
  injection ok as <-. auto.
Qed.
Hypothesis free:PickAdmit.ordinary (at_name ns (length gs)).
Theorem step w f : length gs<length ns -> below (length ns) w ->
  admit f env (request ns a (length gs) w)=
    if 2<=?f then
      if test (length gs) w then
        if price a w<=?f then Accept ((node ns a (length gs) w::env)) else Decline OutOfFuel
      else Reject UnknownConstant
    else Decline OutOfFuel.
Proof.
  intros lt bound.
  unfold request,exposed,submit,admit,checked_constant.
  rewrite BottomEntry.head,((proj2 state) (length gs) (le_n _) lt).
  rewrite HorizonAdmit.ordinary by exact free.
  destruct (2<=?f) eqn:enough;[|reflexivity]. cbn [Syntax.bind].
  rewrite (GateAdmit.scope_of_read (PickCert.read_value ns a w)),
    (@checking w f bound),enough.
  destruct (test _ _),(price a w<=?f);reflexivity.
Qed.

Lemma insert w f out : length gs<length ns -> below (length ns) w ->
  (admit f env (request ns a (length gs) w)=Accept out <->
  below (length gs) w /\ price a w<=f /\ out=(node ns a (length gs) w::env)).
Proof.
  intros lt bound. rewrite (@step w f lt bound).
  pose proof (two a w). rewrite <-inside. unfold test.
  destruct (Nat.leb_spec 2 f), (forallb _ w), (Nat.leb_spec (price a w) f);
    split;try discriminate;try (intros [_ [le _]];lia);try (intros [bad _];discriminate);
    try (intros [_ [_ ->]];reflexivity).
  intro eq. injection eq as <-. auto.
Qed.


Theorem one o f out : length gs<length ns -> bound (length ns) o ->
  (admit f env (ask ns a (length gs) o)=Accept out <->
  bound (length gs) o /\ fee a o<=f /\ out=put ns a (length gs) o::env).
Proof.
  destruct o as [w|];[apply insert|]. intros lt _. cbn [ask put fee bound].
  unfold submit,admit,checked_constant. unfold PickAdmit.ordinary in free.
  rewrite free,BottomEntry.head,((proj2 state) _ (le_n _) lt).
  destruct (Nat.leb_spec 2 f).
  - split;[intro ok;injection ok as <-;auto|intros [_ [_ ->]];reflexivity].
  - split;[discriminate|intros [_ [bad _]];lia].
Qed.
End Prefix.

Print Assumptions missing.
Print Assumptions inner.
Print Assumptions inference.
Print Assumptions checking.
Print Assumptions guard.
Print Assumptions step.
Print Assumptions insert.
Print Assumptions one.
