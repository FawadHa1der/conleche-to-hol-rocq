(** Successful declaration checking itself forces both absence of
    duplicates and avoidance of LeanPort's reserved primitive names.
    This is stronger than demanding those two guards as hypotheses. *)
From Stdlib Require Import List Arith Bool Lia NArith.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

From LeanPort Require Import Syntax Checker Declarations Primitives.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData
  PickTable ComposeInfer ComposeAdmit MotiveDeclHistory.
From Joint Require PickInfer PickCert BottomEntry HorizonAdmit GateAdmit AfterRun.

Definition ordinary (n:name) := name_mem n reserved_names=false.

Lemma absent env n : find_decl n env=None -> ~ In n (map decl_name env).
Proof.
  induction env as [|d env ih];cbn [find_decl map In];[tauto|].
  destruct (name_eqb n (decl_name d)) eqn:eq;[discriminate|].
  intros gone [hit|mem].
  - rewrite hit,name_eqb_refl in eq. discriminate.
  - exact (ih gone mem).
Qed.

Lemma guard ns a w i env f out : admit f env (request ns a i w)=Accept out ->
  ordinary (at_name ns i) /\ find_decl (at_name ns i) env=None /\
  out=node ns a i w::env.
Proof.
  unfold request. intro ok. pose proof (BottomEntry.necessary ok) as free.
  split;[exact free|]. unfold exposed,submit,admit,checked_constant in ok.
  rewrite BottomEntry.head,HorizonAdmit.ordinary in ok by exact free.
  destruct (find_decl _ env);[discriminate|]. destruct (2<=?f);[|discriminate].
  cbn [Syntax.bind] in ok. rewrite (GateAdmit.scope_of_read (PickCert.read_value ns a w)) in ok.
  destruct (check f _ _ _ _ _) as [[]| |] in ok;try discriminate.
  injection ok as <-. split;reflexivity.
Qed.

Lemma administrative ns a gs f out :
  check_declarations f [] (inputs ns a gs)=Accept out ->
  out=table ns a gs /\ NoDup (map decl_name out) /\ Forall ordinary (map decl_name out).
Proof.
  induction gs as [|w gs ih] in out|-*.
  - intro ok. injection ok as <-. repeat constructor.
  - cbn [inputs]. rewrite AfterRun.snoc. intros [mid [old next]].
    destruct (ih mid old) as [-> [unique allowed]].
    apply guard in next as [free [new ->]].
    split;[reflexivity|]. split;constructor;try assumption.
    exact (absent new).
Qed.

Theorem guards ns a gs f out : length gs=length ns ->
  check_declarations f [] (inputs ns a gs)=Accept out ->
  separate ns /\ Forall ordinary ns.
Proof.
  intros len ok. apply administrative in ok as [-> [unique allowed]].
  split;[exact (@PickCert.unique ns a gs len unique)|].
  rewrite PickCert.names,len,firstn_all in allowed by lia.
  rewrite Forall_forall in *. intros n mem. apply allowed. exact (proj1 (in_rev ns n) mem).
Qed.

Section Prefix.
Variables (ns:list name) (a:Arrows.tree).
Hypothesis sep:separate ns.
Hypothesis allowed:Forall ordinary ns.

Theorem step gs w f : length gs<length ns -> below (length ns) w ->
  admit f (table ns a gs) (request ns a (length gs) w)=
    if 2<=?f then
      if test (length gs) w then
        if price a w<=?f then Accept (table ns a (w::gs)) else Decline OutOfFuel
      else Reject UnknownConstant
    else Decline OutOfFuel.
Proof.
  intros lt bound.
  assert (free:ordinary (at_name ns (length gs))).
  { rewrite Forall_forall in allowed. apply allowed. now apply nth_In. }
  unfold request,exposed,submit,admit,checked_constant.
  rewrite BottomEntry.head,PickTable.fresh by (try assumption;lia).
  rewrite HorizonAdmit.ordinary by exact free.
  destruct (2<=?f) eqn:enough;[|reflexivity]. cbn [Syntax.bind].
  rewrite (GateAdmit.scope_of_read (PickCert.read_value ns a w)),
    (@PickInfer.checking ns a gs sep ltac:(lia) w f bound),enough.
  destruct (test _ _),(price a w<=?f);reflexivity.
Qed.

Lemma insert gs w f out : length gs<length ns -> below (length ns) w ->
  (admit f (table ns a gs) (request ns a (length gs) w)=Accept out <->
  below (length gs) w /\ price a w<=f /\ out=table ns a (w::gs)).
Proof.
  intros lt bound. rewrite (@step gs w f lt bound).
  pose proof (two a w). rewrite <-inside. unfold test.
  destruct (Nat.leb_spec 2 f), (forallb _ w), (Nat.leb_spec (price a w) f);
    split;try discriminate;try (intros [_ [le _]];lia);try (intros [bad _];discriminate);
    try (intros [_ [_ ->]];reflexivity).
  intro eq. injection eq as <-. auto.
Qed.

Theorem prefix_public gs f out : length gs<=length ns -> Forall (below (length ns)) gs ->
  (check_declarations f [] (inputs ns a gs)=Accept out <->
  valid gs /\ limit a gs<=f /\ out=table ns a gs).
Proof.
  intros len bound. revert out. induction bound as [|w gs small _ ih];intro out.
  - split;[intro eq;injection eq as <-;split;[exact I|split;[apply Nat.le_0_l|reflexivity]]|].
    intros [_ [_ ->]]. reflexivity.
  - cbn [length] in len. cbn [inputs valid limit]. rewrite AfterRun.snoc,Nat.max_lub_iff.
    split.
    + intros [mid [old next]]. apply (ih ltac:(lia)) in old as [ok [free ->]].
      apply (@insert gs w f out len small) in next. tauto.
    + intros [[hit ok] [[le room] eq]]. exists (table ns a gs).
      rewrite (ih ltac:(lia)),(@insert gs w f out len small). auto.
Qed.
End Prefix.

Theorem public ns a gs f out : length gs=length ns -> Forall (below (length ns)) gs ->
  (check_declarations f [] (inputs ns a gs)=Accept out <->
   separate ns /\ Forall ordinary ns /\ valid gs /\ limit a gs<=f /\ out=table ns a gs).
Proof.
  intros len bound. split.
  - intro ok. destruct (@guards ns a gs f out len ok) as [sep free].
    split;[assumption|]. split;[assumption|].
    exact (proj1 (@prefix_public ns a sep free gs f out ltac:(lia) bound) ok).
  - intros [sep [free rest]].
    exact (proj2 (@prefix_public ns a sep free gs f out ltac:(lia) bound) rest).
Qed.

Theorem bridge ns a gs f out : length gs=length ns -> Forall (below (length ns)) gs ->
  (check_declarations f [] (inputs ns a gs)=Accept out <->
   Forall ordinary ns /\ certifiable out /\ limit a gs<=f /\ out=table ns a gs).
Proof.
  intros len bound. rewrite (@public ns a gs f out len bound).
  split.
  - intros [sep [free [good [room ->]]]].
    rewrite (@PickCert.cert ns a gs len bound). auto.
  - intros [free [ok [room ->]]]. rewrite (@PickCert.cert ns a gs len bound) in ok. tauto.
Qed.

Print Assumptions absent.
Print Assumptions guard.
Print Assumptions administrative.
Print Assumptions guards.
Print Assumptions step.
Print Assumptions insert.
Print Assumptions prefix_public.
Print Assumptions public.
Print Assumptions bridge.
