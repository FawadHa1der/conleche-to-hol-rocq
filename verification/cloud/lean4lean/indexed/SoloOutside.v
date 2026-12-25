(** In width three the four classes of outside probes are forced by
    total collapse itself. Mask the comparison by a common expression
    whenever the marker is active. A free marker line at price five
    leaves just the low cut to decide. A different mask forces the
    last test to detect the outside line. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import StratClosed SharedLevel MarkerWorld FilterHit SignalRoute PeakCuts FlatList.
From Joint Require DeepLower GuardCover SideStatic PeakMachine.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation val := vlevel_eval.
Local Abbreviation total := (PeakMachine.total 1 1).
Local Abbreviation x := (VLParam 0).
Local Abbreviation y := (VLParam 1).
Local Abbreviation t := (VLParam 2).
Local Abbreviation plus2 u := (VLSucc (VLSucc u)).
Local Abbreviation plus4 u := (plus2 (plus2 u)).

Definition anchor := VLIMax (VLMax (VLSucc y) (VLIMax (plus4 y) t)) y.
Definition block := VLIMax (VLMax (plus2 y) (VLIMax (plus4 y) t)) y.
Definition mask v w u := VLMax u (VLIMax (VLMax w v) x).
Definition quiet w := mask (plus4 x) w.
Definition busy := mask t SideStatic.c'.

Lemma low u : hit 1 1 u 4 <->
  val [1] u<=4 \/ val [0;3;0] u<=4 \/ val [0;1;2] u<=4 \/ val [0;2;1] u<=4.
Proof.
  unfold hit. rewrite (@GuardCover.sufficient 1 1).
  change (GuardCover.batch 1 1) with [[1];[0;3;0];[0;1;2];[0;2;1]].
  split.
  - intros (r & [<-|[<-|[<-|[<-|[]]]]] & lo & _);auto.
  - intros [lo|[lo|[lo|lo]]];
      [exists [1]|exists [0;3;0]|exists [0;1;2]|exists [0;2;1]];
      (split;[cbn [In];tauto|split;[assumption|vm_compute;lia]]).
Qed.

Lemma yes u j : vlevel_wf 3 u -> val [] u=0 ->
  (val [1] u<=4 \/ val [0;3;0] u<=4 \/ val [0;1;2] u<=4 \/ val [0;2;1] u<=4) ->
  j<=1 -> route 1 1 j u -> val (line 1 1 j 0) u<=5 -> total u.
Proof.
  intros wf zero lo bound free cheap. apply (@classify 1 1 u wf).
  split;[assumption|]. split;[now apply low|]. split.
  - exact (@route_hit 1 1 u 5 j free cheap).
  - right;exists j;auto.
Qed.

Lemma no u : vlevel_wf 3 u -> 4<val [1] u -> 4<val [0;3;0] u ->
  4<val [0;1;2] u -> 4<val [0;2;1] u -> ~total u.
Proof.
  intros wf p a b c ok. apply (@classify 1 1 u wf) in ok as [_ [lo _]].
  apply low in lo;lia.
Qed.

Lemma blocked : ~total (busy SideStatic.c').
Proof.
  intro ok. apply (@classify 1 1 (busy SideStatic.c') ltac:(vm_compute;repeat split;lia)) in ok as
    [_ [_ [_ [[i [small off]]|[i [small off]]]]]].
  - destruct i as [|[|i]];[discriminate|discriminate|lia].
  - destruct i as [|[|i]];[| |lia];unfold route in off;vm_compute in off;lia.
Qed.

Lemma visible v w u r :
  val r (mask v w u) <> val r (mask v w w) ->
  val r u<=val r w ->
  nth 0 r 0=0 /\ val r u<>val r w.
Proof.
  unfold mask. cbn [vlevel_eval]. unfold vlevel_imax_nat. destruct (nth 0 r 0);lia.
Qed.

Lemma solo r : val r (quiet block anchor) <> val r (quiet block block) ->
  nth 0 r 0=0 /\ 0<nth 1 r 0 /\ nth 2 r 0=0.
Proof.
  intro diff. apply visible in diff;unfold anchor,block in *;
    cbn [vlevel_eval] in *;unfold vlevel_imax_nat in *;
    destruct (nth 1 r 0),(nth 2 r 0);lia.
Qed.

Lemma leftward r :
  val r (quiet SideStatic.a' SideStatic.a) <> val r (quiet SideStatic.a' SideStatic.a') ->
  nth 0 r 0=0 /\ 0<nth 2 r 0 /\ nth 2 r 0<nth 1 r 0.
Proof.
  intro diff. apply visible in diff;unfold SideStatic.a,SideStatic.a' in *;
    cbn [vlevel_eval] in *;unfold vlevel_imax_nat in *;
    destruct (nth 1 r 0),(nth 2 r 0);lia.
Qed.

Lemma rightward r :
  val r (quiet SideStatic.b' SideStatic.b) <> val r (quiet SideStatic.b' SideStatic.b') ->
  nth 0 r 0=0 /\ 0<nth 1 r 0 /\ nth 1 r 0<=nth 2 r 0 /\ nth 2 r 0<=2.
Proof.
  intro diff. apply visible in diff;unfold SideStatic.b,SideStatic.b' in *;
    cbn [vlevel_eval] in *;rewrite ?strat_numeral_eval in *;unfold vlevel_imax_nat in *;
    destruct (nth 1 r 0),(nth 2 r 0);lia.
Qed.

Lemma far r :
  val r (busy SideStatic.c) <> val r (busy SideStatic.c') ->
  nth 0 r 0=0 /\ 0<nth 1 r 0 /\ nth 1 r 0<nth 2 r 0 /\ 5<nth 2 r 0.
Proof.
  intro diff. apply visible in diff;unfold SideStatic.c,SideStatic.c' in *;
    cbn [vlevel_eval] in *;rewrite ?strat_numeral_eval in *;unfold vlevel_imax_nat in *;
    destruct (nth 1 r 0);lia.
Qed.

Definition outside (r:list nat) := (nth 0 r 0 =? 0) && (0 <? nth 1 r 0).
Lemma include_outside qs r : In r qs -> nth 0 r 0=0 -> 0<nth 1 r 0 ->
  In r (filter outside qs).
Proof.
  intros mem off on. apply filter_In. split;[assumption|].
  unfold outside. rewrite andb_true_iff,Nat.eqb_eq,Nat.ltb_lt;auto.
Qed.

Theorem lower D qs read : 5<=D -> works 1 1 D qs read ->
  4<=length (filter (fun r=> (nth 0 r 0 =? 0) && (0 <? nth 1 r 0)) qs).
Proof.
  intros deep ok.
  assert (ask:forall u v,vlevel_wf 3 u -> vlevel_wf 3 v -> depth u<=5 -> depth v<=5 ->
    total u -> ~total v -> exists r,In r qs /\ val r u<>val r v).
  { intros u v fu fv du dv. apply (@DeepLower.distinguish 1 1 D qs read u v ok fu fv);lia. }
  assert (first:exists r,In r qs /\ nth 0 r 0=0 /\ 0<nth 1 r 0 /\ nth 2 r 0=0).
  { destruct (@ask (quiet block anchor) (quiet block block)
      ltac:(vm_compute;repeat split;lia) ltac:(vm_compute;repeat split;lia)
      ltac:(vm_compute;lia) ltac:(vm_compute;lia)
      ltac:(apply (@yes _ 1);vm_compute;intuition lia)
      ltac:(apply no;vm_compute;repeat split;lia)) as (r & mem & diff).
    exists r;auto using solo. }
  assert (second:exists r,In r qs /\ nth 0 r 0=0 /\ 0<nth 2 r 0 /\ nth 2 r 0<nth 1 r 0).
  { destruct (@ask (quiet SideStatic.a' SideStatic.a) (quiet SideStatic.a' SideStatic.a')
      ltac:(vm_compute;repeat split;lia) ltac:(vm_compute;repeat split;lia)
      ltac:(vm_compute;lia) ltac:(vm_compute;lia)
      ltac:(apply (@yes _ 1);vm_compute;intuition lia)
      ltac:(apply no;vm_compute;repeat split;lia)) as (r & mem & diff).
    exists r;auto using leftward. }
  assert (third:exists r,In r qs /\ nth 0 r 0=0 /\ 0<nth 1 r 0 /\
    nth 1 r 0<=nth 2 r 0 /\ nth 2 r 0<=2).
  { destruct (@ask (quiet SideStatic.b' SideStatic.b) (quiet SideStatic.b' SideStatic.b')
      ltac:(vm_compute;repeat split;lia) ltac:(vm_compute;repeat split;lia)
      ltac:(vm_compute;lia) ltac:(vm_compute;lia)
      ltac:(apply (@yes _ 1);vm_compute;intuition lia)
      ltac:(apply no;vm_compute;repeat split;lia)) as (r & mem & diff).
    exists r;auto using rightward. }
  assert (fourth:exists r,In r qs /\ nth 0 r 0=0 /\ 0<nth 1 r 0 /\
    nth 1 r 0<nth 2 r 0 /\ 5<nth 2 r 0).
  { destruct (@ask (busy SideStatic.c) (busy SideStatic.c')
      ltac:(vm_compute;repeat split;lia) ltac:(vm_compute;repeat split;lia)
      ltac:(vm_compute;lia) ltac:(vm_compute;lia)
      ltac:(apply (@yes _ 0);vm_compute;intuition lia) blocked) as (r & mem & diff).
    exists r;auto using far. }
  destruct first as (a & ma & oa & ya & ta).
  destruct second as (b & mb & ob & tb & yb).
  destruct third as (c & mc & oc & yc & tc & bound).
  destruct fourth as (d & md & od & yd & td & high).
  change (length [a;b;c;d]<=length (filter outside qs)).
  apply NoDup_incl_length.
  - constructor;[cbn [In];intros [<-|[<-|[<-|[]]]];lia|].
    constructor;[cbn [In];intros [<-|[<-|[]]];lia|].
    constructor;[cbn [In];intros [<-|[]];lia|].
    constructor;[cbn;tauto|constructor].
  - intros r [<-|[<-|[<-|[<-|[]]]]];apply include_outside;auto;lia.
Qed.

Print Assumptions low.
Print Assumptions yes.
Print Assumptions no.
Print Assumptions blocked.
Print Assumptions visible.
Print Assumptions solo.
Print Assumptions leftward.
Print Assumptions rightward.
Print Assumptions far.
Print Assumptions include_outside.
Print Assumptions lower.
