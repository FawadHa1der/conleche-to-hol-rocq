(** Five disjoint probes on each single outside face. The first pair
    prices a low cut on the bare axis, the second prices a high cut
    there. In the latter pair the opposite axis is free but too costly
    to pay for the high cut. The signal requires three more regions. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import StratClosed SharedLevel MarkerWorld FilterHit SignalRoute PeakCuts FlatList.
From Joint Require DeepPoint DeepLower GuardCover PeakBatch PeakMachine.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation val := vlevel_eval.
Local Abbreviation total := (PeakMachine.total 1 2).
Local Abbreviation inc := DeepPoint.add.
Local Abbreviation x := (VLParam 0).
Local Abbreviation t := (VLParam 3).
Local Abbreviation m := VLMax.
Local Abbreviation g := VLIMax.
Local Abbreviation six := (inc 6 VLZero).
Local Abbreviation slot i r := (nth i r 0).

Definition blocked n xs u :=
  forallb (fun r=>n <? val r u) xs=true.

Lemma screen n xs u :
  blocked n xs u -> ~exists r,In r xs /\ leap u (out 1 2) n r.
Proof.
  unfold blocked. rewrite forallb_forall.
  intros high (r & mem & lo & _). specialize (high r mem).
  apply Nat.ltb_lt in high. lia.
Qed.

Definition yes u a b j :=
  val [] u=0 /\ leap u (out 1 2) 5 a /\ leap u (out 1 2) 6 b /\
  j<=2 /\ route 1 2 j u.

Lemma good u a b j : vlevel_wf 4 u -> yes u a b j -> total u.
Proof.
  intros wf (zero & low & high & bound & free). apply (@classify 1 2 u wf).
  split;[exact zero|]. split;[now exists a|]. split;[now exists b|].
  right;now exists j.
Qed.

Lemma low_no u : vlevel_wf 4 u -> blocked 5 (GuardCover.batch 1 2) u -> ~total u.
Proof.
  intros wf no ok. apply (@classify 1 2 u wf) in ok as (_ & low & _).
  exact (screen no (proj1 (GuardCover.sufficient 1 2 u) low)).
Qed.

Lemma high_no u : vlevel_wf 4 u -> blocked 6 (PeakBatch.batch 1 2) u -> ~total u.
Proof.
  intros wf no ok. apply (@classify 1 2 u wf) in ok as (_ & _ & high & _).
  exact (screen no (proj1 (PeakBatch.sufficient 1 2 u) high)).
Qed.

Definition quiet y z u :=
  m (g u y) (g (m (inc 5 (m x z)) (g (inc 6 y) y)) (m x z)).
Definition cheap y z := quiet y z (m (inc 1 y) (g (inc 5 y) t)).
Definition dear y z := quiet y z (m (m (inc 1 y) (g (inc 5 y) t)) six).

Definition lone y z n :=
  m (g (m (m (inc n y) six) (g (inc 6 y) t)) y)
    (m (g (m (inc 4 x) t) x)
       (m (g (inc 6 z) z) (g (g (inc 6 y) y) (m x z)))).

Definition left y z := quiet y z (m (inc 2 y) (inc 3 t)).
Definition left' y z := quiet y z (m (m (inc 2 y) (inc 3 t)) (g (inc 3 y) t)).
Definition right y z := quiet y z (m (m (inc 2 y) (inc 2 t)) (g (inc 4 y) t)).
Definition right' y z := quiet y z (m (m (inc 2 y) (inc 2 t)) (g (m (inc 4 y) six) t)).

Definition busy z := m (g (m (inc 4 x) t) x) (g (m (inc 6 z) t) z).
Definition loose y z := m (g (m (inc 2 y) six) y) (busy z).
Definition tight y z := m (g (m (m (inc 2 y) six) t) y) (busy z).

Definition pair i j := (i=1 /\ j=2) \/ (i=2 /\ j=1).

Lemma tight_no i j : pair i j -> ~total (tight (VLParam i) (VLParam j)).
Proof.
  intros side ok. apply classify in ok as (_ & _ & _ & [[r [le off]]|[r [le off]]]);
    [destruct r as [|[|[|r]]]|destruct r as [|[|[|r]]]|];
    try lia;destruct side as [[-> ->]|[-> ->]];vm_compute in *;intuition lia.
Qed.

Definition face i j r := slot 0 r=0 /\ 0<slot i r /\ slot j r=0.

Lemma smaller a b c : Nat.max a c <> Nat.max b c -> a<=b -> a<b /\ c<b.
Proof. lia. Qed.

Lemma struck i j r u v :
  val r (quiet (VLParam i) (VLParam j) u)<>val r (quiet (VLParam i) (VLParam j) v) ->
  val r u<=val r v -> val r v<=Nat.max (6+slot i r) (val r u) ->
  face i j r /\ val r u<val r v.
Proof.
  unfold quiet,face. cbn [vlevel_eval]. rewrite !DeepPoint.raised. cbn [vlevel_eval].
  unfold vlevel_imax_nat.
  destruct (nth i r 0);[congruence|].
  destruct (Nat.max (nth 0 r 0) (nth j r 0)) eqn:e;lia.
Qed.

Ltac prices i j r :=
  let diff:=fresh in let ok:=fresh in let lt:=fresh in
  intro diff;apply struck in diff as [ok lt];
  [split;[exact ok|unfold face in ok]| |];
  cbn [vlevel_eval] in *; rewrite !DeepPoint.raised in *; cbn [vlevel_eval] in *;
  unfold vlevel_imax_nat in *;destruct (nth 3 r 0);lia.
Lemma near i j r :
  val r (cheap (VLParam i) (VLParam j))<>val r (dear (VLParam i) (VLParam j)) ->
  face i j r /\ slot 3 r=0 /\ slot i r<=4.
Proof. unfold face,cheap,dear. prices i j r. Qed.

Lemma far i j r :
  val r (lone (VLParam i) (VLParam j) 1)<>val r (lone (VLParam i) (VLParam j) 2) ->
  face i j r /\ slot 3 r=0 /\ 4<slot i r.
Proof. unfold face,lone. cbn [vlevel_eval]. rewrite !DeepPoint.raised. cbn [vlevel_eval].
  unfold vlevel_imax_nat.
  destruct (nth i r 0);[congruence|]. intro diff.
  apply smaller in diff;[|lia].
  destruct diff as [a b].
  destruct (nth 3 r 0);[|exfalso;clear b;lia].
  destruct (Nat.max (nth 0 r 0) (nth j r 0)) eqn:E;[lia|].
  exfalso. apply Nat.max_lub_lt_iff in b as [_ b].
  apply Nat.max_lub_lt_iff in b as [_ b];lia. Qed.

Lemma towards i j r :
  val r (left (VLParam i) (VLParam j))<>val r (left' (VLParam i) (VLParam j)) ->
  face i j r /\ 0<slot 3 r /\ slot 3 r<slot i r.
Proof. unfold face,left,left'. prices i j r. Qed.

Lemma away i j r :
  val r (right (VLParam i) (VLParam j))<>val r (right' (VLParam i) (VLParam j)) ->
  face i j r /\ slot i r<=slot 3 r /\ slot 3 r<=3.
Proof. unfold face,right,right'. prices i j r. Qed.

Lemma delayed i j r :
  val r (loose (VLParam i) (VLParam j))<>val r (tight (VLParam i) (VLParam j)) ->
  face i j r /\ slot i r<slot 3 r /\ 6<slot 3 r.
Proof. unfold face,loose,tight. cbn [vlevel_eval]. rewrite !DeepPoint.raised. cbn [vlevel_eval].
  unfold vlevel_imax_nat. destruct (nth i r 0);[congruence|]. intro diff.
  apply smaller in diff as [a b];[|lia].
  assert (k:val r (busy (VLParam j)) < nth 3 r 0) by lia.
  unfold busy in k. cbn [vlevel_eval] in k. unfold vlevel_imax_nat in k.
  destruct (nth 0 r 0),(nth j r 0);lia. Qed.

Definition chosen i j r := (slot 0 r=?0) && (0<?slot i r) && (slot j r=?0).
Lemma charged i j r : chosen i j r=true <-> face i j r.
Proof.
  unfold chosen,face. rewrite !andb_true_iff,!Nat.eqb_eq,Nat.ltb_lt. tauto.
Qed.

Definition probe i n s := [0; if i=?1 then n else 0; if i=?2 then n else 0; s].

Theorem five i j D qs read : pair i j -> 6<=D -> works 1 2 D qs read ->
  5<=length (filter (chosen i j) qs).
Proof.
  intros side deep ok.
  assert (ask:forall u v a b n,vlevel_wf 4 u -> vlevel_wf 4 v -> depth u<=6 -> depth v<=6 ->
    yes u a b n -> ~total v -> exists r,In r qs /\ val r u<>val r v).
  { intros u v a b n fu fv du dv hits.
    exact (@DeepLower.distinguish 1 2 D qs read u v ok fu fv ltac:(lia) ltac:(lia)
      (@good u a b n fu hits)). }
  set (y:=VLParam i). set (z:=VLParam j).
  Ltac decide_pair y z H := unfold y,z;destruct H as [[-> ->]|[-> ->]];vm_compute;repeat split;lia.
  destruct (@ask (cheap y z) (dear y z) (probe i 4 0) [1;0;0;7] 2
    ltac:(decide_pair y z side) ltac:(decide_pair y z side) ltac:(decide_pair y z side) ltac:(decide_pair y z side)
    ltac:(decide_pair y z side) ltac:(apply low_no;decide_pair y z side)) as (a & ma & da).
  destruct (@ask (lone y z 1) (lone y z 2) [1] (probe i 5 0) (j-1)
    ltac:(decide_pair y z side) ltac:(decide_pair y z side) ltac:(decide_pair y z side) ltac:(decide_pair y z side)
    ltac:(decide_pair y z side) ltac:(apply high_no;decide_pair y z side)) as (b & mb & db).
  destruct (@ask (left y z) (left' y z) (probe i 3 1) [1;0;0;7] 2
    ltac:(decide_pair y z side) ltac:(decide_pair y z side) ltac:(decide_pair y z side) ltac:(decide_pair y z side)
    ltac:(decide_pair y z side) ltac:(apply low_no;decide_pair y z side)) as (c & mc & dc).
  destruct (@ask (right y z) (right' y z) (probe i 1 3) [1;0;0;7] 2
    ltac:(decide_pair y z side) ltac:(decide_pair y z side) ltac:(decide_pair y z side) ltac:(decide_pair y z side)
    ltac:(decide_pair y z side) ltac:(apply low_no;decide_pair y z side)) as (d & md & dd).
  destruct (@ask (loose y z) (tight y z) [1] (probe i 1 7) (i-1)
    ltac:(decide_pair y z side) ltac:(decide_pair y z side) ltac:(decide_pair y z side) ltac:(decide_pair y z side)
    ltac:(decide_pair y z side) (@tight_no i j side)) as (e & me & de).
  apply near in da as [fa [sa la]]. apply far in db as [fb [sb lb]].
  apply towards in dc as [fc [sc lc]]. apply away in dd as [fd [sd ld]].
  apply delayed in de as [fe [se le]].
  change (length [a;b;c;d;e]<=length (filter (chosen i j) qs)).
  apply NoDup_incl_length.
  - unfold face in *. repeat constructor;cbn [In];intros H;
      repeat destruct H as [H|H];try contradiction;subst;lia.
  - intros r [<-|[<-|[<-|[<-|[<-|[]]]]]];apply filter_In;
      split;first [assumption|apply charged;assumption].
Qed.

Print Assumptions screen.
Print Assumptions good.
Print Assumptions low_no.
Print Assumptions high_no.
Print Assumptions tight_no.
Print Assumptions smaller.
Print Assumptions struck.
Print Assumptions near.
Print Assumptions far.
Print Assumptions towards.
Print Assumptions away.
Print Assumptions delayed.
Print Assumptions charged.
Print Assumptions five.
