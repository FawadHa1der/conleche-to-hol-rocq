(** Two further adaptive queries versus three fixed queries for
    the side decision alone. The first anchor answer is known to
    be five. This lower bound concerns simultaneous recovery of
    both facts, even on zero-origin levels. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SignalRoute SideGame StratClosed.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.

Definition eligible u :=
  vlevel_wf 3 u /\ val [] u=0 /\ val [0;3] u=5.

Definition hit u := val [0;1;2] u<=4 \/ val [0;2;1] u<=4.
Definition answers := (bool*bool)%type.
Definition right u (b:answers) :=
  (fst b=true <-> route 1 1 0 u) /\ (snd b=true <-> hit u).

Definition works qs (read:list nat->answers) :=
  forall u,eligible u -> right u (read (map (fun x=>val x u) qs)).

Lemma know u : eligible u ->
  let v:=val [0;1;6] u in
  (v<6 <-> route 1 1 0 u) /\
  (val (if v<=?8 then [0;1;2] else [0;2;1]) u<=4 <-> hit u).
Proof.
  intros [_ [_ eq]].
  assert (le:forall i,nth i (line 1 1 0 1) 0<=nth i [0;2;1] 0).
  { intros [|[|[|i]]];cbn;lia. }
  pose proof (@probe 1 1 0 2 u [0;3] [0;2;1] ltac:(lia) ltac:(cbn;lia) ltac:(cbn;lia) le) as p.
  rewrite eq in p. exact p.
Qed.

Lemma three : exists qs read,length qs=3 /\ works qs read.
Proof.
  exists [[0;1;6]; [0;1;2]; [0;2;1]],
    (fun rs=> (nth 0 rs 0 <? 6, (nth 1 rs 0 <=? 4) || (nth 2 rs 0 <=? 4))).
  split;[reflexivity|]. intros u ok. unfold right,hit. cbn [map nth fst snd].
  rewrite Nat.ltb_lt,orb_true_iff,!Nat.leb_le. split;[exact (proj1 (know ok))|tauto].
Qed.

Lemma distinguish qs read u v : works qs read -> eligible u -> eligible v ->
  ((hit u /\ ~hit v) \/ (route 1 1 0 u /\ ~route 1 1 0 v)) ->
  exists x,In x qs /\ val x u<>val x v.
Proof.
  intros correct a b ne.
  assert (different:map (fun x=>val x u) qs<>map (fun x=>val x v) qs).
  { intro e. pose proof (correct u a) as [p r]. pose proof (correct v b) as [q s].
    rewrite e in p,r. tauto. }
  clear -different. induction qs as [|x qs ih];[contradiction|].
  destruct (Nat.eq_dec (val x u) (val x v)) as [eq|diff].
  - cbn [map] in different. rewrite eq in different.
    destruct (ih ltac:(intro same;now rewrite same in different)) as (y & my & d).
    exists y. split;[now right|assumption].
  - exists x. split;[now left|assumption].
Qed.

Local Abbreviation y := (VLParam 1).
Local Abbreviation t := (VLParam 2).
Local Abbreviation plus2 u := (VLSucc (VLSucc u)).
Local Abbreviation plus3 u := (VLSucc (plus2 u)).
Local Abbreviation five := (strat_numeral 5).
Local Abbreviation side u := (VLIMax u y).

Definition a := side (VLMax (plus2 y) (plus3 t)).
Definition a' := side (VLMax (VLMax (plus2 y) (plus3 t)) (VLIMax (plus3 y) t)).
Definition b := side (VLMax (VLMax (plus2 y) (plus2 t)) (VLIMax (plus3 y) t)).
Definition b' := side (VLMax (VLMax (VLMax (plus2 y) (plus2 t)) (VLIMax (plus3 y) t)) (VLIMax five t)).
Definition c := side (VLMax (plus2 y) five).
Definition c' := side (VLMax (VLMax (plus2 y) five) t).

Lemma region_a x : val x a<>val x a' -> nth 2 x 0<nth 1 x 0.
Proof.
  unfold a,a'. cbn [vlevel_eval]. unfold vlevel_imax_nat.
  destruct (nth 1 x 0),(nth 2 x 0);lia.
Qed.

Lemma region_b x : val x b<>val x b' -> nth 1 x 0<=nth 2 x 0 /\ nth 2 x 0<=2.
Proof.
  unfold b,b'. cbn [vlevel_eval]. rewrite strat_numeral_eval. unfold vlevel_imax_nat.
  destruct (nth 1 x 0),(nth 2 x 0);lia.
Qed.

Lemma region_c x : val x c<>val x c' -> nth 1 x 0<nth 2 x 0 /\ 5<nth 2 x 0.
Proof.
  unfold c,c'. cbn [vlevel_eval]. rewrite strat_numeral_eval. unfold vlevel_imax_nat.
  destruct (nth 1 x 0);lia.
Qed.

Theorem lower qs read : works qs read -> 3<=length qs.
Proof.
  intro ok.
  destruct (@distinguish qs read a a' ok
    ltac:(repeat split;cbn;lia) ltac:(repeat split;cbn;lia)
    ltac:(left;unfold hit;cbn;intuition lia)) as (r & mr & er).
  destruct (@distinguish qs read b b' ok
    ltac:(repeat split;cbn;lia) ltac:(repeat split;cbn;lia)
    ltac:(left;unfold hit;cbn;intuition lia)) as (s & ms & es).
  destruct (@distinguish qs read c c' ok
    ltac:(repeat split;cbn;lia) ltac:(repeat split;cbn;lia)
    ltac:(right;unfold route;cbn;intuition lia)) as (w & mw & ew).
  apply region_a in er. apply region_b in es. apply region_c in ew.
  assert (rs:r<>s) by (intro;subst;lia).
  assert (rw:r<>w) by (intro;subst;lia).
  assert (sw:s<>w) by (intro;subst;lia).
  change (length [r;s;w]<=length qs).
  apply NoDup_incl_length.
  - constructor;[cbn;intuition congruence|]. constructor;[cbn;intuition congruence|].
    constructor;[cbn;tauto|constructor].
  - intros x [<-|[<-|[<-|[]]]];assumption.
Qed.

Inductive tree : nat -> Type :=
| done : answers -> tree 0
| ask {n} : list nat -> (nat -> tree n) -> tree (S n).

Fixpoint run n (a:tree n) u : answers :=
  match a with
  | done b=>b
  | ask x f=>run (f (val x u)) u
  end.

Definition solves n (a:tree n) := forall u,eligible u -> right u (run a u).

Lemma two : exists a:tree 2,solves a.
Proof.
  exists (ask [0;1;6] (fun v=>ask (if v<=?8 then [0;1;2] else [0;2;1])
    (fun z=>done (v<?6,z<=?4)))).
  intros u ok. unfold right. cbn [run fst snd].
  rewrite Nat.ltb_lt,Nat.leb_le. exact (know ok).
Qed.

Theorem minimal n (a:tree n) : solves a -> 2<=n.
Proof.
  destruct a as [v|n x f];[intro ok|].
  - assert (good:works [] (fun _=>v)) by exact ok.
    pose proof (lower good). cbn in H. lia.
  - destruct n as [|n];[intro ok|intros;lia].
    assert (fixed:forall (b:tree 0) u,run b u=run b VLZero).
    { assert (aux:forall k (b:tree k),k=0 -> forall u,run b u=run b VLZero).
      { intros k b. destruct b;[reflexivity|discriminate]. } intros b u. apply aux;reflexivity. }
    assert (good:works [x] (fun rs=>run (f (hd 0 rs)) VLZero)).
    { intros u elig. specialize (ok u elig). cbn [map hd]. cbn [run] in ok.
      rewrite <-(@fixed (f _) u). exact ok. }
    pose proof (lower good). cbn in H. lia.
Qed.

Print Assumptions know.
Print Assumptions three.
Print Assumptions lower.
Print Assumptions two.
Print Assumptions minimal.
