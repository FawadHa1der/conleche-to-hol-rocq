(** Compile a witness for fits to a publicly admitted binary graph.
    Represent 1 by the empty word. A register with value S d, d > 0,
    is a singleton whose expansion costs d and returns to its caller.
    Concatenating two operands and charging the fresh row implements
    (S a) + (S b) = S (S (a+b)), even for repeated or unit inputs. *)
From Stdlib Require Import List Arith NArith Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Front Require Import HeadScan HeadDecide.
From Joint Require ComposeAdmit ComposeData ComposeTable SeedInstall.
From Joint Require Import SeedTower.
From Bridge Require Import CostTable.
From Bridge Require Double.
From Count Require Import Chain.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition env_of := ComposeTable.table Double.base.
Definition ready (gs:ComposeData.graph) :=
  ComposeData.valid gs /\ Forall (fun w=>length w<=2) gs.
Definition represents gs z := exists d w,
  z=S d /\ ComposeData.below (length gs) w /\ length w<=1 /\
  plan (table (env_of gs)) (map index w)=(N.of_nat d,[]).

Lemma pad t m x : chain t -> length t<=m -> In x t ->
  exists p,chain p /\ length p=m /\ In x p.
Proof.
  intros c le hit. induction le as [|m le ih].
  - exists t. auto.
  - destruct ih as (p & ch & len & mem). exists ((x+x)::p).
    split;[now apply next|]. split;[now cbn [length];rewrite len|now right].
Qed.

Lemma stay gs w u : ComposeData.below (length gs) u ->
  plan (table (env_of (w::gs))) (map index u)=
  plan (table (env_of gs)) (map index u).
Proof.
  intro small. apply CostTable.ext. intros x hit.
  apply in_map_iff in hit as (j & <- & mem).
  apply Forall_forall with (x:=j) in small;[|assumption].
  unfold env_of. cbn [ComposeTable.table table lookup].
  change (decl_name (ComposeTable.node Double.base (length gs) w)) with (index (length gs)).
  now rewrite SeedInstall.distinct by lia.
Qed.

Lemma keep gs w z : represents gs z -> represents (w::gs) z.
Proof.
  intros (d & u & -> & small & len & cost). exists d,u.
  split;[reflexivity|]. split.
  - unfold ComposeData.below in *. cbn [length]. eapply Forall_impl;[|exact small]. cbn. lia.
  - split;[exact len|]. now rewrite (@stay gs w u small).
Qed.

Lemma gate gs a b : ready gs -> represents gs a -> represents gs b ->
  exists w, ready (w::gs) /\ represents (w::gs) (a+b).
Proof.
  intros [ok width] (i & u & -> & su & lu & cu) (j & v & -> & sv & lv & cv).
  exists (u++v). split.
  - split.
    + split;[now apply Forall_app|assumption].
    + constructor;[rewrite length_app;lia|exact width].
  - exists (S (i+j)),[length gs]. split;[lia|]. split.
    + constructor;[cbn [length];lia|constructor].
    + split;[auto|]. cbn [map plan]. unfold env_of. cbn [ComposeTable.table table lookup].
      change (decl_name (ComposeTable.node Double.base (length gs) (u++v))) with
        (index (length gs)).
      rewrite name_eqb_refl,(@Double.front _ _ _ (name_eqb_refl _)).
      unfold charge. fold (env_of gs).
      rewrite map_app,CostTable.append,cu,cv.
      cbn [bump fst snd]. now rewrite N.add_0_r,Nat2N.inj_succ,Nat2N.inj_add.
Qed.

Theorem compile_chain t : chain t ->
  exists gs,ready gs /\ S (length gs)=length t /\ forall x,In x t -> represents gs x.
Proof.
  induction 1 as [|t a b _ ih left right].
  - exists []. split;[split;constructor|]. split;[reflexivity|].
    intros x [<-|[]]. exists 0,[]. split;[reflexivity|]. split;[constructor|]. split;[cbn;lia|reflexivity].
  - destruct ih as (gs & ok & len & all).
    destruct (gate ok (all _ left) (all _ right)) as (w & good & rep).
    exists (w::gs). split;[exact good|]. split;[cbn [length];congruence|].
    intros x [<-|hit];[exact rep|now apply keep,all].
Qed.

Lemma accept gs : ready gs ->
  check_declarations 3 [] (ComposeTable.inputs Double.base gs)=Accept (env_of gs).
Proof.
  intros [ok _]. apply ComposeAdmit.public. split;[exact ok|]. split;[|reflexivity].
  clear ok. induction gs as [|w gs ih];[apply Nat.le_0_l|].
  cbn [ComposeAdmit.limit]. apply Nat.max_lub;[|exact ih].
  destruct w;vm_compute;lia.
Qed.

Lemma width gs : ready gs -> Double.arity (env_of gs) 2.
Proof.
  intros [_ narrow]. induction narrow as [|w gs len _ ih];intros n u hit;[discriminate|].
  unfold env_of in hit. cbn [ComposeTable.table] in hit.
  set (d:=ComposeTable.node Double.base (length gs) w) in *.
  change (read (d::ComposeTable.table Double.base gs) n=Some (Forward u)) in hit.
  destruct (name_eqb n (decl_name d)) eqn:eq.
  - assert (same:read (d::ComposeTable.table Double.base gs) n=read [d] n).
    { unfold read. cbn [find_decl]. now rewrite eq. }
    rewrite same in hit. unfold d in hit.
    rewrite (@Double.front n (length gs) w eq) in hit.
    injection hit as <-. now rewrite length_map.
  - apply (ih n). unfold read in hit. cbn [find_decl] in hit. now rewrite eq in hit.
Qed.

Lemma query gs d : ready gs -> represents gs (S d) ->
  exists x ds r,decide (env_of gs) [x]=Some (ds,r) /\ length ds=d /\ (0<d -> r=[]).
Proof.
  intros good (i & w & eq & small & len & cost). injection eq as <-.
  destruct w as [|j [|y u]].
  - change ((0%N,@nil name)= (N.of_nat d,[])) in cost.
    assert (none:read (env_of gs) (index (length gs))=Some Absent).
    { unfold read,env_of. rewrite ComposeTable.fresh by lia. reflexivity. }
    exists (index (length gs)),[],[index (length gs)]. split.
    + unfold decide. destruct (length (keys _));cbn [nest walk];now rewrite none.
    + injection cost as zero. cbn [length]. split;lia.
  - destruct (@CostTable.public 3 _ _ [index j] (accept good)) as (ds & r & hit & price).
    exists (index j),ds,r. split;[exact hit|].
    cbn [map] in cost. rewrite cost in price. injection price as cnt done. split;[lia|auto].
  - cbn [length] in len. lia.
Qed.

Theorem generate n d : fits n d ->
  exists rs env x ds r, check_declarations 3 [] rs=Accept env /\
    length env=n /\ Double.arity env 2 /\ decide env [x]=Some (ds,r) /\
    length ds=d /\ (0<d -> r=[]).
Proof.
  intros (t & c & le & mem).
  destruct (@pad t (S n) (S d) c le mem) as (p & ch & len & hit).
  destruct (compile_chain ch) as (gs & good & size & all).
  destruct (query good (all _ hit)) as (x & ds & r & run & count & ret).
  exists (ComposeTable.inputs Double.base gs),(env_of gs),x,ds,r.
  split;[now apply accept|]. split;[unfold env_of;rewrite ComposeTable.length_table;lia|].
  split;[now apply width|]. auto.
Qed.

Print Assumptions pad.
Print Assumptions stay.
Print Assumptions keep.
Print Assumptions gate.
Print Assumptions compile_chain.
Print Assumptions accept.
Print Assumptions width.
Print Assumptions query.
Print Assumptions generate.
