(** Search increasing addition chains from the input 1. Registers
    are binary naturals, newest first. Precompute one lower bound
    per remaining budget by repeated rounded-up halving. *)
From Stdlib Require Import List Arith Lia NArith Sorting.Sorted.
From Count Require Import Chain Normal.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Fixpoint minimum (k:nat) (target:N) :=
  match k with
  | 0=>target
  | S j=>N.div2 (N.succ (minimum j target))
  end.
Fixpoint limits (n:nat) target :=
  match n with 0=>[] | S k=>minimum k target::limits k target end.

Definition allowed (hi:N) (go:N->bool) (z:N) :=
  if (z<=?hi)%N then go z else false.

(** Both loops scan downwards. Once the lower bound is missed the
    remaining sums in that loop are all too small. The inner loop
    begins at the outer operand, allowing doubling but excluding
    the reverse orientation of a distinct pair. *)
Fixpoint row (lo hi x:N) (go:N->bool) (ys:list N) :=
  match ys with
  | []=>false
  | y::rest=>let z:=(x+y)%N in
    if (z<?lo)%N then false
    else if allowed hi go z then true else row lo hi x go rest
  end.
Fixpoint pairs (lo hi:N) (go:N->bool) (xs:list N) :=
  match xs with
  | []=>false
  | x::rest=>if (x+x<?lo)%N then false
    else if row lo hi x go xs then true else pairs lo hi go rest
  end.
Fixpoint visit (target:N) (bounds stack:list N) :=
  let top:=hd 0%N stack in
  if (top=?target)%N then true else
  match bounds with
  | []=>false
  | low::tail=>
    pairs (N.max low (N.succ top)) target
      (fun z=>visit target tail (z::stack)) stack
  end.
Definition test n target := visit target (limits n target) [1%N].

Lemma upper k target : (minimum k target<=target)%N.
Proof.
  induction k as [|k ih];[reflexivity|].
  cbn [minimum]. pose proof (N.div2_odd (N.succ (minimum k target))). lia.
Qed.
Lemma half k target x : (minimum k target<=x+x)%N -> (minimum (S k) target<=x)%N.
Proof.
  cbn [minimum]. intro small. pose proof (N.div2_odd (N.succ (minimum k target))). lia.
Qed.
Lemma top x xs y : StronglySorted gt (x::xs) -> In y (x::xs) -> y<=x.
Proof.
  intros sorted [<-|hit];[lia|]. inversion sorted as [|? ? tail all];subst.
  apply Forall_forall with (x:=y) in all;[lia|exact hit].
Qed.
Lemma first a b : (if a:bool then true else b)=true <-> a=true \/ b=true.
Proof. destruct a;intuition discriminate. Qed.
Lemma allow hi go z : allowed hi go z=true <-> (z<=hi)%N /\ go z=true.
Proof.
  unfold allowed. destruct (N.leb_spec z hi);[tauto|].
  split;[discriminate|intros [bad _];lia].
Qed.

Lemma row_spec lo hi x go ys : StronglySorted gt ys ->
  (row lo hi x go (map N.of_nat ys)=true <->
    exists y, In y ys /\ (lo<=x+N.of_nat y<=hi)%N /\ go (x+N.of_nat y)%N=true).
Proof.
  induction 1 as [|y ys sorted ih all].
  - split;[discriminate|intros [i [[] _]]].
  - cbn [map row]. destruct (N.ltb_spec (x+N.of_nat y) lo) as [lt|ge].
    + split;[discriminate|]. intros (i & hit & range & _).
      pose proof (@top y ys i (SSorted_cons _ sorted all) hit). lia.
    + rewrite first,allow,ih. split.
      * intros [[le yes]|(i & hit & range & yes)].
        -- exists y. split;[now left|auto].
        -- exists i. split;[now right|auto].
      * intros (i & [<-|hit] & range & yes);[left;tauto|right;now exists i].
Qed.

Lemma pair_spec lo hi go xs : StronglySorted gt xs ->
  (pairs lo hi go (map N.of_nat xs)=true <->
    exists u v,In u xs /\ In v xs /\ (lo<=N.of_nat (u+v)<=hi)%N /\
      go (N.of_nat (u+v))=true).
Proof.
  induction 1 as [|x xs sorted ih all].
  - split;[discriminate|intros [u [v [[] _]]]].
  - assert (full:StronglySorted gt (x::xs)) by now constructor.
    change (pairs lo hi go (map N.of_nat (x::xs))) with (if (N.of_nat x+N.of_nat x<?lo)%N then false
      else if row lo hi (N.of_nat x) go (map N.of_nat (x::xs))
           then true else pairs lo hi go (map N.of_nat xs)).
    destruct (N.ltb_spec (N.of_nat x+N.of_nat x) lo) as [lt|ge].
    + split;[discriminate|]. intros (u & v & hu & hv & range & _).
      pose proof (@top x xs u full hu). pose proof (@top x xs v full hv). lia.
    + rewrite first,(row_spec lo hi (N.of_nat x) go full),ih. split.
      * intros [(v & hv & range & yes)|(u & v & hu & hv & range & yes)].
        -- exists x,v. rewrite Nat2N.inj_add. split;[now left|auto].
        -- exists u,v. split;[now right|]. split;[now right|auto].
      * intros (u & v & hu & hv & range & yes). destruct hu as [eq|hu].
        -- subst u. left. exists v. now rewrite <-Nat2N.inj_add.
        -- destruct hv as [eq|hv].
           ++ subst v. left. exists u. rewrite <-Nat2N.inj_add,Nat.add_comm.
              split;[now right|auto].
           ++ right. now exists u,v.
Qed.

Definition current target n t := visit target (limits n target) (map N.of_nat t).

Lemma head t : hd 0%N (map N.of_nat t)=N.of_nat (hd 0 t).
Proof. now destruct t. Qed.

Lemma done target n t : N.of_nat (hd 0 t)=target -> current target n t=true.
Proof.
  intro hit. destruct n;unfold current;cbn [limits visit];rewrite head,hit,N.eqb_refl;reflexivity.
Qed.

Lemma choice target n t : StronglySorted gt t ->
  (current target (S n) t=true <->
    N.of_nat (hd 0 t)=target \/
    exists u v,In u t /\ In v t /\ hd 0 t<u+v /\
      (minimum n target<=N.of_nat (u+v)<=target)%N /\ current target n ((u+v)::t)=true).
Proof.
  intro sorted. unfold current at 1. cbn [limits visit]. rewrite head,first,N.eqb_eq.
  rewrite (@pair_spec _ _ _ _ sorted). split.
  - intros [eq|(u & v & hu & hv & [low high] & go)];[now left|].
    apply N.max_lub_iff in low. right. exists u,v.
    split;[assumption|]. split;[assumption|]. split;[lia|]. split;[lia|exact go].
  - intros [eq|(u & v & hu & hv & lt & bounds & go)];[now left|].
    right. exists u,v. split;[assumption|]. split;[assumption|].
    split;[split;[apply N.max_lub_iff|];lia|exact go].
Qed.

Lemma sound target n t : chain t -> StronglySorted gt t ->
  current target n t=true ->
  exists s,chain s /\ length s<=n+length t /\ N.of_nat (hd 0 s)=target.
Proof.
  induction n as [|n ih] in t|-*;intros valid sorted yes.
  - unfold current in yes. cbn [limits visit] in yes. rewrite head in yes.
    destruct (N.eqb_spec (N.of_nat (hd 0 t)) target);[exists t;auto|discriminate].
  - apply (choice target n sorted) in yes as [eq|(u & v & hu & hv & lt & bounds & go)].
    + exists t. split;[assumption|]. split;[lia|assumption].
    + assert (order:StronglySorted gt ((u+v)::t)).
      { destruct t as [|x t];[contradiction|]. now apply above. }
      destruct (ih _ (next u v valid hu hv) order go) as (s & ok & len & hit).
      exists s. split;[assumption|]. split;[cbn [length] in *;lia|assumption].
Qed.

(** Rewind one known successful continuation through each strictly
    increasing gate. Doubling the previous maximum dominates that
    gate, so its predecessor passes the rounded lower bound too. *)
Lemma rewind target t : chain t -> StronglySorted gt t ->
  forall n,(minimum n target<=N.of_nat (hd 0%nat t)<=target)%N ->
    current target n t=true -> test (n+length t-1) target=true.
Proof.
  induction 1 as [|t u v ok ih hu hv];intros sorted n range yes.
  - replace (n+length [1]-1) with n by (cbn [length];lia). exact yes.
  - inversion sorted as [|? ? tail all];subst.
    destruct t as [|x t];[contradiction|].
    pose proof (@top x t u tail hu) as left.
    pose proof (@top x t v tail hv) as right.
    assert (lt:x<u+v).
    { apply Forall_forall with (x:=x) in all;[exact all|now left]. }
    cbn [hd] in range.
    replace (n+length ((u+v)::x::t)-1) with (S n+length (x::t)-1) by (cbn [length];lia).
    apply ih;[exact tail| |].
    + cbn [hd]. split;[apply half|];lia.
    + apply (choice target n tail). right. now exists u,v.
Qed.

Theorem search n d : test n (N.of_nat (S d))=true <-> fits n d.
Proof.
  split.
  - intro hit. destruct (@sound _ n [1] root ltac:(repeat constructor) hit)
      as (s & ok & len & top').
    exists s. split;[assumption|]. split;[cbn [length] in len;lia|].
    apply Nat2N.inj in top'. destruct s as [|x s];[discriminate|now left].
  - rewrite normal. intros (t & ok & len & sorted & target).
    set (fuel:=S n-length t).
    assert (eq:fuel+length t-1=n) by (unfold fuel;lia).
    rewrite <-eq. apply (@rewind _ t ok sorted fuel).
    + rewrite target. split;[apply upper|reflexivity].
    + apply done. now rewrite target.
Qed.

Print Assumptions upper.
Print Assumptions half.
Print Assumptions top.
Print Assumptions first.
Print Assumptions allow.
Print Assumptions row_spec.
Print Assumptions pair_spec.
Print Assumptions head.
Print Assumptions done.
Print Assumptions choice.
Print Assumptions sound.
Print Assumptions rewind.
Print Assumptions search.
