(** Backwards test independent of the number of rows.
    In particular there may be arbitrarily many empty or unused
    words. Skip an unused row without spending search depth.
    All outstanding multiplicities are strictly positive. *)
From Stdlib Require Import List Arith Bool NArith Lia.
From Joint Require Import ComposeData.
From Slots Require Import Implement.
From Zeta Require Import Demand.
From Zeta Require Enumerate Prune.
From BinaryCost Require Ceiling.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition positive:=Forall (fun t:N=>(0<t)%N).
Lemma selected ws t v : positive ws -> In (t,v) (subsets ws) ->
  positive v /\ (t=0%N -> v=ws).
Proof.
  induction 1 as [|x xs pos all ih] in t,v|-*.
  - intros [eq|[]]. injection eq as <- <-. split;[constructor|reflexivity].
  - cbn [subsets]. intro mem. apply in_flat_map in mem as ([y ys]&hit&pick).
    destruct (@ih y ys hit) as [p zero]. destruct pick as [eq|[eq|[]]].
    + injection eq as <- <-. split;[assumption|intro;lia].
    + injection eq as <- <-. split;[now constructor|intros;f_equal;auto].
Qed.

Lemma retain t v l : positive v -> t<>0%N -> positive (repeat t l++v).
Proof.
  intros ok ne. apply Forall_app. split;[|exact ok].
  induction l;constructor;[lia|exact IHl].
Qed.

Fixpoint possible r c (ws:list N) d:=
  if N.leb d (total ws*Ceiling.peak c) && Prune.divides ws d then
    match r with
    | 0=>true
    | S n=>if N.eqb d 0 then true else
      existsb (fun p=>
        let '(t,v):=p in
        if negb (N.eqb t 0) && N.leb t d then
          existsb (fun l=>possible n (c-l) (repeat t l++v) (d-t)%N)
            (seq 0 (S (Nat.min c 2)))
        else false) (subsets ws)
    end
  else false.

Theorem sound gs : valid gs -> Enumerate.wide 2 gs ->
  forall r c ws d, expense gs<=c -> positive ws ->
    bill (scores gs) ws d -> possible r c ws d=true.
Proof.
  intros ok cap. induction cap as [|u gs width old ih].
  - intros r c ws d room pos cost.
    inversion cost;subst;[now destruct r|contradiction].
  - intros r c ws d room pos cost.
    assert (above:(d<=total ws*Ceiling.peak c)%N) by
      (eapply (@Ceiling.ceiling (u::gs));[now constructor|exact room|exact cost]).
    destruct ok as [vis good]. specialize (ih good).
    change (length u+expense gs<=c) in room.
    destruct (@peel gs u ws d vis cost) as (t & v & hit & low & rest).
    destruct (@selected ws t v pos hit) as [p same].
    destruct (N.eq_dec t 0) as [->|ne].
    + specialize (same eq_refl). subst v. rewrite N.sub_0_r in rest.
      exact (ih r c ws d ltac:(lia) pos rest).
    + destruct r as [|r];cbn [possible];
      rewrite (proj2 (N.leb_le _ _) above),(Prune.valid_divisor cost);[reflexivity|].
      destruct (N.eqb d 0);[reflexivity|].
      apply existsb_exists. exists (t,v). split;[assumption|].
      rewrite (proj2 (N.eqb_neq _ _) ne) in rest|-*.
      rewrite (proj2 (N.leb_le _ _) low). apply existsb_exists. exists (length u).
      split;[apply in_seq;lia|]. exact (ih r (c-length u) _ _ ltac:(lia) (retain _ p ne) rest).
Qed.

Theorem reject r c gs d : possible r c [1%N] (N.of_nat d)=false ->
  valid gs -> Enumerate.wide 2 gs -> In d (scores gs) -> c<expense gs.
Proof.
  intros no ok width mem. apply Nat.nle_gt. intro room.
  pose proof (@sound gs ok width r c [1%N] _ room ltac:(repeat constructor) (@singleton _ _ mem)).
  congruence.
Qed.

Example gap : possible 35 34 [1%N] 99999%N=false.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions selected.
Print Assumptions retain.
Print Assumptions sound.
Print Assumptions reject.
Print Assumptions gap.
