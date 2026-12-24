(** An adaptive machine needs one additional question if for every
    positive instance u it must also reject a level agreeing with u
    wherever the reference returns a positive number. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import HiddenModel HiddenCount.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.

(** Follow the reference path. Omit the first zero-valued question,
    or the last question if the path has no such zero. *)
Fixpoint probes n (t:machine n) f :=
  match t with
  | stop _ => []
  | @query k xs next =>
    let x := val xs f in
    if x=?0 then transcript (next x) f else
    match k with 0 => [] | S _ => xs :: probes (next x) f end
  end.

Lemma size n (t:machine n) f : length (probes t f)=Nat.pred n.
Proof.
  induction t as [b|n xs next ih];[reflexivity|]. cbn [probes].
  destruct (val xs f=?0);[apply HiddenCount.size|].
  destruct n;[reflexivity|]. cbn [length]. rewrite ih. reflexivity.
Qed.

Lemma constant n (t:machine n) u v : n=0 -> run t u=run t v.
Proof. destruct t;[reflexivity|discriminate]. Qed.

Theorem saving n (t:machine n) f u v :
  (forall xs, val xs u<=val xs f) ->
  (forall xs, 0<val xs f -> val xs u=val xs v) ->
  run t u<>run t f -> run t u<>run t v ->
  exists xs, In xs (probes t f) /\ val xs u<>val xs f.
Proof.
  intros le agree. induction t as [b|n xs next ih];[cbn;tauto|].
  cbn [run probes]. intros different lifted.
  destruct (Nat.eqb_spec (val xs f) 0) as [zero|nz].
  - assert (off : val xs u=0) by (specialize (le xs);lia).
    rewrite zero. apply HiddenCount.separate. now rewrite off,zero in different.
  - rewrite <-(agree xs ltac:(lia)) in lifted.
    destruct n as [|n].
    + exfalso. apply lifted. apply constant. reflexivity.
    + destruct (Nat.eq_dec (val xs u) (val xs f)) as [same|miss].
      * rewrite same in different,lifted.
        destruct (ih _ different lifted) as [ys [mem test]]. exists ys. now split;[right|].
      * exists xs. now split;[left|].
Qed.

Print Assumptions size.
Print Assumptions saving.
