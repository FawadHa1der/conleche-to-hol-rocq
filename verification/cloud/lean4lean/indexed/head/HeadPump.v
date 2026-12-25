(** A nonempty return to the same head may grow the pending word.
    Each repetition preserves the next copy of the path, regardless
    of what remains beneath that head. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax.
From Front Require Import HeadScan HeadPath.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma suffix env w ds r t : path env w ds r -> path env (w++t) ds (r++t).
Proof.
  induction 1 as [w|n xs u ds r get _ ih];[apply stay|].
  cbn [List.app]. eapply move;[exact get|]. now rewrite app_assoc.
Qed.

Lemma chain env w ds r es v :
  path env w ds r -> path env r es v -> path env w (ds++es) v.
Proof.
  induction 1 as [w|n xs u ds r get _ ih];intro rest;[exact rest|].
  cbn [List.app]. eapply move;[exact get|now apply ih].
Qed.

Lemma before env w ds r : path env w ds r -> infinite env r -> infinite env w.
Proof.
  induction 1 as [w|n xs u ds r get _ ih];[auto|].
  intros forever [|k];[now exists []|].
  destruct (ih forever k) as [trace spent]. exists (n::trace).
  cbn [scan]. now rewrite get,spent.
Qed.

Lemma cut env w ds r : path env w ds r ->
  forall k,k<=length ds -> scan env k w=Some (firstn k ds,Spent).
Proof.
  induction 1 as [w|n xs u ds r get _ ih];intros [|k] le;try reflexivity.
  - inversion le.
  - cbn [scan]. rewrite get,ih by (cbn [length] in le;lia). reflexivity.
Qed.

Lemma repeat_path env n ds t : path env [n] ds (n::t) -> ds<>[] ->
  forall k u,exists es v,path env (n::u) es (n::v) /\ k<=length es.
Proof.
  intros cycle nonempty.
  assert (positive:0<length ds) by (destruct ds;[contradiction|cbn;lia]).
  induction k as [|k ih];intro u.
  - exists [],u. split;[apply stay|lia].
  - destruct (ih (t++u)) as (es & v & path' & size).
    exists (ds++es),v. split;[|rewrite length_app;lia].
    exact (chain (@suffix env [n] ds (n::t) u cycle) path').
Qed.

Theorem pump env n ds t : path env [n] ds (n::t) -> ds<>[] ->
  forall u,infinite env (n::u).
Proof.
  intros cycle nonempty u k.
  destruct (repeat_path cycle nonempty k u) as (es & v & walk & size).
  exists (firstn k es). exact (cut walk size).
Qed.

Print Assumptions suffix.
Print Assumptions chain.
Print Assumptions before.
Print Assumptions cut.
Print Assumptions repeat_path.
Print Assumptions pump.
