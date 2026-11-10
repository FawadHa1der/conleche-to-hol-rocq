(** Actual zeroing and parameter-assignment statements of the inliner.
    Parameter expressions keep reading the caller's original lower frame. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLInlineConvert AguaLInlineBounds.
Import ListNotations X64Words AguaL AguaLInlineConvert AguaLInlineBounds.
Open Scope nat_scope.
Set Implicit Arguments.
Module AguaLInlineInitialization.
Fixpoint zeroFrame o xs t := match xs with []=>t|x::xs=>zeroFrame o xs (setLoc t (x+o) (W 0%Z)) end.
Fixpoint putParams o i vs t := match vs with []=>t|v::vs=>putParams o (i+1) vs (setLoc t (i+o) v) end.
Lemma below_self o s : Below o s s.
Proof. split; reflexivity. Qed.
Lemma below_upper_set o caller t x v : o<=x -> Below o caller t -> Below o caller (setLoc t x v).
Proof.
  intros Bound [Heap Loc]; split; [exact Heap|]. intros y Y; cbn [setLoc locals].
  assert (Eq:Nat.eqb y x=false) by (apply Nat.eqb_neq; lia). rewrite Eq; apply Loc; exact Y.
Qed.
Theorem zero_stmt_step p k o xs t : step p k (zeroStmt o xs) t=Ok (Normal,zeroFrame o xs t).
Proof.
  revert t; induction xs as [|x xs IH]; intro t; [reflexivity|].
  cbn [zeroStmt zeroFrame step evalE bind]; apply IH.
Qed.
Lemma zero_frame_heap o xs t : heap (zeroFrame o xs t)=heap t.
Proof. revert t; induction xs; intro t; [reflexivity|cbn [zeroFrame]; rewrite IHxs; reflexivity]. Qed.
Lemma zero_frame_below o xs caller t : Below o caller t -> Below o caller (zeroFrame o xs t).
Proof. revert t; induction xs; intros t Rel; [exact Rel|cbn [zeroFrame]; apply IHxs,below_upper_set; [lia|exact Rel]]. Qed.
Lemma zero_frame_locals o xs t y : locals (zeroFrame o xs t) y=
  if existsb (fun x=>Nat.eqb y (x+o)) xs then W 0%Z else locals t y.
Proof.
  revert t; induction xs as [|x xs IH]; intro t; [reflexivity|].
  cbn [zeroFrame existsb]; rewrite IH; cbn [setLoc locals].
  destruct (existsb (fun x=>Nat.eqb y (x+o)) xs),(Nat.eqb y (x+o)); reflexivity.
Qed.
Lemma zero_frame_member o xs t x : In x xs -> locals (zeroFrame o xs t) (x+o)=W 0%Z.
Proof.
  intro Member; rewrite zero_frame_locals.
  assert (E:existsb (fun y=>Nat.eqb (x+o) (y+o)) xs=true).
  { apply existsb_exists; exists x; split; [exact Member|apply Nat.eqb_refl]. }
  rewrite E; reflexivity.
Qed.
Theorem param_stmt_step p k o i es caller t : argsBound es<=o -> Below o caller t ->
  step p k (paramStmt o i es) t=match evalArgs es caller with
    Ok vs=>Ok (Normal,putParams o i vs t)|Error err=>Error err end.
Proof.
  revert i t; induction es as [|e es IH]; intros i t Bound Rel; [reflexivity|].
  cbn [argsBound] in Bound; cbn [paramStmt step evalArgs].
  rewrite (@expr_below_correct e o caller t); [|lia|exact Rel].
  destruct (evalE e caller) as [v|err]; cbn [bind]; [|reflexivity].
  rewrite IH; [destruct (evalArgs es caller); reflexivity|lia|apply below_upper_set; [lia|exact Rel]].
Qed.
Lemma put_params_heap o i vs t : heap (putParams o i vs t)=heap t.
Proof. revert i t; induction vs; intros; [reflexivity|cbn [putParams]; rewrite IHvs; reflexivity]. Qed.
Lemma put_params_below o i vs caller t : Below o caller t -> Below o caller (putParams o i vs t).
Proof. revert i t; induction vs; intros i t Rel; [exact Rel|cbn [putParams]; apply IHvs,below_upper_set; [lia|exact Rel]]. Qed.
Print Assumptions param_stmt_step.
End AguaLInlineInitialization.
