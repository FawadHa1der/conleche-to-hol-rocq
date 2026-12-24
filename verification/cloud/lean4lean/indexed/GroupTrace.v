(** One ordinary reply per trial, with all exceptions in a single
    class. Retain k bits and then stop at the first right turn. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker Declarations Inductive
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import Singleton ExecutableIota CallReader ArrowMachine
  PrefixMatchBridge PrefixMatchStream LimitDecl LimitGate TwinStep BodyChecks
  NestedCore IotaRun SwitchKey DecisionChurch SyncTyping SyncSample SyncChoice.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require CrossBase ArrowReader DecisionCost.
From Joint Require Import SyncFilter SyncDetect ShapeBase.

From Joint Require ShapeSub ShapeLevel ShapeCompare ShapeFrontSort ShapeFrontExpect ShapeDecl.
From Joint Require ShapeTarget ShapePre.
From Joint Require Import ShapeAlphaBase ShapeInfer.
From Joint Require ShapeRaw ShapeSubmit.
From Joint Require Import PrefixMatchRead PrefixMatch PrefixMatchAlias PureMoreTrace
  MotiveDeclHistory ShapeHistory ShapeSubmit ShapePublic.
From Joint Require ShapeDeclExact ShapeRun ShapeAlphaRange.
From Joint Require ShapeCross ShapeDeclApart ShapeBridge ShapeHistoryApart GateAdmit.
From Joint Require Import ShapeMixed ShapeHistoryApart.
From Joint Require ShapeHistoryWords ShapeAlphaTwins.
From Joint Require Import ShapeMixAdmit ShapeHistoryWords.
From Joint Require Import ShapeAuditPath.

From Joint Require Import ShapeAudit.
From Joint Require Import ShapePad.
From Joint Require Import ShapePadBound.
From Joint Require ShapeTwo.

From Joint Require ShapePadGame.

Fixpoint label k (w:list bool) :=
  match w with
  | [] => []
  | b::v =>
    b :: match k with
         | S j => label j v
         | 0 => if b then [] else label 0 v
         end
  end.

Lemma against_leaf p w d : cmp p w leaf d <= 3+length w.
Proof.
  pose proof (short p w).
  assert (ne : inside p w <> leaf)
    by (unfold inside;destruct w as [|[] w];[destruct p| |];discriminate).
  unfold cmp. destruct (inside p w);[contradiction|].
  cbn [ShapeCross.fee right_depth] in *. lia.
Qed.

Lemma advance p w b u d t : 4+length w <= t ->
  t < cmp p (b::w) u d ->
  bit_of u = b /\ (b=true /\ t<9 \/ inside p w=next u \/ t<1+cmp p w (next u) d).
Proof.
  intros lim. pose proof (short p w) as bound.
  unfold cmp,inside in *. destruct u as [|[|x y] r];destruct b;
    cbn [app turns ShapeCross.fee ShapeCross.same bit_of next];try lia.
  - cbn [right_depth]. lia.
  - destruct (Bool.eqb true d);intros high;split;try reflexivity.
    all: destruct (lt_dec t 9) as [eq|neq];[left;auto|right;right;lia].
  - pose proof (against_leaf p w d) as hi. unfold cmp,inside in hi.
    destruct (ShapeCross.same (turns (w ++ repeat false p)) leaf true d) eqn:e;[|lia].
    apply ShapeCross.agreement in e as [bad _].
    destruct w as [|[] w];[destruct p| |];discriminate.
  - intros hi. split;[reflexivity|right].
    destruct (ShapeCross.same (turns (w ++ repeat false p)) (fork x y) true d) eqn:e.
    + left. apply ShapeCross.agreement in e. tauto.
    + right. lia.
Qed.


Lemma walk p w u d t k : 3+length w <= t -> (0 < k -> k+8 <= t) ->
  t < cmp p w u d -> label k (recover (length w) u) = label k w.
Proof.
  revert u t k. induction w as [|b w ih];[reflexivity|].
  intros u t k fit lead high. cbn [length] in fit.
  destruct (@advance p w b u d t ltac:(lia) high) as [bit cases].
  cbn [length recover label]. rewrite bit.
  destruct cases as [[-> low]|[eq|more]].
  - destruct k;[reflexivity|]. exfalso. specialize (lead ltac:(lia)). lia.
  - rewrite <-eq. replace (recover (length w) (inside p w)) with w
      by (symmetry;exact (decode_hide p w)). reflexivity.
  - destruct k as [|j].
    + destruct b;[reflexivity|]. f_equal. apply (ih (next u) (t-1) 0);lia.
    + f_equal. apply (ih (next u) (t-1) j);lia.
Qed.

Theorem locate p k w u d : length w <= k+5 ->
  k+10 < ShapeCross.fee (hide p w) u 0 true d ->
  label k (guess (length w) u) = label k w.
Proof.
  intros len high. unfold guess. apply (@walk p w _ d (k+8) k);try lia.
  unfold hide,code in high. unfold cmp,inside.
  destruct u as [|a [|r s]];cbn [inner ShapeCross.fee right_depth] in *;[lia| |].
  - destruct a;cbn [ShapeCross.fee ShapeCross.same] in high;
      destruct (Bool.eqb true d);lia.
  - pose proof (small a d) as a0. pose proof (small s d) as s0.
    cbn [ShapeCross.fee] in a0,s0.
    destruct (ShapeCross.same leaf a true d),
      (ShapeCross.same (turns (w ++ repeat false p)) r true d);lia.
Qed.


Print Assumptions against_leaf.
Print Assumptions advance.
Print Assumptions walk.
Print Assumptions locate.
