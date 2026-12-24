(** A numerical answer on a trial header has a single exceptional
    word. The same word works at all fuels, for both requested fibres
    and for all three styles of value declaration. *)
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

Definition padded (w:list bool) := w ++ repeat false 30.
Definition tree_of w := code (padded w).
Definition cost w u d := ShapeCross.fee (turns (padded w)) u 0 true d.

Definition next u :=
  match u with
  | fork leaf b => b
  | fork a _ => a
  | _ => leaf
  end.

Definition bit_of u :=
  match u with fork leaf _ => true | _ => false end.

Fixpoint recover n u : list bool :=
  match n with
  | 0 => []
  | S m => bit_of u :: recover m (next u)
  end.

Definition inner u :=
  match u with fork _ (fork v _) => v | _ => leaf end.
Definition guess n u := recover n (inner u).

Lemma short w : right_depth (turns (padded w)) <= 1+length w.
Proof.
  induction w as [|[|] w ih];[reflexivity| |];
    unfold padded in *;cbn [length app turns right_depth];lia.
Qed.

Lemma tight w d : ShapeCross.fee (turns (padded w)) leaf 0 true d <= 4 + length w.
Proof.
  pose proof (short w).
  remember (turns (padded w)) as z eqn:e.
  assert (ne : z <> leaf) by (rewrite e;unfold padded;destruct w as [|[] w];discriminate).
  destruct z;[contradiction|]. cbn [ShapeCross.fee right_depth] in *. lia.
Qed.

Lemma step w b u d :
  9+length w < cost (b::w) u d ->
  bit_of u = b /\ 8+length w < cost w (next u) d.
Proof.
  pose proof (short w) as le.
  unfold cost,padded in *. destruct u as [|[|x y] r];destruct b;
    cbn [app turns ShapeCross.fee ShapeCross.same bit_of next];try lia;
    try (destruct (Bool.eqb true d);split;auto;lia).
  - cbn [right_depth]. lia.
  - pose proof (tight w d) as hi. unfold padded in hi.
    destruct (ShapeCross.same (turns (w ++ repeat false 30)) leaf true d),r;lia.
  - destruct (ShapeCross.same (turns (w ++ repeat false 30)) (fork x y) true d);
      destruct r;split;auto;lia.
Qed.

Lemma deep w u d : 8+length w < cost w u d -> recover (length w) u = w.
Proof.
  revert u. induction w as [|b w ih];intro u;[reflexivity|].
  intro high. destruct (@step w b u d high) as [bit rest].
  cbn [recover length]. now rewrite bit,ih.
Qed.

Lemma small t d : ShapeCross.fee leaf t 0 true d <= 8.
Proof. destruct t;cbn [ShapeCross.fee];lia. Qed.

Lemma outer w u d :
  10+length w < ShapeCross.fee (tree_of w) u 0 true d -> guess (length w) u = w.
Proof.
  unfold guess. intro high. apply (@deep w _ d).
  unfold tree_of,code in high. unfold cost.
  destruct u as [|a [|r s]];cbn [inner ShapeCross.fee right_depth] in *;[lia| |].
  - destruct a;cbn [ShapeCross.fee ShapeCross.same] in high;
      destruct (Bool.eqb true d);lia.
  - pose proof (small a d) as a0. pose proof (small s d) as s0.
    cbn [ShapeCross.fee] in a0,s0.
    destruct (ShapeCross.same leaf a true d),
      (ShapeCross.same (turns (padded w)) r true d);lia.
Qed.

Lemma decoding w : guess (length w) (tree_of w) = w.
Proof.
  change (recover (length w) (turns (padded w)) = w).
  induction w as [|[] w ih];[reflexivity| |].
  - change (true :: recover (length w) (turns (padded w)) = true :: w).
    now rewrite ih.
  - destruct w as [|[] w];simpl in *;congruence.
Qed.

Lemma params w :
  price (tree_of w) 0 = 12+length w /\
  right_depth (tree_of w) = 2 /\
  ShapeBridge.complete (tree_of w) 0 = 42+length w.
Proof.
  unfold tree_of,ShapeBridge.complete. rewrite inference_fee.
  pose proof (parameters (padded w)) as a.
  unfold padded in *. rewrite length_app,repeat_length in *. lia.
Qed.

Lemma blind w u d : guess (length w) u <> w ->
  ShapeMixed.matches (tree_of w) u true true d = false /\
  ShapeMixed.fee (tree_of w) u 0 true true d = 12+length w.
Proof.
  intro miss. assert (cheap : ShapeCross.fee (tree_of w) u 0 true d <= 10+length w).
  { apply Nat.nlt_ge. intro high. apply miss. exact (@outer w u d high). }
  destruct (params w) as [i [r _]]. split.
  - destruct (ShapeMixed.matches _ _ _ _ _) eqn:q;[|reflexivity].
    apply ShapeMixed.agrees in q as [_ [<- _]]. exact (False_rect _ (miss (decoding w))).
  - unfold ShapeMixed.fee,ShapeTarget.charge. rewrite i,r. cbn [Bool.eqb]. lia.
Qed.

Print Assumptions short.
Print Assumptions tight.
Print Assumptions step.
Print Assumptions deep.
Print Assumptions small.
Print Assumptions outer.
Print Assumptions decoding.
Print Assumptions params.
Print Assumptions blind.
