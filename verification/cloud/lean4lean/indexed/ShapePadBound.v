(** A cost above 9+n forces all n bits, including the case n=1.
    The last bit need only be recovered, with no price requirement
    left on the suffix. *)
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

Definition inside p w := turns (w ++ repeat false p).
Definition cmp p w u d := ShapeCross.fee (inside p w) u 0 true d.

Lemma short p w : right_depth (inside p w) <= 1+length w.
Proof.
  induction w as [|[|] w ih].
  - destruct p;reflexivity.
  - unfold inside in *. cbn [length app turns right_depth]. lia.
  - unfold inside. cbn [length app turns right_depth]. lia.
Qed.

Lemma tight p w d : cmp p w leaf d <= 4 + length w.
Proof.
  pose proof (short p w).
  assert (ne : inside p w <> leaf)
    by (unfold inside;destruct w as [|[] w];[destruct p| |];discriminate).
  unfold cmp. destruct (inside p w);[contradiction|].
  cbn [ShapeCross.fee right_depth] in *. lia.
Qed.

Lemma step p w b u d :
  8+length w < cmp p (b::w) u d ->
  bit_of u = b /\ (length w = 0 \/ 7+length w < cmp p w (next u) d).
Proof.
  pose proof (short p w) as le.
  unfold cmp,inside in *. destruct u as [|[|x y] r];destruct b;
    cbn [app turns ShapeCross.fee ShapeCross.same bit_of next];try lia;
    try (destruct (Bool.eqb true d);split;auto;lia).
  - cbn [right_depth]. lia.
  - pose proof (tight p w d) as hi. unfold cmp,inside in hi.
    destruct (ShapeCross.same (turns (w ++ repeat false p)) leaf true d) eqn:e;[|lia].
    apply ShapeCross.agreement in e as [bad _].
    destruct w as [|[] w];[destruct p| |];discriminate.
  - destruct (ShapeCross.same (turns (w ++ repeat false p)) (fork x y) true d);
      destruct r;split;auto;lia.
Qed.

Lemma trace p w u d : 7+length w < cmp p w u d -> recover (length w) u = w.
Proof.
  revert u. induction w as [|b w ih];intro u;[reflexivity|].
  intro high. destruct (@step p w b u d high) as [bit [empty|rest]].
  - now destruct w;[cbn [length recover];rewrite bit|discriminate].
  - cbn [recover length]. now rewrite bit,ih.
Qed.

Lemma deep p w u d :
  9+length w < ShapeCross.fee (hide p w) u 0 true d -> guess (length w) u = w.
Proof.
  destruct (Nat.eq_dec 0 (length w)) as [z|pos].
  { destruct w;[reflexivity|discriminate]. }
  unfold guess. intro high. apply (@trace p w _ d).
  unfold hide,code in high. unfold cmp,inside.
  destruct u as [|a [|r s]];cbn [inner ShapeCross.fee right_depth] in *;[lia| |].
  - destruct a;cbn [ShapeCross.fee ShapeCross.same] in high;
      destruct (Bool.eqb true d);lia.
  - pose proof (small a d) as a0. pose proof (small s d) as s0.
    cbn [ShapeCross.fee] in a0,s0.
    destruct (ShapeCross.same leaf a true d),
      (ShapeCross.same (turns (w ++ repeat false p)) r true d);lia.
Qed.

Lemma decode_hide p w : guess (length w) (hide p w) = w.
Proof.
  change (recover (length w) (inside p w) = w).
  unfold inside. induction w as [|[] w ih];[reflexivity| |].
  - change (true :: recover (length w) (turns (w ++ repeat false p)) = true :: w).
    now rewrite ih.
  - destruct w as [|[] w];[destruct p| |];simpl in *;congruence.
Qed.

Print Assumptions short.
Print Assumptions tight.
Print Assumptions step.
Print Assumptions trace.
Print Assumptions deep.
Print Assumptions decode_hide.
