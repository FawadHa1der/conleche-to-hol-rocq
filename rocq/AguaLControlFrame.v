(** Control-transfer representation forgets forward facts using the true
    empty fact map. None means unreachable upstream and is never used as a
    substitute for a reachable break state. Normal successor facts are
    re-established from the actual source step. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import AguaL AguaLBce AguaLBceFacts AguaLFlowState AguaLCompileContext AguaLCompilerState
  AguaLStateContext AguaLFramedState.
Import AguaLBce AguaLBceFacts AguaLFlowState AguaLCompileContext AguaLCompilerState AguaLStateContext AguaLFramedState.
Set Implicit Arguments.
Module AguaLControlFrame.
Definition controlContext c := withFacts c (Some empty).
Definition ControlFrame G c l d F budget := FramedState G (controlContext c) l d F budget.
Theorem framed_control_frame G c l d F budget : FramedState G c l d F budget -> ControlFrame G c l d F budget.
Proof.
  intro State; eapply framed_recontext with (c:=c); [repeat split; reflexivity|exact State|].
  split; [apply holds_empty|exact (proj2 (compiler_flow (framed_compiler State)))].
Qed.
Theorem control_frame_context G c c' l d F budget : SamePhysicalContext c c' -> ControlFrame G c l d F budget ->
  ControlFrame G c' l d F budget.
Proof.
  intros Same State; eapply framed_recontext with (c:=controlContext c); [exact Same|exact State|].
  split; [apply holds_empty|].
  destruct Same as [Tab _]; intro a.
  change (Z.of_nat (tMinimum (tab c') a)<=Z.of_nat (List.length (AguaL.words (AguaL.heap l) a)))%Z.
  rewrite Tab; exact (proj2 (compiler_flow (framed_compiler State)) a).
Qed.
Theorem control_frame_restore G c c' l d F budget : SamePhysicalContext c c' -> ControlFrame G c l d F budget ->
  FlowState c' l -> FramedState G c' l d F budget.
Proof. intros Same State Flow; eapply framed_recontext with (c:=controlContext c); [exact Same|exact State|exact Flow]. Qed.
Print Assumptions framed_control_frame.
Print Assumptions control_frame_restore.
End AguaLControlFrame.
