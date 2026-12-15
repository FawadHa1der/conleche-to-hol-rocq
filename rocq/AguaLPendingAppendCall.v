(** The actual pend_push call supplies the store bounds and non-wrapping
    guard. Its caller still has to establish the promoted EREC decoding. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceState
  AguaLArenaMemory AguaLFrontIdGet AguaLEnvRec AguaLPendingCell AguaLPendingPush AguaLPendingProgram
  AguaLPendingMarker AguaLPendingItem AguaLPendingDecode AguaLPendingAppend
  AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceState
  AguaLArenaMemory AguaLFrontIdGet AguaLEnvRec AguaLPendingCell AguaLPendingPush
  AguaLPendingItem AguaLPendingDecode AguaLPendingAppend.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingAppendCall.

Local Opaque U W add mul readWord ld64 set64 AguaCheckerSourceProgram.

Lemma execution p fuel g i v m sig last :
  exec p fuel (body pushFunction) (State m (localsInit [g;i;v])) = Ok (sig,last) ->
  sig = Returned [W 0] /\ heap last = pendPushMem m g i v /\
  U (readWord m (tier0 1) (W 130)) < pendingLimit /\
  (3 * pendCount m + 2 < List.length (words m (tier0 137)))%nat /\
  bound (W 130) (words m (tier0 1)) = true.
Proof.
  destruct fuel as [|k]; [discriminate|].
  intro Run. rewrite exec_unroll in Run.
  cbn [pushFunction body step evalE evalC evalCmp evalArgs evalBin heap bind] in Run.
  destruct (ld64 m (tier0 1) (W 130)) as [n|err] eqn:Count;
    cbn [bind heap locals setLoc Nat.eqb] in Run; [|discriminate].
  destruct (U (W 4611686018427387904) <=? U n) eqn:Guard;
    cbn [bind step evalE evalArgs evalBin heap locals setLoc Nat.eqb localsInit nth] in Run;
    [discriminate|].
  repeat match type of Run with
  | context [if bound ?address ?array then _ else _] =>
      destruct (bound address array) eqn:?;
        cbn [bind step evalE evalArgs evalBin setHeap heap locals setLoc Nat.eqb localsInit nth] in Run;
        [|discriminate]
  end.
  injection Run as Signal Final. subst sig last.
  apply Z.leb_gt in Guard.
  rewrite U_W, Z.mod_small in Guard by (unfold wordModulus; lia).
  unfold pendPushMem, pendCount. rewrite (front_id_ld64 m (tier0 1) (W 130) n Count).
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Guard|].
  split.
  - match goal with
    | H : bound (add (mul (W 3) n) (W 2)) _ = true |- _ =>
      unfold bound in H; apply Z.ltb_lt in H; rewrite !size_set64 in H;
      rewrite (proj2 (addresses n Guard)) in H
    end.
    pose proof (U_range n). lia.
  - match goal with
    | H : bound (W 130) _ = true |- _ =>
      unfold bound in H; rewrite !size_set64 in H; exact H
    end.
Qed.

Theorem push_call fuel g i v s values last :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "pend_push" [g;i;v] s = Ok (values,last) ->
  values = [W 0] /\ locals last = locals s /\
  heap last = pendPushMem (heap s) g i v /\
  forall pend group,
    PendR (heap s) pend ->
    decVG (erecP (heap s)) (Z.to_nat (U g)) = Some group ->
    PendR (heap last) (pend ++ [Pending group (Z.to_nat (U i)) (Z.to_nat (U v))])%list.
Proof.
  intro Call.
  destruct (@invoke_body AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "pend_push" pushFunction [g;i;v] s values last AguaLPendingMarker.source_push Call)
    as (sig & t & Body & Values & Last).
  destruct (execution _ _ _ _ _ _ _ _ Body) as (Signal & Heap & Guard & Room & Control).
  subst sig values last. split; [reflexivity|]. split; [reflexivity|]. split; [exact Heap|].
  intros pend group Related Decode. cbn [heap]. rewrite Heap.
  exact (AguaLPendingAppend.append _ _ _ _ _ _ Related Decode Guard Room Control).
Qed.

End AguaLPendingAppendCall.
Print Assumptions AguaLPendingAppendCall.push_call.
