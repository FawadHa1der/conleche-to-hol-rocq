(** Capacity and byte-prefix facts acquired by the real stage prefix remain
    true at the complete phase-A endpoint, using full source size/byte
    preservation through the rest of the actual program. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBce AguaLBceFacts AguaLBcePostContract AguaLBcePost
  AguaLStageCalls AguaLInitialStages AguaLCapacity AguaLCapacityStage AguaLCapacityPreserved
  AguaLPinPrefix AguaLNoByteWrites.
Import ListNotations X64Words AguaL AguaLBce AguaLBceFacts AguaLBcePostContract AguaLBcePost
  AguaLStageCalls AguaLInitialStages AguaLCapacity AguaLCapacityStage AguaLCapacityPreserved
  AguaLPinPrefix AguaLNoByteWrites.
Open Scope string_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLInitialStagePost.

Theorem initial_stages_post p fuel tail slots a data s r t :
  lookup p "cap_check"=Some (capacityFunction slots) ->
  lookup p "pb_check"=Some (pinFunction a data) ->
  CapacityTailIncluded slots -> (Z.of_nat (List.length data)<wordModulus)%Z ->
  CapacityFits slots (heap s) -> programNoByteWrites p=true -> noByteWrites tail=true ->
  step p (exec p fuel) (initialStageCalls tail) s=Ok (r,t) ->
  CapacitiesN slots (heap t) /\ BytePreserved s t /\
  bytes (heap t) a=data++skipn (List.length data) (bytes (heap t) a).
Proof.
  intros Cap Pin Included DataFit Fit Program Tail Run.
  destruct (@initial_stages_success p fuel tail slots a data s r t Cap Pin Included DataFit Fit Run)
    as [Bounds [Prefix _]].
  assert (Bytes:BytePreserved s t).
  { apply (@step_no_byte_writes p (exec p fuel) Program (exec_no_byte_writes p fuel Program)
      (initialStageCalls tail) s r t); [exact Tail|exact Run]. }
  split.
  - apply capacities_sizes with (s:=s); [|exact Bounds].
    exact (post_sizes (@fsound_stepExec p fuel (initialStageCalls tail) s empty r t Run (holds_empty s))).
  - split; [exact Bytes|rewrite Bytes; exact Prefix].
Qed.

Print Assumptions initial_stages_post.
End AguaLInitialStagePost.
