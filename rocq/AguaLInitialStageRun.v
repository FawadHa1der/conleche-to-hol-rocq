(** Lift the actual initial-stage prefix to a complete source function run.
    Byte preservation of the tail follows from the checked program, rather
    than from a caller-supplied semantic stage hypothesis. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLProgramRun AguaLStageCalls AguaLInitialStagePost
  AguaLCapacity AguaLCapacityStage AguaLPinPrefix AguaLNoByteWrites.
Import ListNotations X64Words AguaL AguaLProgramRun AguaLStageCalls AguaLInitialStagePost
  AguaLCapacity AguaLCapacityStage AguaLPinPrefix AguaLNoByteWrites.
Open Scope string_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLInitialStageRun.

Theorem initial_stage_run p name np nl tail slots a data fuel args m values final :
  lookup p name=Some (FunDecl np nl (initialStageCalls tail)) ->
  lookup p "cap_check"=Some (capacityFunction slots) ->
  lookup p "pb_check"=Some (pinFunction a data) ->
  CapacityTailIncluded slots -> (Z.of_nat (List.length data)<wordModulus)%Z ->
  CapacityFits slots m -> programNoByteWrites p=true ->
  run p fuel name args m=Ok (values,final) ->
  CapacitiesN slots final /\ (forall b,bytes final b=bytes m b) /\
  bytes m a=data++skipn (List.length data) (bytes m a).
Proof.
  intros Lookup Cap Pin Included DataFit Fit Program Run.
  pose proof (@lookup_no_byte_writes p name (FunDecl np nl (initialStageCalls tail)) Program Lookup) as Tail.
  change (noByteWrites tail=true) in Tail.
  rewrite (@run_lookup p fuel name (FunDecl np nl (initialStageCalls tail)) args m Lookup) in Run.
  destruct fuel as [|fuel]; [discriminate|].
  cbn [exec body] in Run.
  destruct (step p (exec p fuel) (initialStageCalls tail) (State m (localsInit args))) as [[signal s]|err] eqn:Body;
    [|discriminate].
  inversion Run; subst values final.
  destruct (@initial_stages_post p fuel tail slots a data (State m (localsInit args)) signal s
    Cap Pin Included DataFit Fit Program Tail Body) as [Bounds [Bytes Prefix]].
  split; [exact Bounds|split; [exact Bytes|rewrite Bytes in Prefix; exact Prefix]].
Qed.

Print Assumptions initial_stage_run.
End AguaLInitialStageRun.
