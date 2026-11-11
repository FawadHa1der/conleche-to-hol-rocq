(** The actual first two calls of check_a establish natural arena capacity
    bounds and the complete pin ROM prefix. Their exact state transitions
    preserve the loaded heap before presizing/interning starts. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLStageCalls
  AguaLCapacity AguaLCapacityStage AguaLPinPrefix AguaLPinStage.
Import ListNotations X64Words AguaL AguaLBceState AguaLStageCalls
  AguaLCapacity AguaLCapacityStage AguaLPinPrefix AguaLPinStage.
Open Scope string_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLInitialStages.

Theorem initial_stages_success p fuel tail slots a data s r t :
  lookup p "cap_check"=Some (capacityFunction slots) ->
  lookup p "pb_check"=Some (pinFunction a data) ->
  CapacityTailIncluded slots -> (Z.of_nat (List.length data)<wordModulus)%Z ->
  CapacityFits slots (heap s) ->
  step p (exec p fuel) (initialStageCalls tail) s=Ok (r,t) ->
  CapacitiesN slots (heap s) /\
  bytes (heap s) a=data++skipn (List.length data) (bytes (heap s) a) /\
  exists next, heap next=heap s /\ step p (exec p fuel) tail next=Ok (r,t).
Proof.
  intros CapLookup PinLookup Included DataFit Fit Run.
  destruct (@stage_call_then p (exec p fuel) 2 "cap_check"
    (Seq (Call [2%nat] "pb_check" []) tail) s r t Run) as [capValues [afterCap [CapRun Rest]]].
  destruct (@capacity_invoke_success p "cap_check" slots fuel s capValues afterCap CapLookup CapRun)
    as [CapValues [CapSame Bounds]].
  subst capValues afterCap.
  destruct (@stage_call_then p (exec p fuel) 2 "pb_check" tail
    (setLocs s [2%nat] [W 0]) r t Rest) as [pinValues [afterPins [PinRun Tail]]].
  destruct (@pin_invoke_success p "pb_check" a data fuel (setLocs s [2%nat] [W 0])
    pinValues afterPins PinLookup DataFit PinRun) as [PinValues [PinMemory [PinLocals Prefix]]].
  rewrite setLocs_heap in PinMemory,Prefix.
  split; [apply capacities_natural; assumption|split; [exact Prefix|]].
  exists (setLocs afterPins [2%nat] pinValues); split; [rewrite setLocs_heap; exact PinMemory|exact Tail].
Qed.

Print Assumptions initial_stages_success.
End AguaLInitialStages.
