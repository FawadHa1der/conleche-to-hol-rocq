(** Compose the three actual initial calls in check_a.  The tail starts
    from the exact presized loader heap, with capacities and ROM verified. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLStageCalls AguaLInitialStages
  AguaLCapacity AguaLCapacityStage AguaLPinPrefix AguaLConsPresize AguaLPow2AtLeast
  AguaLPresizeTables AguaLPresizeFrame.
Import ListNotations X64Words AguaL AguaLBceState AguaLStageCalls AguaLInitialStages
  AguaLCapacity AguaLCapacityStage AguaLPinPrefix AguaLConsPresize AguaLPow2AtLeast
  AguaLPresizeTables AguaLPresizeFrame.
Open Scope string_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLPresizePrefix.
Definition presizedStageCalls tail := initialStageCalls (Seq (Call [2%nat] "presize_tables" []) tail).
Theorem presized_stages_success p fuel tail slots a data input app lam all s r t :
  lookup p "cap_check"=Some (capacityFunction slots) ->
  lookup p "pb_check"=Some (pinFunction a data) ->
  lookup p "presize_tables"=Some (presizeTablesFunction input) ->
  lookup p "pow2_at_least"=Some pow2Function ->
  lookup p "app_presize"=Some (presizeFunction app) ->
  lookup p "lam_presize"=Some (presizeFunction lam) ->
  lookup p "forall_presize"=Some (presizeFunction all) ->
  CapacityTailIncluded slots -> (Z.of_nat (List.length data)<wordModulus)%Z ->
  CapacityFits slots (heap s) ->
  step p (exec p fuel) (presizedStageCalls tail) s=Ok (r,t) ->
  CapacitiesN slots (heap s) /\
  bytes (heap s) a=data++skipn (List.length data) (bytes (heap s) a) /\
  exists next, heap next=presizeTablesMem (heap s) input app lam all /\
    HeaderFrame [tier0 app;tier0 lam;tier0 all] (heap s) (heap next) /\
    step p (exec p fuel) tail next=Ok (r,t).
Proof.
  intros Cap Pin Size Pow App Lam All Included DataFit Fit Run.
  destruct (@initial_stages_success p fuel (Seq (Call [2%nat] "presize_tables" []) tail)
    slots a data s r t Cap Pin Included DataFit Fit Run) as [Bounds [Prefix [mid [Heap Rest]]]].
  destruct (@stage_call_then p (exec p fuel) 2 "presize_tables" tail mid r t Rest)
    as [values [u [SizeRun Tail]]].
  destruct (@presize_tables_invoke_success p fuel "presize_tables" input app lam all mid values u
    Size Pow App Lam All SizeRun) as [Values State]; subst values u.
  split; [exact Bounds|split; [exact Prefix|]].
  exists (setLocs (AguaL.State (presizeTablesMem (heap mid) input app lam all) (locals mid)) [2%nat] [W 0]).
  split; [rewrite setLocs_heap; cbn [heap]; rewrite Heap; reflexivity|].
  split; [rewrite setLocs_heap; cbn [heap]; rewrite Heap; apply presize_tables_header_frame|exact Tail].
Qed.
Print Assumptions presized_stages_success.
End AguaLPresizePrefix.
