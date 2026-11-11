(** Expose the exact arena-entry state inside a successful complete source run. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLProgramRun AguaLCapacity AguaLCapacityStage
  AguaLPinPrefix AguaLConsPresize AguaLPow2AtLeast AguaLPresizeTables AguaLPresizeFrame AguaLPresizePrefix.
Import ListNotations X64Words AguaL AguaLProgramRun AguaLCapacity AguaLCapacityStage
  AguaLPinPrefix AguaLConsPresize AguaLPow2AtLeast AguaLPresizeTables AguaLPresizeFrame AguaLPresizePrefix.
Open Scope string_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLPresizeRun.
Theorem presized_stage_run p name np nl tail slots a data input app lam all fuel args m values final :
  lookup p name=Some (FunDecl np nl (presizedStageCalls tail)) ->
  lookup p "cap_check"=Some (capacityFunction slots) ->
  lookup p "pb_check"=Some (pinFunction a data) ->
  lookup p "presize_tables"=Some (presizeTablesFunction input) ->
  lookup p "pow2_at_least"=Some pow2Function ->
  lookup p "app_presize"=Some (presizeFunction app) ->
  lookup p "lam_presize"=Some (presizeFunction lam) ->
  lookup p "forall_presize"=Some (presizeFunction all) ->
  CapacityTailIncluded slots -> (Z.of_nat (List.length data)<wordModulus)%Z -> CapacityFits slots m ->
  run p fuel name args m=Ok (values,final) ->
  CapacitiesN slots m /\ bytes m a=data++skipn (List.length data) (bytes m a) /\
  exists k sig last next,
    fuel=Datatypes.S k /\ values=retVal sig /\ final=heap last /\
    heap next=presizeTablesMem m input app lam all /\
    HeaderFrame [tier0 app;tier0 lam;tier0 all] m (heap next) /\
    step p (exec p k) tail next=Ok (sig,last).
Proof.
  intros Lookup Cap Pin Size Pow App Lam All Included DataFit Fit Run.
  rewrite (@run_lookup p fuel name (FunDecl np nl (presizedStageCalls tail)) args m Lookup) in Run.
  destruct fuel as [|fuel]; [discriminate|]; cbn [exec body] in Run.
  destruct (step p (exec p fuel) (presizedStageCalls tail) (State m (localsInit args)))
    as [[sig last]|err] eqn:Body; [|discriminate].
  inversion Run; subst values final.
  destruct (@presized_stages_success p fuel tail slots a data input app lam all (State m (localsInit args))
    sig last Cap Pin Size Pow App Lam All Included DataFit Fit Body)
    as [Bounds [Prefix [next [Heap [Frame Tail]]]]].
  split; [exact Bounds|split; [exact Prefix|]].
  exists fuel,sig,last,next; split; [reflexivity|split; [reflexivity|split; [reflexivity|]]].
  split; [exact Heap|split; assumption].
Qed.
Print Assumptions presized_stage_run.
End AguaLPresizeRun.
