(** The complete actual memo finder refines the bounded stamped probe.
    Successful calls restore the caller and return the nonempty probe result. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
  AguaLArenaMemoLayout AguaLArenaMemoProbe AguaLArenaMemoFindCode AguaLArenaMemoFindRegion
  AguaLArenaMemoFindState AguaLArenaMemoFindStep AguaLArenaMemoFindLoop AguaLFrontIdGet AguaLArenaMemoFindPrepare.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
  AguaLArenaMemoLayout AguaLArenaMemoProbe AguaLArenaMemoFindCode AguaLArenaMemoFindRegion
  AguaLArenaMemoFindState AguaLArenaMemoFindStep AguaLArenaMemoFindLoop AguaLFrontIdGet AguaLArenaMemoFindPrepare.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoFindFunction.
Definition memoFindModel schema m k1 k2 := memoProbe (words m (tier0 (memoArray schema)))
  k1 k2 (memoStamp schema m) (memoBase schema m) (memoCount schema m)
  (memoHome k1 k2 (memoCount schema m)) (W 0).
Local Opaque U W evalBin add mul memoFindRegion memoFindLoop.
Theorem memo_find_body p fuel schema s r final : locals s 5=W 0 ->
  step p (exec p fuel) (memoFindBody schema) s=Ok(r,final) ->
  heap final=heap s /\ exists values,r=Returned values /\
    memoFindModel schema (heap s) (locals s 0) (locals s 1)=values /\ values<>[].
Proof.
  intros Counter Run;apply memo_find_prepared in Run.
  cbn [step] in Run.
  destruct (step p (exec p fuel) (memoFindLoop (memoArray schema)) (memoStartState schema s))
    as [[signal last]|error] eqn:Loop;cbn [bind] in Run;[|discriminate].
  change (exec p (Datatypes.S fuel) (memoFindLoop (memoArray schema)) (memoStartState schema s)=Ok(signal,last)) in Loop.
  destruct (memo_find_loop p (Datatypes.S fuel) (memoArray schema) (memoStartState schema s) signal last Loop)
    as [Memory [[Signal Empty]|[values [Signal [Model Nonempty]]]]].
  - subst signal;cbn [step evalE bind] in Run;discriminate.
  - subst signal;injection Run as Signal Output;subst r final;split;[rewrite Memory;apply memo_start_heap|].
    exists values;split;[reflexivity|].
    unfold memoProbeAt in Model;rewrite memo_start_heap,memo_start_key1,memo_start_key2,memo_start_stamp,
      memo_start_base,memo_start_count,memo_start_cursor,memo_start_counter,Counter in Model.
    exact (conj Model Nonempty).
Qed.
Theorem memo_find_invoke p name schema fuel s k1 k2 values final :
  lookup p name=Some (exactMemoFind schema) ->
  invoke p (exec p fuel) name [k1;k2] s=Ok(values,final) ->
  values=memoFindModel schema (heap s) k1 k2 /\ final=s /\ values<>[].
Proof.
  intros Lookup Run;apply invoke_body with (fd:=exactMemoFind schema) in Run;[|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]];destruct fuel as [|fuel];[discriminate|].
  change (step p (exec p fuel) (memoFindBody schema) (State (heap s) (localsInit [k1;k2]))=Ok(r,last)) in Body.
  destruct (memo_find_body p fuel schema (State (heap s) (localsInit [k1;k2])) r last eq_refl Body)
    as [Memory [returned [Signal [Model Nonempty]]]].
  subst r;cbn [retVal] in Values;subst values;split;[symmetry;exact Model|].
  split;[rewrite Memory in Output;destruct s;exact Output|exact Nonempty].
Qed.
Print Assumptions memo_find_invoke.
End AguaLArenaMemoFindFunction.
