(** Complete actual memo put invocation on a fresh key without growth.
    The value write follows the checked epoch/key/count prefix. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemoLayout AguaLArenaMemoGeometry
  AguaLArenaMemoFreshMemory AguaLArenaMemoPutCode AguaLArenaMemoPutState AguaLArenaMemoPutNoGrow.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemoLayout AguaLArenaMemoGeometry
  AguaLArenaMemoFreshMemory AguaLArenaMemoPutCode AguaLArenaMemoPutState AguaLArenaMemoPutNoGrow.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoPutFresh.
Local Opaque U W evalBin add mul memoPutFresh.
Theorem memo_put_fresh_body p k schema grow s r final :
  locals s 3=W 0 -> memoGrowNeeded schema (heap s)=false ->
  step p k (memoPutBody schema grow) s=Ok(r,final) ->
  r=Returned [W 0] /\ heap final=memoFreshMemory schema (heap s) (locals s 4) (memoStamp schema (heap s))
    (locals s 0) (locals s 1) (locals s 2) (add (memoLiveCount schema (heap s)) (W 1)).
Proof.
  intros Fresh NoGrow Run;unfold memoPutBody in Run;cbn [step evalC evalE evalCmp bind] in Run.
  rewrite Fresh,X64Words.eqb_refl in Run;cbn [bind] in Run.
  destruct (step p k (memoPutFresh schema grow) s) as [[signal mid]|error] eqn:Prefix;cbn [bind] in Run;[|discriminate].
  destruct (memo_put_fresh_nogrow p k schema grow s signal mid NoGrow Prefix) as [Signal [Memory [Value Slot]]].
  subst signal;cbn [bind evalE evalArgs] in Run;rewrite Value,Slot in Run.
  change (evalBin BAdd (evalBin BMul (locals s 4) (W 4)) (W 3)) with (memoAddress (locals s 4) 3) in Run.
  destruct (bound (memoAddress (locals s 4) 3) (words (heap mid) (tier0 (memoArray schema)))) eqn:Bound;
    cbn [bind] in Run;[|discriminate].
  injection Run as Signal Output;subst r final;split;[reflexivity|].
  cbn [heap setHeap];rewrite Memory;reflexivity.
Qed.
Theorem memo_put_fresh_invoke p fuel name schema grow s k1 k2 value slot values final :
  lookup p name=Some (exactMemoPut schema grow) -> memoGrowNeeded schema (heap s)=false ->
  invoke p (exec p fuel) name [k1;k2;value;W 0;slot] s=Ok(values,final) ->
  values=[W 0] /\ locals final=locals s /\
  heap final=memoFreshMemory schema (heap s) slot (memoStamp schema (heap s)) k1 k2 value
    (add (memoLiveCount schema (heap s)) (W 1)).
Proof.
  intros Lookup NoGrow Run;apply invoke_body with (fd:=exactMemoPut schema grow) in Run;[|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]];destruct fuel as [|fuel];[discriminate|].
  change (step p (exec p fuel) (memoPutBody schema grow) (State (heap s) (localsInit [k1;k2;value;W 0;slot]))=Ok(r,last)) in Body.
  destruct (memo_put_fresh_body p (exec p fuel) schema grow
    (State (heap s) (localsInit [k1;k2;value;W 0;slot])) r last eq_refl NoGrow Body) as [Signal Memory].
  subst r final;exact (conj Values (conj eq_refl Memory)).
Qed.
Print Assumptions memo_put_fresh_invoke.
End AguaLArenaMemoPutFresh.
