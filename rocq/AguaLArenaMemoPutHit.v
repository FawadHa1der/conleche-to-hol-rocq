(** An actual memo put on a found key changes only the value word. Its
    checked store supplies the exact physical slot-value bound. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemoLayout AguaLArenaMemoPutCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemoLayout AguaLArenaMemoPutCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoPutHit.
Local Opaque U W evalBin add mul.
Theorem memo_put_hit_body p k schema grow s r final : locals s 3<>W 0 ->
  step p k (memoPutBody schema grow) s=Ok(r,final) ->
  r=Returned [W 0] /\ heap final=set64 (heap s) (tier0 (memoArray schema))
    (add (mul (locals s 4) (W 4)) (W 3)) (locals s 2) /\
  bound (add (mul (locals s 4) (W 4)) (W 3)) (words (heap s) (tier0 (memoArray schema)))=true.
Proof.
  intros Found Run;unfold memoPutBody in Run;cbn [step evalC evalE evalCmp evalArgs bind] in Run.
  rewrite (proj2 (eqb_false _ _) Found) in Run;cbn [bind] in Run.
  change (evalBin BAdd (evalBin BMul (locals s 4) (W 4)) (W 3)) with (add (mul (locals s 4) (W 4)) (W 3)) in Run.
  destruct (bound (add (mul (locals s 4) (W 4)) (W 3)) (words (heap s) (tier0 (memoArray schema)))) eqn:Bound;
    cbn [bind] in Run;[|discriminate].
  injection Run as Signal Output;subst r final;split;[reflexivity|split;reflexivity].
Qed.
Theorem memo_put_hit_invoke p fuel name schema grow s k1 k2 value found slot values final :
  lookup p name=Some (exactMemoPut schema grow) -> found<>W 0 ->
  invoke p (exec p fuel) name [k1;k2;value;found;slot] s=Ok(values,final) ->
  values=[W 0] /\ locals final=locals s /\
  heap final=set64 (heap s) (tier0 (memoArray schema)) (add (mul slot (W 4)) (W 3)) value /\
  bound (add (mul slot (W 4)) (W 3)) (words (heap s) (tier0 (memoArray schema)))=true.
Proof.
  intros Lookup Found Run;apply invoke_body with (fd:=exactMemoPut schema grow) in Run;[|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]];destruct fuel as [|fuel];[discriminate|].
  change (step p (exec p fuel) (memoPutBody schema grow) (State (heap s) (localsInit [k1;k2;value;found;slot]))=Ok(r,last)) in Body.
  destruct (memo_put_hit_body p (exec p fuel) schema grow (State (heap s) (localsInit [k1;k2;value;found;slot])) r last Found Body)
    as [Signal [Memory Bound]].
  subst r final;split;[exact Values|split;[reflexivity|exact (conj Memory Bound)]].
Qed.
Print Assumptions memo_put_hit_invoke.
End AguaLArenaMemoPutHit.
