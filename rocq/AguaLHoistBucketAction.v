(** Successful execution of one original bucket row has the exact append
    footprint and retains all six loop parameters. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet
 AguaLHoistBucketMemory AguaLHoistBucketAppend.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet AguaLHoistBucketMemory.
Unset Implicit Arguments.
Module AguaLHoistBucketAction.
Definition body:=Seq(Assign 6(Ld64 200(Binary BAdd(Var 0)(Var 5))))
 (Ite(Compare Ne(Var 6)(Const(W 0)))AguaLHoistBucketAppend.body Skip).
Local Opaque U W add readWord eqb AguaLHoistBucketAppend.body.
Theorem execution p k s signal final:
 step p k body s=Ok(signal,final)->
 signal=Normal/\heap final=bucketMemory(heap s)(locals s 0)(locals s 2)(locals s 3)(locals s 4)(locals s 5)/\
 (forall slot,(slot<6)%nat->locals final slot=locals s slot).
Proof.
 intro Run;cbn[body step evalE evalBin bind]in Run.
 destruct(ld64(heap s)(tier0 200)(add(locals s 0)(locals s 5)))as[mark|error]eqn:Read;cbn[bind]in Run;[|discriminate].
 pose proof(front_id_ld64 _ _ _ _ Read)as Mark.
 cbn[step evalC evalE evalCmp bind setLoc locals Nat.eqb]in Run.
 destruct(eqb mark(W 0))eqn:Empty;cbn[negb step]in Run.
 - injection Run as Signal Final;subst signal final;split;[reflexivity|split].
   + unfold bucketMemory;rewrite Mark,Empty;reflexivity.
   + intros slot Small;cbn[setLoc locals Nat.eqb];destruct slot as[|[|[|[|[|[|slot]]]]]];try reflexivity;lia.
 - destruct(AguaLHoistBucketAppend.execution p k(setLoc s 6 mark)signal final Run)as[Signal Final].
   split;[exact Signal|subst final;cbn[heap locals setLoc Nat.eqb];split].
   + unfold bucketMemory;rewrite Mark,Empty;reflexivity.
   + intros slot Small;destruct slot as[|[|[|[|[|[|slot]]]]]];try reflexivity;lia.
Qed.
End AguaLHoistBucketAction.
Print Assumptions AguaLHoistBucketAction.execution.
