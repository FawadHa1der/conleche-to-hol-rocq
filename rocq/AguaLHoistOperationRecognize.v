(** The actual name read, nat_op_record call, and conditional dependency
    calls inside the physical definition-tag branch. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet
 AguaLHoistOperationCalls.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet
 AguaLHoistOperationCalls.
Unset Implicit Arguments.
Module AguaLHoistOperationRecognize.
Definition body recordName depsName walkName:=
 Seq(Assign 6(Ld64 67(Binary BAdd(Var 5)(Const(W 1)))))
 (Seq(Call[7%nat]recordName[Var 6])
 (Ite(Compare Ne(Var 7)(Const(W 0)))(AguaLHoistOperationCalls.body depsName walkName)Skip)).
Inductive Recognized p recordName depsName walkName index order target stack row:mem->mem->Prop:=
 |unrecognized fuel start query returned middle:
  query=readWord(heap start)(tier0 67)(add row(W 1))->
  invoke p(exec p fuel)recordName[query]start=Ok(returned,middle)->
  eqb(hd(W 0)returned)(W 0)=true->
  Recognized p recordName depsName walkName index order target stack row(heap start)(heap middle)
 |recognized fuel start query returned middle final:
  query=readWord(heap start)(tier0 67)(add row(W 1))->
  invoke p(exec p fuel)recordName[query]start=Ok(returned,middle)->
  eqb(hd(W 0)returned)(W 0)=false->
  Calls p depsName walkName index query order target stack(heap middle)final->
  Recognized p recordName depsName walkName index order target stack row(heap start)final.
Local Opaque U W add readWord eqb invoke exec AguaLHoistOperationCalls.body.
Theorem execution p fuel recordName depsName walkName s signal final:
 step p(exec p fuel)(body recordName depsName walkName)s=Ok(signal,final)->
 signal=Normal/\Recognized p recordName depsName walkName(locals s 4)(locals s 0)(locals s 2)(locals s 3)
   (locals s 5)(heap s)(heap final)/\
 (forall slot,slot<>6%nat->slot<>7%nat->slot<>8%nat->slot<>9%nat->slot<>10%nat->
   locals final slot=locals s slot).
Proof.
 intro Run;cbn[body step evalArgs evalE evalBin bind]in Run.
 destruct(ld64(heap s)(tier0 67)(add(locals s 5)(W 1)))as[query|error]eqn:Read;
 cbn[bind step evalArgs evalE]in Run;[|discriminate].
 pose proof(front_id_ld64 _ _ _ _ Read)as Query.
 cbn[setLoc locals Nat.eqb]in Run.
 destruct(invoke p(exec p fuel)recordName[query](setLoc s 6 query))as[[returned middle]|error]eqn:Call;
 cbn[bind step evalC evalE evalCmp]in Run;[|discriminate].
 pose proof(@invoke_locals p(exec p fuel)recordName _ (setLoc s 6 query)returned middle Call)as MiddleLocals.
 cbn[setLocs setLoc heap locals hd tl Nat.eqb]in Run.
 destruct(eqb(hd(W 0)returned)(W 0))eqn:Guard;cbn[negb step]in Run.
 - injection Run as Signal Final;subst signal final;split;[reflexivity|split].
   + cbn[setLocs setLoc heap];eapply unrecognized with(start:=setLoc s 6 query)(query:=query);[symmetry;exact Query|exact Call|exact Guard].
   + intros slot Six Seven Eight Nine Ten;cbn[setLocs setLoc locals hd tl];rewrite MiddleLocals;cbn[setLoc locals].
     destruct(Nat.eqb slot 7)eqn:A;[apply Nat.eqb_eq in A;contradiction|].
     destruct(Nat.eqb slot 6)eqn:B;[apply Nat.eqb_eq in B;contradiction|reflexivity].
 - destruct(AguaLHoistOperationCalls.execution p fuel depsName walkName
    (setLoc middle 7(hd(W 0)returned))signal final Run)as[Signal[Calls Locals]].
   subst signal;split;[reflexivity|split].
   + cbn[setLoc heap locals Nat.eqb]in Calls;rewrite MiddleLocals in Calls;cbn[setLoc heap locals Nat.eqb]in Calls.
     eapply recognized with(start:=setLoc s 6 query)(query:=query);[symmetry;exact Query|exact Call|exact Guard|exact Calls].
   + intros slot Six Seven Eight Nine Ten;rewrite(Locals slot Eight Nine Ten).
     cbn[setLoc locals];rewrite MiddleLocals;cbn[setLoc locals].
     destruct(Nat.eqb slot 7)eqn:A;[apply Nat.eqb_eq in A;contradiction|].
     destruct(Nat.eqb slot 6)eqn:B;[apply Nat.eqb_eq in B;contradiction|reflexivity].
Qed.
End AguaLHoistOperationRecognize.
Print Assumptions AguaLHoistOperationRecognize.execution.
