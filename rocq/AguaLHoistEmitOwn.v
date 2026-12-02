(** After emitting a bucket, the original loop copies its own row only
    when that row has no target. The target is read in the current memory. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet AguaLHoistFrame.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet.
Unset Implicit Arguments.
Module AguaLHoistEmitOwn.
Definition ownMemory m order target out cursor index:=
 if eqb(readWord m(tier0 200)(add target index))(W 0)
 then set64 m(tier0 200)(add out cursor)(readWord m(tier0 200)(add order index))else m.
Definition ownCursor m target cursor index:=
 if eqb(readWord m(tier0 200)(add target index))(W 0)then add cursor(W 1)else cursor.
Definition body:=Ite(Compare Eq(Ld64 200(Binary BAdd(Var 2)(Var 7)))(Const(W 0)))
 (Seq(St64 200(Binary BAdd(Var 5)(Var 6))(Ld64 200(Binary BAdd(Var 0)(Var 7))))
 (Assign 6(Binary BAdd(Var 6)(Const(W 1)))))Skip.
Local Opaque U W add readWord set64 eqb bound.
Theorem execution p k s signal final:
 step p k body s=Ok(signal,final)->
 signal=Normal/\heap final=ownMemory(heap s)(locals s 0)(locals s 2)(locals s 5)(locals s 6)(locals s 7)/\
 locals final 6=ownCursor(heap s)(locals s 2)(locals s 6)(locals s 7)/\
 (forall slot,slot<>6%nat->locals final slot=locals s slot).
Proof.
 intro Run;cbn[body step evalC evalE evalCmp evalBin bind]in Run.
 destruct(ld64(heap s)(tier0 200)(add(locals s 2)(locals s 7)))as[mark|error]eqn:Target;cbn[bind]in Run;[|discriminate].
 pose proof(front_id_ld64 _ _ _ _ Target)as Mark.
 destruct(eqb mark(W 0))eqn:Own;cbn[step evalE evalBin bind]in Run.
 - destruct(ld64(heap s)(tier0 200)(add(locals s 0)(locals s 7)))as[value|error]eqn:Source;cbn[bind]in Run;[|discriminate].
   pose proof(front_id_ld64 _ _ _ _ Source)as Value.
   destruct(bound(add(locals s 5)(locals s 6))(words(heap s)(tier0 200)))eqn:Room;
    cbn[bind step evalE evalBin heap locals setHeap]in Run;[|discriminate].
   injection Run as Signal Final;subst signal final;split;[reflexivity|split;[|split]].
   + cbn[heap setLoc setHeap];unfold ownMemory;rewrite Mark,Own,Value;reflexivity.
   + cbn[setLoc locals setHeap Nat.eqb];unfold ownCursor;rewrite Mark,Own;reflexivity.
   + intros slot Different;cbn[setLoc locals setHeap];rewrite(proj2(Nat.eqb_neq slot 6)Different);reflexivity.
 - injection Run as Signal Final;subst signal final;split;[reflexivity|split;[|split]].
   + unfold ownMemory;rewrite Mark,Own;reflexivity.
   + unfold ownCursor;rewrite Mark,Own;reflexivity.
   + intros;reflexivity.
Qed.
Theorem frame m order target out cursor index:AguaLHoistFrame.HoistFrame m(ownMemory m order target out cursor index).
Proof.
 unfold ownMemory;destruct(eqb(readWord m(tier0 200)(add target index))(W 0));
 [apply AguaLHoistFrame.array_write;lia|apply AguaLHoistFrame.refl].
Qed.
End AguaLHoistEmitOwn.
Print Assumptions AguaLHoistEmitOwn.execution.
