(** Exact shared arguments and returned counts across ordinary declaration
    fields, including the original type-before-value order. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
 AguaLHoistPairTrace AguaLHoistFrame AguaLHoistCountedCalls AguaLHoistDepsCode AguaLHoistDepsField.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
 AguaLHoistPairTrace AguaLHoistFrame AguaLHoistDepsCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistDepsCounted.
Local Opaque U W add readWord fieldCall.
Theorem one p fuel s signal final:
 (forall args start values last,invoke p(exec p fuel)"hoist_walk" args start=Ok(values,last)->HoistFrame(heap start)(heap last))->
 step p(exec p fuel)(oneBody "hoist_walk")s=Ok(signal,final)->
 exists count,signal=Returned[count]/\
 AguaLHoistCountedCalls.Calls p fuel(locals s 1)(locals s 0)(locals s 3)(locals s 4)(W 4000000000)
 [readWord(heap s)(tier0 67)(add(locals s 2)(W 4))](locals s 5)(heap s)count(heap final)/\HoistFrame(heap s)(heap final).
Proof.
 intros Frame Run;unfold oneBody in Run;cbn[step bind]in Run.
 destruct(step p(exec p fuel)(fieldCall "hoist_walk" 4)s)as[[kind middle]|error]eqn:First;cbn[bind]in Run;[|discriminate].
 destruct(AguaLHoistDepsField.execution p fuel "hoist_walk" 4 s kind middle First)as[Kind[returned[after[Call[Middle Locals]]]]].
 subst kind middle;cbn[step evalE evalArgs bind retVal locals setLoc Nat.eqb]in Run.
 injection Run as Signal Final;subst signal final;exists(walkCount returned);split;[reflexivity|split].
 - eapply AguaLHoistCountedCalls.single with(start:=s)(final:=after);exact Call.
 - exact(Frame _ _ _ _ Call).
Qed.
Theorem two p fuel s signal final:
 (forall args start values last,invoke p(exec p fuel)"hoist_walk" args start=Ok(values,last)->HoistFrame(heap start)(heap last))->
 step p(exec p fuel)(twoBody "hoist_walk")s=Ok(signal,final)->
 exists count,signal=Returned[count]/\
 AguaLHoistCountedCalls.Calls p fuel(locals s 1)(locals s 0)(locals s 3)(locals s 4)(W 4000000000)
 [readWord(heap s)(tier0 67)(add(locals s 2)(W 4));readWord(heap s)(tier0 67)(add(locals s 2)(W 5))](locals s 5)(heap s)count(heap final)/\
 HoistFrame(heap s)(heap final).
Proof.
 intros Frame Run;unfold twoBody in Run;cbn[step bind]in Run.
 destruct(step p(exec p fuel)(fieldCall "hoist_walk" 4)s)as[[kind middle]|error]eqn:First;cbn[bind]in Run;[|discriminate].
 destruct(AguaLHoistDepsField.execution p fuel "hoist_walk" 4 s kind middle First)as[Kind[returned[after[Call[Middle Locals]]]]].
 subst kind middle;cbn[step bind]in Run.
 destruct(step p(exec p fuel)(fieldCall "hoist_walk" 5)(setLoc after 5(walkCount returned)))
 as[[kind last]|error]eqn:Second;cbn[bind]in Run;[|discriminate].
 destruct(AguaLHoistDepsField.execution p fuel "hoist_walk" 5(setLoc after 5(walkCount returned))kind last Second)
 as[Kind[nextValues[next[NextCall[Last NextLocals]]]]].
 subst kind last;cbn[step evalE evalArgs bind retVal locals setLoc Nat.eqb]in Run.
 injection Run as Signal Final;subst signal final.
 pose proof(Frame _ _ _ _ Call)as FirstFrame.
 pose proof(Frame _ _ _ _ NextCall)as NextFrame.
 Local Transparent readWord.
 assert(Field:readWord(heap after)(tier0 67)(add(locals s 2)(W 5))=readWord(heap s)(tier0 67)(add(locals s 2)(W 5))).
 { unfold readWord;rewrite(hoist_frame_arrays _ _ FirstFrame(tier0 67)ltac:(cbn[arr tier0];lia)ltac:(discriminate));reflexivity. }
 Local Opaque readWord.
 cbn[heap setLoc locals Nat.eqb]in NextCall;rewrite Locals,Field in NextCall.
 exists(walkCount nextValues);split;[reflexivity|split].
 - eapply AguaLHoistCountedCalls.next with(start:=s);[exact Call|].
   eapply AguaLHoistCountedCalls.single with(start:=setLoc after 5(walkCount returned))(final:=next);exact NextCall.
 - exact(AguaLHoistFrame.trans _ _ _ FirstFrame NextFrame).
Qed.
End AguaLHoistDepsCounted.
Print Assumptions AguaLHoistDepsCounted.two.
