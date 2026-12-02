(** Actual declaration dispatch retains ordered ordinary calls, exact
    shared arguments and returned counts, or the original block call. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
 AguaLHoistPairTrace AguaLHoistFrame AguaLHoistCountedCalls AguaLHoistOrdinaryKeys
 AguaLHoistDepsCode AguaLHoistDepsCounted AguaLHoistDepsBlock.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
 AguaLHoistPairTrace AguaLHoistFrame AguaLHoistOrdinaryKeys AguaLHoistDepsCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistDepsChoiceCounted.
Local Opaque U W add readWord X64Words.eqb oneBody twoBody blockCall valueCondition.
Theorem execution p fuel s signal final:
 (forall args start values last,invoke p(exec p fuel)"hoist_walk" args start=Ok(values,last)->HoistFrame(heap start)(heap last))->
 locals s 7=readWord(heap s)(tier0 67)(locals s 2)->
 step p(exec p fuel)(dispatchBody "hoist_walk" "hoist_block_go")s=Ok(signal,final)->
 exists count,signal=Returned[count]/\
 ((X64Words.eqb(locals s 7)(W 6)=false/\
 AguaLHoistCountedCalls.Calls p fuel(locals s 1)(locals s 0)(locals s 3)(locals s 4)(W 4000000000)
 (ordinaryKeys(heap s)(locals s 2))(locals s 5)(heap s)count(heap final)/\HoistFrame(heap s)(heap final))\/
 (locals s 7=W 6/\exists returned after,
 invoke p(exec p fuel)"hoist_block_go"
 [locals s 0;locals s 1;locals s 3;locals s 4;locals s 5;
 readWord(heap s)(tier0 67)(add(locals s 2)(W 2));readWord(heap s)(tier0 67)(add(locals s 2)(W 3));W 0]s=Ok(returned,after)/\
 count=walkCount returned/\final=setLoc after 5(walkCount returned))).
Proof.
 intros Frame Tag Run;unfold dispatchBody in Run;cbn[step evalC evalE evalCmp bind]in Run.
 destruct(X64Words.eqb(locals s 7)(W 1))eqn:One;cbn[step bind]in Run.
 - destruct(step p(exec p fuel)(oneBody "hoist_walk")s)as[[kind after]|error]eqn:Call;cbn[bind]in Run;[|discriminate].
   destruct(AguaLHoistDepsCounted.one p fuel s kind after Frame Call)as[count[Kind[Calls Preserved]]].
   subst kind;injection Run as Signal Final;subst signal final;exists count;split;[reflexivity|left;split].
   + apply eqb_spec in One;rewrite One;reflexivity.
   + split;[unfold ordinaryKeys,selected;rewrite <-Tag,One;exact Calls|exact Preserved].
 - rewrite value_eval in Run;cbn[bind]in Run;unfold valueTag in Run.
   destruct(X64Words.eqb(locals s 7)(W 2)||(X64Words.eqb(locals s 7)(W 3)||X64Words.eqb(locals s 7)(W 4)))eqn:Value;cbn[step bind]in Run.
   + destruct(step p(exec p fuel)(twoBody "hoist_walk")s)as[[kind after]|error]eqn:Call;cbn[bind]in Run;[|discriminate].
     destruct(AguaLHoistDepsCounted.two p fuel s kind after Frame Call)as[count[Kind[Calls Preserved]]].
     subst kind;injection Run as Signal Final;subst signal final;exists count;split;[reflexivity|left;split].
     * apply orb_true_iff in Value;destruct Value as[Two|Rest];[apply eqb_spec in Two;rewrite Two;reflexivity|].
       apply orb_true_iff in Rest;destruct Rest as[Three|Four];apply eqb_spec in Three||apply eqb_spec in Four;
       [rewrite Three;reflexivity|rewrite Four;reflexivity].
     * split;[|exact Preserved].
       unfold ordinaryKeys,selected;rewrite <-Tag,One.
       destruct(X64Words.eqb(locals s 7)(W 2)),(X64Words.eqb(locals s 7)(W 3)),(X64Words.eqb(locals s 7)(W 4));cbn in Value|-*;try discriminate;exact Calls.
   + destruct(X64Words.eqb(locals s 7)(W 6))eqn:Block;cbn[negb step evalE evalArgs bind]in Run.
     * destruct(AguaLHoistDepsBlock.execution p fuel "hoist_block_go" s signal final Run)
       as[returned[after[Call[Signal Final]]]].
       exists(walkCount returned);split;[exact Signal|right;split;[apply eqb_spec;exact Block|]].
       exists returned,after;split;[exact Call|split;[reflexivity|exact Final]].
     * injection Run as Signal Final;subst signal final;exists(locals s 5);split;[reflexivity|left;split;[reflexivity|split]].
       -- unfold ordinaryKeys,selected;rewrite <-Tag,One.
          destruct(X64Words.eqb(locals s 7)(W 2)),(X64Words.eqb(locals s 7)(W 3)),(X64Words.eqb(locals s 7)(W 4));cbn in Value|-*;try discriminate;constructor.
       -- apply AguaLHoistFrame.refl.
Qed.
End AguaLHoistDepsChoiceCounted.
Print Assumptions AguaLHoistDepsChoiceCounted.execution.
