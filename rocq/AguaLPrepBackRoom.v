(** Successful complete copy-back derives room for every target record and
    field from the real checked writes, with no capacity premise. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLPrepRestBounds AguaLPrepRecordMemory
 AguaLPrepBackRecord AguaLPrepBackRecordRoom AguaLPrepBack.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLPrepRestBounds AguaLPrepRecordMemory AguaLPrepBack.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPrepBackRoom.
Local Opaque U W add mul set64 readWord recordCopyMemory.
Theorem room p fuel name recordName width buffer count index s values final query field:
 lookup p name=Some(exactPrepBack name recordName width)->lookup p recordName=Some(AguaLPrepBackRecord.exactPrepBackRecord recordName width)->
 invoke p(exec p fuel)name[buffer;count;index]s=Ok(values,final)->U index<=U query<U count->U field<U width->
 bound(add(add(W 1)(mul width query))field)(words(heap s)(tier0 67))=true.
Proof.
 revert buffer count index s values final query field;induction fuel as[|fuel IH];intros buffer count index s values final query field Lookup RecordLookup Run Query Field.
 - unfold invoke in Run;rewrite Lookup in Run;discriminate.
 - unfold invoke at 1 in Run;rewrite Lookup in Run.
   cbn[exactPrepBack body exec prepBackBody step evalC evalE evalCmp evalArgs evalBin bind locals localsInit nth]in Run.
   destruct(U count<=?U index)eqn:Done;cbn[step evalE evalArgs bind retVal heap locals]in Run.
   + apply Z.leb_le in Done;lia.
   + apply Z.leb_gt in Done;cbn[step evalE evalArgs evalBin bind heap locals localsInit nth]in Run.
     match type of Run with
     |context[invoke ?program ?interpreter recordName ?args ?start]=>
       change interpreter with(exec p fuel)in Run;
       destruct(invoke p(exec p fuel)recordName args start)as[[copied afterCopy]|error]eqn:Copy;cbn[bind]in Run;[|discriminate];
       pose proof(AguaLPrepBackRecordRoom.room p fuel recordName width buffer index(W 0)start copied afterCopy field RecordLookup Copy
         ltac:(change(U(W 0))with 0;pose proof(U_range field);lia))as HeadRoom;
       destruct(AguaLPrepBackRecord.execution p fuel recordName width buffer index(W 0)start copied afterCopy RecordLookup Copy)as[Copied AfterCopy];subst copied afterCopy
     end.
     destruct(Z.eq_dec(U query)(U index))as[Equal|Later].
     * apply U_injective in Equal;subst query;exact HeadRoom.
     * assert(Next:U(add index(W 1))=U index+1)by(apply prep_rest_increment;pose proof(U_range count);lia).
       cbn[setLocs setLoc locals heap hd tl step evalE evalArgs evalBin bind Nat.eqb localsInit nth]in Run.
       match type of Run with
       |context[invoke ?program ?interpreter name[buffer;count;add index(W 1)]?start]=>
         change interpreter with(exec p fuel)in Run;
         destruct(invoke p(exec p fuel)name[buffer;count;add index(W 1)]start)as[[returned after]|error]eqn:Call;cbn[bind]in Run;[|discriminate];
         pose proof(IH buffer count(add index(W 1))start returned after query field Lookup RecordLookup Call ltac:(rewrite Next;lia)Field)as LaterRoom
       end.
       cbn[heap setLoc]in LaterRoom;unfold bound in LaterRoom|-*;rewrite AguaLPrepRecordMemory.sizes in LaterRoom;exact LaterRoom.
Qed.
End AguaLPrepBackRoom.
Print Assumptions AguaLPrepBackRoom.room.
