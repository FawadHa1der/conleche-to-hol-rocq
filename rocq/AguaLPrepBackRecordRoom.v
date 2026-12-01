(** Successful original record copy-back derives destination capacity for
    every visited field; no writable-room premise is supplied. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLBceState AguaLFrontIdGet
 AguaLPrepRestBounds AguaLPrepBackRecord.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLBceState AguaLFrontIdGet AguaLPrepRestBounds AguaLPrepBackRecord.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPrepBackRecordRoom.
Local Opaque U W add mul set64 readWord.
Theorem room p fuel name width base record index s values final query:
 lookup p name=Some(exactPrepBackRecord name width)->
 invoke p(exec p fuel)name[base;record;index]s=Ok(values,final)->U index<=U query<U width->
 bound(add(add(W 1)(mul width record))query)(words(heap s)(tier0 67))=true.
Proof.
 revert base record index s values final query;induction fuel as[|fuel IH];intros base record index s values final query Lookup Run Query.
 - unfold invoke in Run;rewrite Lookup in Run;discriminate.
 - unfold invoke at 1 in Run;rewrite Lookup in Run.
   cbn[exactPrepBackRecord body exec prepBackRecordBody step evalC evalE evalCmp evalArgs evalBin bind locals localsInit nth]in Run.
   destruct(U width<=?U index)eqn:Done;cbn[step evalE evalArgs bind retVal heap locals]in Run.
   + apply Z.leb_le in Done;lia.
   + apply Z.leb_gt in Done;cbn[step evalE evalArgs evalBin bind heap locals localsInit nth]in Run.
     destruct(ld64(heap s)(tier0 200)(add(add base(mul width record))index))as[value|error]eqn:Read;cbn[bind]in Run;[|discriminate].
     destruct(bound(add(add(W 1)(mul width record))index)(words(heap s)(tier0 67)))eqn:Room;cbn[bind]in Run;[|discriminate].
     destruct(Z.eq_dec(U query)(U index))as[Equal|Later].
     * apply U_injective in Equal;subst query;exact Room.
     * assert(Next:U(add index(W 1))=U index+1)by(apply prep_rest_increment;pose proof(U_range width);lia).
       cbn[step evalE evalArgs evalBin bind heap setHeap locals localsInit nth]in Run.
       match type of Run with
       |context[invoke ?program ?interpreter name[base;record;add index(W 1)]?start]=>
         change interpreter with(exec p fuel)in Run;
         destruct(invoke p(exec p fuel)name[base;record;add index(W 1)]start)as[[returned after]|error]eqn:Call;cbn[bind]in Run;[|discriminate];
         pose proof(IH base record(add index(W 1))start returned after query Lookup Call ltac:(rewrite Next;lia))as LaterRoom
       end.
       cbn[heap setHeap]in LaterRoom;unfold bound in LaterRoom|-*;rewrite size_set64 in LaterRoom;exact LaterRoom.
Qed.
End AguaLPrepBackRecordRoom.
Print Assumptions AguaLPrepBackRecordRoom.room.
