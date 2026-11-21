(** Successful checked return loads expose exactly the six physical block words. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet AguaLFrontInductiveFieldsCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet AguaLFrontInductiveFieldsCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveFieldsReturn.
Definition indFieldsWords m base:=
 [readWord m(tier0 70)base;readWord m(tier0 70)(add base(W 1));
 readWord m(tier0 70)(add base(W 2));readWord m(tier0 70)(add base(W 3));
 readWord m(tier0 70)(add base(W 4));readWord m(tier0 70)(add base(W 5))].
Local Opaque U W add ld64.
Theorem ind_fields_return_words p k s signal final:
 step p k indFieldsReturn s=Ok(signal,final)->signal=Returned(indFieldsWords(heap s)(locals s 1))/\final=s.
Proof.
 cbn[indFieldsReturn step evalArgs evalE bind];intro Run.
 repeat(match type of Run with
 |context[ld64 ?m ?a ?i]=>let value:=fresh"value"in let error:=fresh"error"in let Read:=fresh"Read"in
 destruct(ld64 m a i)as[value|error]eqn:Read;cbn[bind]in Run;[|discriminate]
 end).
 cbn[evalBin]in *.
 injection Run as <- <-;split;[|reflexivity];unfold indFieldsWords.
 repeat(match goal with H:ld64 ?m ?a ?i=Ok ?v|-_=>
 let R:=fresh"Word"in pose proof(front_id_ld64 m a i v H)as R;clear H;rewrite R end);reflexivity.
Qed.
End AguaLFrontInductiveFieldsReturn.
Print Assumptions AguaLFrontInductiveFieldsReturn.ind_fields_return_words.
