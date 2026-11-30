(** Actual string-record validation returns exactly its stored recursor
    prefix test and parent, preserving all memory. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet AguaLExprViewCode
 AguaLNameRecPrefixCode AguaLNameRecPool AguaLNameRecBytes.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet AguaLExprViewCode
 AguaLNameRecPrefixCode AguaLNameRecPool AguaLNameRecBytes.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLNameRecString.
Definition nameRecReply m t i:=
 if recPoolMatch m(readWord m(tierA 35 t)(add(mul i(W 4))(W 1)))
  (readWord m(tierA 35 t)(add(mul i(W 4))(W 2)))
 then[W 1;readWord m(tierA 35 t)(mul i(W 4))]else[W 0;W 0].
Local Opaque U W add mul eqb ld64 nameRecBytes.
Theorem name_rec_string p k s signal final:
 step p k nameRecString s=Ok(signal,final)->heap final=heap s/\signal=Returned(nameRecReply(heap s)(locals s 2)(locals s 3)).
Proof.
 intro Run;unfold nameRecString,exprViewCheck in Run;cbn[step evalC evalCmp evalE evalBin evalArgs bind]in Run.
 destruct(ld64(heap s)(tier0 1)(add(W 36)(locals s 2)))as[count|error]eqn:CountRead;cbn[negb bind]in Run;[|discriminate].
 destruct(U count<=?U(locals s 3));cbn[negb bind]in Run;[discriminate|].
 destruct(ld64(heap s)(tierA 35(locals s 2))(add(mul(locals s 3)(W 4))(W 2)))as[length|error]eqn:LengthRead;cbn[negb bind]in Run;[|discriminate].
 pose proof(front_id_ld64 _ _ _ _ LengthRead)as Length.
 unfold nameRecReply,recPoolMatch;rewrite Length.
 destruct(eqb length(W 3))eqn:Three;cbn[step evalE evalBin evalArgs negb bind]in Run.
 - destruct(ld64(heap s)(tierA 35(locals s 2))(add(mul(locals s 3)(W 4))(W 1)))as[offset|error]eqn:OffsetRead;cbn[negb bind]in Run;[|discriminate].
   pose proof(front_id_ld64 _ _ _ _ OffsetRead)as Offset;rewrite Offset.
   destruct(evalC nameRecBytes(setLoc s 4 offset))as[matched|error]eqn:Bytes;cbn[negb bind]in Run;[|discriminate].
   pose proof(name_rec_bytes(setLoc s 4 offset)matched Bytes)as Match;cbn[heap setLoc locals Nat.eqb]in Match;rewrite <-Match.
   destruct matched;cbn[step evalArgs evalE evalBin bind setLoc heap locals Nat.eqb]in Run.
   + destruct(ld64(heap s)(tierA 35(locals s 2))(mul(locals s 3)(W 4)))as[parent|error]eqn:ParentRead;cbn[negb bind]in Run;[|discriminate].
     pose proof(front_id_ld64 _ _ _ _ ParentRead)as Parent;rewrite Parent.
     injection Run as Signal Final;subst signal final;split;reflexivity.
   + injection Run as Signal Final;subst signal final;split;reflexivity.
 - injection Run as Signal Final;subst signal final;split;reflexivity.
Qed.
End AguaLNameRecString.
Print Assumptions AguaLNameRecString.name_rec_string.
