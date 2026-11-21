(** Input observations of the actual ifl_ids loop retain raw numeric IDs.
    Missing progress and the original long-number sentinel both reject. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontNumEndCode AguaLFrontReadNatValue AguaLFrontNumericInputFrame.
Import ListNotations X64Words AguaL AguaLFrontNumEndCode AguaLFrontReadNatValue AguaLFrontNumericInputFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveIdsRead.
Inductive indIdsTransition:=IndIdsDone|IndIdsSkip:word->indIdsTransition|IndIdsEmit:word->word->indIdsTransition.
Definition indIdsNext m cursor:=
 if U(len8 m 243)<=?U cursor then Some IndIdsDone else
 let c:=W(UB(getD(B 0)(bytes m 243)(U cursor)))in
 if eqb c(W 93)then Some IndIdsDone else
 if (U(W 48)<=?U c)&&(U c<=?U(W 57))then
 let ending:=numEndValue m cursor in
 if U ending<=?U cursor then None else
 let id:=readNatValue m cursor ending in
 if eqb id(W 18446744073709551615)then None else Some(IndIdsEmit ending id)
 else Some(IndIdsSkip(add cursor(W 1))).
Fixpoint indIdsReadFuel fuel m cursor:=match fuel with
 |O=>None|Datatypes.S fuel=>match indIdsNext m cursor with
 |None=>None|Some IndIdsDone=>Some[]
 |Some(IndIdsSkip cursor)=>indIdsReadFuel fuel m cursor
 |Some(IndIdsEmit cursor id)=>match indIdsReadFuel fuel m cursor with
 |None=>None|Some values=>Some(id::values)end end end.
Local Opaque U W add eqb readNatValue.
Theorem ind_ids_next_input m after cursor:
 (forall a,bytes after a=bytes m a)->indIdsNext after cursor=indIdsNext m cursor.
Proof.
 intro Bytes;unfold indIdsNext.
 rewrite(num_end_input_frame m after cursor),(read_nat_value_input_frame m after cursor)by apply Bytes.
 unfold len8;rewrite Bytes;reflexivity.
Qed.
Theorem ind_ids_read_input fuel m after cursor:
 (forall a,bytes after a=bytes m a)->indIdsReadFuel fuel after cursor=indIdsReadFuel fuel m cursor.
Proof.
 intro Bytes;revert cursor;induction fuel as[|fuel IH];intro cursor;[reflexivity|].
 cbn[indIdsReadFuel];rewrite(ind_ids_next_input m after cursor Bytes).
 destruct(indIdsNext m cursor)as[[|next|next id]|];try reflexivity;rewrite IH;reflexivity.
Qed.
End AguaLFrontInductiveIdsRead.
Print Assumptions AguaLFrontInductiveIdsRead.ind_ids_read_input.
