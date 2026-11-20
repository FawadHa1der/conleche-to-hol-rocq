(** Input-only observations of original ls_put, retaining each decimal ID
    and its physically resolved level handle. Missing IDs still fail. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLFrontIdLookup AguaLFrontIdLookupFrame
 AguaLFrontTableFrame AguaLFrontAllTableFrame AguaLFrontStringIdFrame AguaLFrontStringWriteFrame
 AguaLFrontNumEndCode AguaLFrontReadNatValue AguaLFrontNumericInputFrame AguaLFrontUniversePutModel.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLFrontIdLookup AguaLFrontIdLookupFrame
 AguaLFrontTableFrame AguaLFrontAllTableFrame AguaLFrontStringIdFrame AguaLFrontStringWriteFrame
 AguaLFrontNumEndCode AguaLFrontReadNatValue AguaLFrontNumericInputFrame AguaLFrontUniversePutModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUniverseReadModel.
Inductive universeReadTransition:=UniverseReadDone|UniverseReadSkip:word->universeReadTransition
 |UniverseReadEmit:word->word->word->universeReadTransition.
Definition universeReadNext m cursor:=
 if U(len8 m 243)<=?U cursor then Some UniverseReadDone else
 let c:=W(UB(getD(B 0)(bytes m 243)(U cursor)))in
 if eqb c(W 93)then Some UniverseReadDone else
 if (U(W 48)<=?U c)&&(U c<=?U(W 57))then
 let ending:=numEndValue m cursor in
 if U ending<=?U cursor then Some UniverseReadDone else
 let id:=readNatValue m cursor ending in
 if eqb id(W 18446744073709551615)then None else
 match frontIdLookup 65(W 71)(MemoSchema 73(W 66))m id with
 |None=>None|Some value=>Some(UniverseReadEmit ending id value)end
 else Some(UniverseReadSkip(add cursor(W 1))).
Fixpoint universeReadFuel fuel m cursor:=match fuel with
 |O=>None|Datatypes.S fuel=>match universeReadNext m cursor with
 |None=>None|Some UniverseReadDone=>Some[]
 |Some(UniverseReadSkip cursor)=>universeReadFuel fuel m cursor
 |Some(UniverseReadEmit cursor id value)=>match universeReadFuel fuel m cursor with
 |None=>None|Some values=>Some((id,value)::values)end end end.
Definition universePutFromRead m top tier index count next:=match next with
 |None=>None|Some UniverseReadDone=>universePutFinishModel m top count
 |Some(UniverseReadSkip cursor)=>Some(UniversePutMore cursor count m)
 |Some(UniverseReadEmit cursor id value)=>universePutAppendModel m tier index cursor count value end.
Theorem universe_put_read_step m top tier index cursor count:
 universePutNext m top tier index cursor count=universePutFromRead m top tier index count(universeReadNext m cursor).
Proof.
 unfold universePutNext,universePutNumberModel,universeReadNext,universePutFromRead.
 repeat match goal with
 | |-context[if ?b then _ else _]=>destruct b
 | |-context[match ?o with Some _=>_ |None=>_ end]=>destruct o
 end;reflexivity.
Qed.
Theorem universe_read_next_frame m after cursor:StringWriteFrame m after->universeReadNext after cursor=universeReadNext m cursor.
Proof.
 intro Frame;unfold universeReadNext.
 rewrite(num_end_input_frame m after cursor),(read_nat_value_input_frame m after cursor)by apply(string_frame_bytes _ _ Frame).
 rewrite(front_id_lookup_frame _ _ _ m after)by exact(proj2(string_front_tables_frame m after Frame)).
 unfold len8;rewrite(string_frame_bytes _ _ Frame);reflexivity.
Qed.
Theorem universe_read_fuel_frame fuel m after cursor:
 StringWriteFrame m after->universeReadFuel fuel after cursor=universeReadFuel fuel m cursor.
Proof.
 intro Frame;revert cursor;induction fuel as[|fuel IH];intro cursor;[reflexivity|].
 cbn[universeReadFuel];rewrite(universe_read_next_frame m after cursor Frame).
 destruct(universeReadNext m cursor)as[[|next|next id value]|];try reflexivity;rewrite IH;reflexivity.
Qed.
End AguaLFrontUniverseReadModel.
Print Assumptions AguaLFrontUniverseReadModel.universe_put_read_step.
Print Assumptions AguaLFrontUniverseReadModel.universe_read_fuel_frame.
