(** Input-only observations of original lp_put, retaining each decimal ID
    and its physically resolved name handle. Missing IDs still fail. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLFrontIdLookup AguaLFrontIdLookupFrame
 AguaLFrontTableFrame AguaLFrontDeclMemoryFrame AguaLFrontParamPutFrame
 AguaLFrontNumEndCode AguaLFrontReadNatValue AguaLFrontNumericInputFrame AguaLFrontParamPutModel.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLFrontIdLookup AguaLFrontIdLookupFrame
 AguaLFrontTableFrame AguaLFrontDeclMemoryFrame AguaLFrontParamPutFrame
 AguaLFrontNumEndCode AguaLFrontReadNatValue AguaLFrontNumericInputFrame AguaLFrontParamPutModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontParamReadModel.
Inductive paramReadTransition:=ParamReadDone|ParamReadSkip:word->paramReadTransition
 |ParamReadEmit:word->word->word->paramReadTransition.
Definition paramReadNext m cursor:=
 if U(len8 m 243)<=?U cursor then Some ParamReadDone else
 let c:=W(UB(getD(B 0)(bytes m 243)(U cursor)))in
 if eqb c(W 93)then Some ParamReadDone else
 if (U(W 48)<=?U c)&&(U c<=?U(W 57))then
 let ending:=numEndValue m cursor in
 if U ending<=?U cursor then Some ParamReadDone else
 let id:=readNatValue m cursor ending in
 if eqb id(W 18446744073709551615)then None else
 match frontIdLookup 64(W 70)(MemoSchema 72(W 64))m id with
 |None=>None|Some value=>Some(ParamReadEmit ending id value)end
 else Some(ParamReadSkip(add cursor(W 1))).
Fixpoint paramReadFuel fuel m cursor:=match fuel with
 |O=>None|Datatypes.S fuel=>match paramReadNext m cursor with
 |None=>None|Some ParamReadDone=>Some[]
 |Some(ParamReadSkip cursor)=>paramReadFuel fuel m cursor
 |Some(ParamReadEmit cursor id value)=>match paramReadFuel fuel m cursor with
 |None=>None|Some values=>Some((id,value)::values)end end end.
Definition paramPutFromRead m base count next:=match next with
 |None=>None|Some ParamReadDone=>paramPutFinishModel m base count
 |Some(ParamReadSkip cursor)=>Some(ParamPutMore cursor count m)
 |Some(ParamReadEmit cursor id value)=>paramPutAppendModel m base cursor count value end.
Theorem param_put_read_step m base cursor count:
 paramPutNext m base cursor count=paramPutFromRead m base count(paramReadNext m cursor).
Proof.
 unfold paramPutNext,paramPutNumberModel,paramReadNext,paramPutFromRead.
 repeat match goal with
 | |-context[if ?b then _ else _]=>destruct b
 | |-context[match ?o with Some _=>_ |None=>_ end]=>destruct o
 end;reflexivity.
Qed.
Theorem param_read_next_frame m after cursor:ParamWriteFrame m after->paramReadNext after cursor=paramReadNext m cursor.
Proof.
 intro Frame;unfold paramReadNext.
 rewrite(num_end_input_frame m after cursor),(read_nat_value_input_frame m after cursor)by apply(param_bytes _ _ Frame).
 rewrite(front_id_lookup_frame _ _ _ m after)by (apply decl_table_frame;try exact(param_decl_frame _ _ Frame);unfold DeclStorageArray;simpl;intuition discriminate).
 unfold len8;rewrite(param_bytes _ _ Frame);reflexivity.
Qed.
Theorem param_read_fuel_frame fuel m after cursor:
 ParamWriteFrame m after->paramReadFuel fuel after cursor=paramReadFuel fuel m cursor.
Proof.
 intro Frame;revert cursor;induction fuel as[|fuel IH];intro cursor;[reflexivity|].
 cbn[paramReadFuel];rewrite(param_read_next_frame m after cursor Frame).
 destruct(paramReadNext m cursor)as[[|next|next id value]|];try reflexivity;rewrite IH;reflexivity.
Qed.
End AguaLFrontParamReadModel.
Print Assumptions AguaLFrontParamReadModel.param_put_read_step.
Print Assumptions AguaLFrontParamReadModel.param_read_fuel_frame.
