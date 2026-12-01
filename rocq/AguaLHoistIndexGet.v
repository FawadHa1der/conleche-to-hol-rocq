(** Original hoist_ix recovers the complete optional source-position map
    through the real name memo lookup and the actual payload load. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet
 AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLArenaMemoFindCode AguaLArenaMemoFindFunction AguaLHoistMemoRelation AguaLHoistMemoDecision.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet
 AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLArenaMemoFindCode AguaLArenaMemoFindFunction AguaLHoistMemoRelation AguaLHoistMemoDecision.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistIndexGet.
Definition hoistIxBody array findName:=
 Seq(Call[1%nat;2%nat;3%nat]findName[Var 0;Const(W 0)])
 (Seq(Ite(Compare Eq(Var 1)(Const(W 0)))(Return[Const(W 0)])Skip)
 (Return[Ld64 array(Binary BAdd(Binary BMul(Var 2)(Const(W 4)))(Const(W 3)))])).
Definition exactHoistIx array findName:=FunDecl 1 4(hoistIxBody array findName).
Definition indexResult(table:word->option word)key:=match table key with None=>W 0|Some value=>value end.
Local Opaque U W add mul eqb.
Theorem body p fuel schema findName s r final table:
 lookup p findName=Some(exactMemoFind schema)->HoistSparseRelation schema(heap s)table->locals s 0<>tombstone->
 step p(exec p fuel)(hoistIxBody(memoArray schema)findName)s=Ok(r,final)->
 heap final=heap s/\r=Returned[indexResult table(locals s 0)].
Proof.
 intros Lookup Relation Allowed Run;unfold hoistIxBody in Run;cbn[step evalArgs evalE bind]in Run.
 destruct(invoke p(exec p fuel)findName[locals s 0;W 0]s)as[[found after]|error]eqn:Find;cbn[bind]in Run;[|discriminate].
 destruct(memo_find_invoke p findName schema fuel s(locals s 0)(W 0)found after Lookup Find)as[Model[State Nonempty]];subst after.
 assert(Full:memoFindModel schema(heap s)(locals s 0)(W 0)<>[])by(rewrite <-Model;exact Nonempty).
 destruct(decision schema(heap s)table(locals s 0)Relation Allowed Full)as[slot[steps[[Miss Missing]|[Hit[value[Found ReadValue]]]]]].
 - rewrite Model,Miss in Run;cbn[setLocs setLoc locals Nat.eqb hd tl evalC evalE evalCmp bind]in Run.
   rewrite X64Words.eqb_refl in Run;cbn[step evalE evalArgs bind heap]in Run;injection Run as Signal Output;subst r final.
   split;[reflexivity|unfold indexResult;rewrite Missing;reflexivity].
 - rewrite Model,Hit in Run;cbn[setLocs setLoc locals Nat.eqb hd tl evalC evalE evalCmp bind]in Run.
   change(eqb(W 1)(W 0))with false in Run;cbn[step evalE evalArgs evalBin bind heap setLoc setLocs locals Nat.eqb hd tl]in Run.
   destruct(ld64(heap s)(tier0(memoArray schema))(add(mul slot(W 4))(W 3)))as[value'|error]eqn:Read;cbn[bind]in Run;[|discriminate].
   injection Run as Signal Output;subst r final;split;[reflexivity|].
   unfold indexResult;rewrite Found;unfold memoValue in ReadValue;rewrite(front_id_ld64 _ _ _ _ Read)in ReadValue;subst value';reflexivity.
Qed.
Theorem execution p fuel name schema findName s key values final table:
 lookup p name=Some(exactHoistIx(memoArray schema)findName)->lookup p findName=Some(exactMemoFind schema)->
 HoistSparseRelation schema(heap s)table->key<>tombstone->
 invoke p(exec p fuel)name[key]s=Ok(values,final)->values=[indexResult table key]/\final=s.
Proof.
 intros Lookup Find Relation Allowed Run;apply invoke_body with(fd:=exactHoistIx(memoArray schema)findName)in Run;[|exact Lookup].
 destruct Run as[r[last[Body[Values Output]]]];destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)(hoistIxBody(memoArray schema)findName)(State(heap s)(localsInit[key]))=Ok(r,last))in Body.
 destruct(body p fuel schema findName(State(heap s)(localsInit[key]))r last table Find Relation Allowed Body)as[Memory Signal].
 subst r;split;[exact Values|rewrite Memory in Output;destruct s;exact Output].
Qed.
End AguaLHoistIndexGet.
Print Assumptions AguaLHoistIndexGet.execution.
