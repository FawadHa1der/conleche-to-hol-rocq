(** Original hoist_ins inserts the encoded position only for an absent
    name, preserving the first binding and all frontend source resources. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
 AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLArenaMemoFindCode AguaLArenaMemoFindFunction
 AguaLArenaMemoPutCode AguaLArenaMemoGrowCode AguaLFrontTableOverwrite
 AguaLHoistMemoRelation AguaLHoistMemoDecision AguaLHoistMemoPutInvoke AguaLHoistFrame AguaLHoistMemoFrame.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
 AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLArenaMemoFindCode AguaLArenaMemoFindFunction
 AguaLArenaMemoPutCode AguaLArenaMemoGrowCode AguaLFrontTableOverwrite
 AguaLHoistMemoRelation AguaLHoistMemoDecision AguaLHoistMemoPutInvoke AguaLHoistFrame AguaLHoistMemoFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistIndexInsert.
Definition hoistInsBody findName putName:=
 Seq(Call[2%nat;3%nat;4%nat]findName[Var 0;Const(W 0)])
 (Seq(Ite(Compare Eq(Var 2)(Const(W 0)))
 (Call[5%nat]putName[Var 0;Const(W 0);Binary BAdd(Var 1)(Const(W 1));Var 2;Var 3])Skip)(Return[Const(W 0)])).
Definition exactHoistIns findName putName:=FunDecl 2 6(hoistInsBody findName putName).
Definition insertFirst(table:word->option word)key value:=match table key with None=>bindFront table key value|Some _=>table end.
Local Opaque U W add mul eqb.
Theorem body p fuel schema findName putName s r final table:
 lookup p findName=Some(exactMemoFind schema)->lookup p putName=Some(exactMemoPut schema(memoGrowBlock schema))->
 (75<=memoArray schema)%nat->73<=U(add(memoControl schema)(W 1))->memoArray schema<>1%nat->
 HoistSparseRelation schema(heap s)table->locals s 0<>tombstone->
 step p(exec p fuel)(hoistInsBody findName putName)s=Ok(r,final)->
 r=Returned[W 0]/\HoistSparseRelation schema(heap final)(insertFirst table(locals s 0)(add(locals s 1)(W 1)))/\HoistFrame(heap s)(heap final).
Proof.
 intros FindLookup PutLookup Array Control Other Relation Allowed Run;unfold hoistInsBody in Run;cbn[step evalArgs evalE bind]in Run.
 destruct(invoke p(exec p fuel)findName[locals s 0;W 0]s)as[[found after]|error]eqn:Find;cbn[bind]in Run;[|discriminate].
 destruct(memo_find_invoke p findName schema fuel s(locals s 0)(W 0)found after FindLookup Find)as[Model[State Nonempty]];subst after.
 assert(Full:memoFindModel schema(heap s)(locals s 0)(W 0)<>[])by(rewrite <-Model;exact Nonempty).
 destruct(decision schema(heap s)table(locals s 0)Relation Allowed Full)as[slot[steps[[Miss Missing]|[Hit[value[Found ReadValue]]]]]].
 - rewrite Model,Miss in Run;cbn[setLocs setLoc locals Nat.eqb hd tl evalC evalE evalCmp bind]in Run.
   rewrite X64Words.eqb_refl in Run;cbn[step evalE evalArgs evalBin bind heap setLoc setLocs locals Nat.eqb hd tl]in Run.
   match type of Run with
   |context[invoke p(exec p fuel)putName ?args ?start]=>
     destruct(invoke p(exec p fuel)putName args start)as[[returned inserted]|error]eqn:Put;cbn[bind]in Run;[|discriminate];
     destruct(hoist_memo_put_fresh_invoke p fuel putName schema start(locals s 0)(add(locals s 1)(W 1))slot steps returned inserted table
       PutLookup Other Relation Allowed(proj2(U_range(add(locals s 1)(W 1))))Miss Put)
     as[Values[Locals[Result[before[newslot[count[Memory Transition]]]]]]]
   end.
   subst returned;cbn[step evalArgs evalE bind heap]in Run;injection Run as Signal Output;subst r final.
   split;[reflexivity|split].
   + unfold insertFirst;rewrite Missing;exact Result.
   + cbn[heap setLocs setLoc];rewrite Memory;eapply(AguaLHoistFrame.trans(heap s)before).
     * destruct Transition as[Same|[moved Growth]];[subst before;apply AguaLHoistFrame.refl|].
       eapply(AguaLHoistMemoFrame.grow schema);[exact Array|exact Control|exact Growth].
     * apply AguaLHoistMemoFrame.fresh;assumption.
 - rewrite Model,Hit in Run;cbn[setLocs setLoc locals Nat.eqb hd tl evalC evalE evalCmp bind]in Run.
   change(eqb(W 1)(W 0))with false in Run;cbn[step evalE evalArgs bind heap]in Run;injection Run as Signal Output;subst r final.
   split;[reflexivity|split;[unfold insertFirst;rewrite Found;exact Relation|apply AguaLHoistFrame.refl]].
Qed.
Theorem execution p fuel name schema findName putName s key position values final table:
 lookup p name=Some(exactHoistIns findName putName)->lookup p findName=Some(exactMemoFind schema)->
 lookup p putName=Some(exactMemoPut schema(memoGrowBlock schema))->
 (75<=memoArray schema)%nat->73<=U(add(memoControl schema)(W 1))->memoArray schema<>1%nat->
 HoistSparseRelation schema(heap s)table->key<>tombstone->
 invoke p(exec p fuel)name[key;position]s=Ok(values,final)->
 values=[W 0]/\locals final=locals s/\HoistSparseRelation schema(heap final)(insertFirst table key(add position(W 1)))/\HoistFrame(heap s)(heap final).
Proof.
 intros Lookup Find Put Array Control Other Relation Allowed Run;apply invoke_body with(fd:=exactHoistIns findName putName)in Run;[|exact Lookup].
 destruct Run as[r[last[Body[Values Output]]]];destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)(hoistInsBody findName putName)(State(heap s)(localsInit[key;position]))=Ok(r,last))in Body.
 destruct(body p fuel schema findName putName(State(heap s)(localsInit[key;position]))r last table Find Put Array Control Other Relation Allowed Body)
 as[Signal[Result Frame]];subst r final;split;[exact Values|split;[reflexivity|exact(conj Result Frame)]].
Qed.
End AguaLHoistIndexInsert.
Print Assumptions AguaLHoistIndexInsert.execution.
