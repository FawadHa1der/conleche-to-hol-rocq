(** The complete original dependency-note primitive derives its target
    mark and stack push from the actual memo lookup and physical zero cell. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet
 AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLArenaMemoFindCode AguaLHoistMemoRelation AguaLHoistIndexGet.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet
 AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLArenaMemoFindCode AguaLHoistMemoRelation AguaLHoistIndexGet.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistNote.
Definition targetAddress target found:=sub(add target found)(W 1).
Definition noteGuard m index current target found:=
 negb(eqb found(W 0))&&(U(add index(W 1))<?U found)&&
 negb(eqb found(add current(W 1)))&&eqb(readWord m(tier0 200)(targetAddress target found))(W 0).
Definition noteMemory m index current target stack count found:=
 if noteGuard m index current target found then
 set64(set64 m(tier0 200)(targetAddress target found)(add index(W 1)))(tier0 200)(add stack count)(sub found(W 1))else m.
Definition noteCount m index current target count found:=if noteGuard m index current target found then add count(W 1)else count.
Definition hoistNoteBody indexName:=
 Seq(Call[6%nat]indexName[Var 0])
 (Seq(Ite(CAnd(Compare Ne(Var 6)(Const(W 0)))
   (CAnd(Compare Ult(Binary BAdd(Var 1)(Const(W 1)))(Var 6))
   (CAnd(Compare Ne(Var 6)(Binary BAdd(Var 2)(Const(W 1))))
   (Compare Eq(Ld64 200(Binary BSub(Binary BAdd(Var 3)(Var 6))(Const(W 1))))(Const(W 0))))))
 (Seq(St64 200(Binary BSub(Binary BAdd(Var 3)(Var 6))(Const(W 1)))(Binary BAdd(Var 1)(Const(W 1))))
 (Seq(St64 200(Binary BAdd(Var 4)(Var 5))(Binary BSub(Var 6)(Const(W 1))))(Return[Binary BAdd(Var 5)(Const(W 1))])))Skip)
 (Return[Var 5])).
Definition exactHoistNote indexName:=FunDecl 6 7(hoistNoteBody indexName).
Local Opaque U W add sub set64 readWord eqb.
Theorem body p fuel schema indexName findName s r final table:
 lookup p indexName=Some(exactHoistIx(memoArray schema)findName)->lookup p findName=Some(exactMemoFind schema)->
 HoistSparseRelation schema(heap s)table->locals s 0<>tombstone->
 step p(exec p fuel)(hoistNoteBody indexName)s=Ok(r,final)->
 heap final=noteMemory(heap s)(locals s 1)(locals s 2)(locals s 3)(locals s 4)(locals s 5)(indexResult table(locals s 0))/\
 r=Returned[noteCount(heap s)(locals s 1)(locals s 2)(locals s 3)(locals s 5)(indexResult table(locals s 0))].
Proof.
 intros Lookup Find Relation Allowed Run;unfold hoistNoteBody in Run;cbn[step evalArgs evalE bind]in Run.
 destruct(invoke p(exec p fuel)indexName[locals s 0]s)as[[found after]|error]eqn:Index;cbn[bind]in Run;[|discriminate].
 destruct(AguaLHoistIndexGet.execution p fuel indexName schema findName s(locals s 0)found after table Lookup Find Relation Allowed Index)as[Values After];subst found after.
 cbn[setLocs setLoc locals hd tl Nat.eqb evalC evalE evalBin evalCmp bind heap]in Run.
 unfold noteMemory,noteCount,noteGuard,targetAddress.
 destruct(eqb(indexResult table(locals s 0))(W 0))eqn:Zero;cbn[negb andb step evalE evalArgs bind heap locals setLoc]in Run|-*.
 - injection Run as Signal Memory;subst r final;split;reflexivity.
 - destruct(U(add(locals s 1)(W 1))<?U(indexResult table(locals s 0)))eqn:Later;cbn[negb andb step evalE evalArgs bind heap locals setLoc]in Run|-*.
   2:{ injection Run as Signal Memory;subst r final;split;reflexivity. }
   destruct(eqb(indexResult table(locals s 0))(add(locals s 2)(W 1)))eqn:Current;cbn[negb andb step evalE evalArgs bind heap locals setLoc]in Run|-*.
   + injection Run as Signal Memory;subst r final;split;reflexivity.
   + destruct(ld64(heap s)(tier0 200)(sub(add(locals s 3)(indexResult table(locals s 0)))(W 1)))as[old|error]eqn:Read;cbn[bind]in Run;[|discriminate].
     rewrite(front_id_ld64 _ _ _ _ Read);destruct(eqb old(W 0))eqn:Empty;cbn[andb step evalE evalArgs evalBin bind heap locals setLoc]in Run|-*.
     2:{ injection Run as Signal Memory;subst r final;split;reflexivity. }
     destruct(bound(sub(add(locals s 3)(indexResult table(locals s 0)))(W 1))(words(heap s)(tier0 200)))eqn:TargetRoom;cbn[bind]in Run;[|discriminate].
     cbn[step evalE evalArgs evalBin bind heap locals setHeap setLoc Nat.eqb]in Run.
     match type of Run with
     |context[bound(add(locals s 4)(locals s 5))?cells]=>destruct(bound(add(locals s 4)(locals s 5))cells)eqn:StackRoom;cbn[bind]in Run;[|discriminate]
     end.
     cbn[step evalE evalArgs evalBin bind heap locals setHeap setLoc Nat.eqb]in Run.
     injection Run as Signal Memory;subst r final;split;reflexivity.
Qed.
Theorem execution p fuel name schema indexName findName s key index current target stack count values final table:
 lookup p name=Some(exactHoistNote indexName)->lookup p indexName=Some(exactHoistIx(memoArray schema)findName)->lookup p findName=Some(exactMemoFind schema)->
 HoistSparseRelation schema(heap s)table->key<>tombstone->
 invoke p(exec p fuel)name[key;index;current;target;stack;count]s=Ok(values,final)->
 values=[noteCount(heap s)index current target count(indexResult table key)]/\
 final=State(noteMemory(heap s)index current target stack count(indexResult table key))(locals s).
Proof.
 intros Lookup Index Find Relation Allowed Run;apply invoke_body with(fd:=exactHoistNote indexName)in Run;[|exact Lookup].
 destruct Run as[r[last[Body[Values Output]]]];destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)(hoistNoteBody indexName)(State(heap s)(localsInit[key;index;current;target;stack;count]))=Ok(r,last))in Body.
 destruct(body p fuel schema indexName findName(State(heap s)(localsInit[key;index;current;target;stack;count]))r last table Index Find Relation Allowed Body)as[Memory Signal].
 subst r;split;[exact Values|rewrite Memory in Output;exact Output].
Qed.
End AguaLHoistNote.
Print Assumptions AguaLHoistNote.execution.
