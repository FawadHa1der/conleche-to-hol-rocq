(** The complete original walk prefix derives either the visited hit or
    the exact fresh memo insertion followed by its actual remaining body. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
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
Module AguaLHoistWalkPrefix.
Definition walkPrefix findName putName tail:=
 Seq(Ite(Compare Eq(Var 6)(Const(W 0)))(Stop(Const(W 0)))Skip)
 (Seq(Call[7%nat;8%nat;9%nat]findName[Var 0;Const(W 0)])
 (Seq(Ite(Compare Ne(Var 7)(Const(W 0)))(Return[Var 5])Skip)
 (Seq(Call[10%nat]putName[Var 0;Const(W 0);Const(W 1);Var 7;Var 8])tail))).
Definition exactHoistWalk findName putName tail:=FunDecl 7 15(walkPrefix findName putName tail).
Local Opaque U W add mul eqb.
Theorem body p fuel schema findName putName tail s r final table:
 lookup p findName=Some(exactMemoFind schema)->lookup p putName=Some(exactMemoPut schema(memoGrowBlock schema))->
 (75<=memoArray schema)%nat->73<=U(add(memoControl schema)(W 1))->memoArray schema<>1%nat->
 HoistSparseRelation schema(heap s)table->locals s 0<>tombstone->
 step p(exec p fuel)(walkPrefix findName putName tail)s=Ok(r,final)->
 locals s 6<>W 0/\
 ((exists value,table(locals s 0)=Some value/\r=Returned[locals s 5]/\heap final=heap s)\/
 (table(locals s 0)=None/\exists next,
 HoistSparseRelation schema(heap next)(bindFront table(locals s 0)(W 1))/\HoistFrame(heap s)(heap next)/\
 (forall i,(i<7)%nat->locals next i=locals s i)/\step p(exec p fuel)tail next=Ok(r,final)/\
 (exists args start inserted,heap start=heap s/\invoke p(exec p fuel)putName args start=Ok([W 0],inserted)/\next=setLoc inserted 10(W 0)))).
Proof.
 intros FindLookup PutLookup Array Control Other Relation Allowed Run;unfold walkPrefix in Run.
 cbn[step evalC evalE evalCmp bind]in Run;destruct(eqb(locals s 6)(W 0))eqn:Fuel;cbn[step evalArgs evalE bind]in Run;[discriminate|].
 apply X64Words.eqb_false in Fuel;split;[exact Fuel|].
 destruct(invoke p(exec p fuel)findName[locals s 0;W 0]s)as[[found after]|error]eqn:Find;cbn[bind]in Run;[|discriminate].
 destruct(memo_find_invoke p findName schema fuel s(locals s 0)(W 0)found after FindLookup Find)as[Model[State Nonempty]];subst after.
 assert(Full:memoFindModel schema(heap s)(locals s 0)(W 0)<>[])by(rewrite <-Model;exact Nonempty).
 destruct(decision schema(heap s)table(locals s 0)Relation Allowed Full)as[slot[steps[[Miss Missing]|[Hit[value[Found ReadValue]]]]]].
 - rewrite Model,Miss in Run;cbn[setLocs setLoc locals Nat.eqb hd tl evalC evalE evalCmp bind]in Run.
   rewrite X64Words.eqb_refl in Run;cbn[negb step evalE evalArgs evalBin bind heap setLoc setLocs locals Nat.eqb hd tl]in Run.
   match type of Run with
   |context[invoke p(exec p fuel)putName ?args ?start]=>
     destruct(invoke p(exec p fuel)putName args start)as[[returned inserted]|error]eqn:Put;cbn[bind]in Run;[|discriminate];
     destruct(hoist_memo_put_fresh_invoke p fuel putName schema start(locals s 0)(W 1)slot steps returned inserted table
       PutLookup Other Relation Allowed(proj2(U_range(W 1)))Miss Put)
     as[Values[Locals[Result[before[newslot[count[Memory Transition]]]]]]]
   end.
   subst returned;cbn[setLocs hd tl]in Run;right;split;[exact Missing|exists(setLoc inserted 10(W 0));split;[exact Result|split]].
   + cbn[heap setLoc];rewrite Memory;eapply(AguaLHoistFrame.trans(heap s)before).
     * destruct Transition as[Same|[moved Growth]];[subst before;apply AguaLHoistFrame.refl|].
       eapply(AguaLHoistMemoFrame.grow schema);[exact Array|exact Control|exact Growth].
     * apply AguaLHoistMemoFrame.fresh;assumption.
   + split.
     * intros i Low;cbn[setLoc locals];rewrite Locals;cbn[setLocs setLoc locals hd tl].
       assert(A:(i=?10)%nat=false)by(apply Nat.eqb_neq;lia).
       assert(B:(i=?9)%nat=false)by(apply Nat.eqb_neq;lia).
       assert(C:(i=?8)%nat=false)by(apply Nat.eqb_neq;lia).
       assert(D:(i=?7)%nat=false)by(apply Nat.eqb_neq;lia).
       rewrite A,B,C,D;reflexivity.
     * split;[exact Run|].
       match type of Put with
       |invoke p(exec p fuel)putName ?args ?start=Ok([W 0],inserted)=>exists args,start,inserted;split;[reflexivity|exact(conj Put eq_refl)]
       end.
 - rewrite Model,Hit in Run;cbn[setLocs setLoc locals Nat.eqb hd tl evalC evalE evalCmp bind]in Run.
   change(eqb(W 1)(W 0))with false in Run;cbn[negb step evalE evalArgs bind heap]in Run;injection Run as Signal Output;subst r final.
   left;exists value;exact(conj Found(conj eq_refl eq_refl)).
Qed.
Theorem execution p fuel name schema findName putName tail s key index current target stack count limit values final table:
 lookup p name=Some(exactHoistWalk findName putName tail)->lookup p findName=Some(exactMemoFind schema)->
 lookup p putName=Some(exactMemoPut schema(memoGrowBlock schema))->
 (75<=memoArray schema)%nat->73<=U(add(memoControl schema)(W 1))->memoArray schema<>1%nat->
 HoistSparseRelation schema(heap s)table->key<>tombstone->
 invoke p(exec p fuel)name[key;index;current;target;stack;count;limit]s=Ok(values,final)->
 limit<>W 0/\
 ((exists value,table key=Some value/\values=[count]/\final=s)\/
 (table key=None/\exists next signal last,
 HoistSparseRelation schema(heap next)(bindFront table key(W 1))/\HoistFrame(heap s)(heap next)/\
 (forall i,(i<7)%nat->locals next i=localsInit[key;index;current;target;stack;count;limit]i)/\
 step p(exec p(Nat.pred fuel))tail next=Ok(signal,last)/\values=retVal signal/\final=State(heap last)(locals s)/\
 (exists args start inserted,heap start=heap s/\invoke p(exec p(Nat.pred fuel))putName args start=Ok([W 0],inserted)/\next=setLoc inserted 10(W 0)))).
Proof.
 intros Lookup Find Put Array Control Other Relation Allowed Run;apply invoke_body with(fd:=exactHoistWalk findName putName tail)in Run;[|exact Lookup].
 destruct Run as[r[last[Body[Values Output]]]];destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)(walkPrefix findName putName tail)(State(heap s)(localsInit[key;index;current;target;stack;count;limit]))=Ok(r,last))in Body.
 destruct(body p fuel schema findName putName tail(State(heap s)(localsInit[key;index;current;target;stack;count;limit]))r last table
 Find Put Array Control Other Relation Allowed Body)as[Limit Cases].
 split;[exact Limit|];destruct Cases as[Hit|Fresh].
 - destruct Hit as[value[Found[Signal Memory]]];left;exists value;split;[exact Found|split].
   + subst r;exact Values.
   + rewrite Memory in Output;destruct s;exact Output.
 - destruct Fresh as[Missing[next[Result[Frame[Locals[Tail PutRun]]]]]];right;split;[exact Missing|exists next,r,last].
   exact(conj Result(conj Frame(conj Locals(conj Tail(conj Values(conj Output PutRun)))))).
Qed.
End AguaLHoistWalkPrefix.
Print Assumptions AguaLHoistWalkPrefix.execution.
