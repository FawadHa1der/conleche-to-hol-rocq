(** Successful original row-name dispatch supplies the actual insertion or
    recursive block-name call with the original physical field arguments. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistNames.
Definition hoistNamesBody insertName namesName:=
 Seq(Ite(Compare Ne(Ld64 67(Var 1))(Const(W 6)))
 (Seq(Call[2%nat]insertName[Ld64 67(Binary BAdd(Var 1)(Const(W 1)));Var 0])(Return[Const(W 0)]))Skip)
 (Seq(Call[2%nat]namesName[Var 0;Ld64 67(Binary BAdd(Var 1)(Const(W 2)));Ld64 67(Binary BAdd(Var 1)(Const(W 3)));Const(W 0)])(Return[Const(W 0)])).
Definition exactHoistNames insertName namesName:=FunDecl 2 3(hoistNamesBody insertName namesName).
Inductive NamesCall p insertName namesName position base m:mem->Prop:=
 |ordinary:forall fuel start returned after,
   X64Words.eqb(readWord m(tier0 67)base)(W 6)=false->heap start=m->
   invoke p(exec p fuel)insertName[readWord m(tier0 67)(add base(W 1));position]start=Ok(returned,after)->
   NamesCall p insertName namesName position base m(heap after)
 |inductive:forall fuel start returned after,
   X64Words.eqb(readWord m(tier0 67)base)(W 6)=true->heap start=m->
   invoke p(exec p fuel)namesName[position;readWord m(tier0 67)(add base(W 2));readWord m(tier0 67)(add base(W 3));W 0]start=Ok(returned,after)->
   NamesCall p insertName namesName position base m(heap after).
Local Opaque U W add readWord X64Words.eqb.
Theorem execution p fuel selfName insertName namesName position base s values final:
 lookup p selfName=Some(exactHoistNames insertName namesName)->
 invoke p(exec p fuel)selfName[position;base]s=Ok(values,final)->
 values=[W 0]/\locals final=locals s/\NamesCall p insertName namesName position base(heap s)(heap final).
Proof.
 intros Lookup Run;destruct fuel as[|fuel];[unfold invoke in Run;rewrite Lookup in Run;discriminate|].
 unfold invoke at 1 in Run;rewrite Lookup in Run.
 cbn[exactHoistNames body exec hoistNamesBody step evalC evalE evalCmp evalArgs evalBin bind locals localsInit nth heap]in Run.
 destruct(ld64(heap s)(tier0 67)base)as[tag|error]eqn:Tag;cbn[bind evalCmp]in Run;[|discriminate].
 pose proof(front_id_ld64 _ _ _ _ Tag)as TagWord.
 destruct(X64Words.eqb tag(W 6))eqn:Kind;cbn[negb step evalE evalArgs evalBin bind locals localsInit nth heap]in Run.
 - destruct(ld64(heap s)(tier0 67)(add base(W 2)))as[block|error]eqn:Block;cbn[bind]in Run;[|discriminate].
   destruct(ld64(heap s)(tier0 67)(add base(W 3)))as[count|error]eqn:Count;cbn[bind]in Run;[|discriminate].
   match type of Run with
   |context[invoke p ?interpreter namesName[position;block;count;W 0]?start]=>
     change interpreter with(exec p fuel)in Run;
     destruct(invoke p(exec p fuel)namesName[position;block;count;W 0]start)as[[returned after]|error]eqn:Call;cbn[bind]in Run;[|discriminate]
   end.
   cbn[setLocs setLoc locals heap hd tl step evalE evalArgs bind retVal Nat.eqb]in Run.
   injection Run as Values Final;subst values final;split;[reflexivity|split;[reflexivity|]].
   eapply inductive with(start:={|heap:=heap s;locals:=localsInit[position;base]|})(after:=after).
   + rewrite TagWord;exact Kind.
   + reflexivity.
   + rewrite(front_id_ld64 _ _ _ _ Block),(front_id_ld64 _ _ _ _ Count);exact Call.
 - destruct(ld64(heap s)(tier0 67)(add base(W 1)))as[name|error]eqn:Name;cbn[bind]in Run;[|discriminate].
   match type of Run with
   |context[invoke p ?interpreter insertName[name;position]?start]=>
     change interpreter with(exec p fuel)in Run;
     destruct(invoke p(exec p fuel)insertName[name;position]start)as[[returned after]|error]eqn:Call;cbn[bind]in Run;[|discriminate]
   end.
   cbn[setLocs setLoc locals heap hd tl step evalE evalArgs bind retVal Nat.eqb]in Run.
   injection Run as Values Final;subst values final;split;[reflexivity|split;[reflexivity|]].
   eapply ordinary with(start:={|heap:=heap s;locals:=localsInit[position;base]|})(after:=after).
   + rewrite TagWord;exact Kind.
   + reflexivity.
   + rewrite(front_id_ld64 _ _ _ _ Name);exact Call.
Qed.
End AguaLHoistNames.
Print Assumptions AguaLHoistNames.execution.
