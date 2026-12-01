(** Both original declaration-name branches: the direct name field for ordinary
    rows and the complete read-only name scan for tag-six inductive rows. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet AguaLDeclDeclaresRows.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet AguaLDeclDeclaresRows.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLDeclDeclares.
Definition declDeclaresBody search:=
 Seq(Assign 2(Binary BAdd(Const(W 1))(Binary BMul(Const(W 8))(Var 0))))
 (Seq(Ite(Compare Ne(Ld64 67(Var 2))(Const(W 6)))
   (Seq(Ite(Compare Eq(Ld64 67(Binary BAdd(Var 2)(Const(W 1))))(Var 1))(Return[Const(W 1)])Skip)(Return[Const(W 0)]))Skip)
 (Seq(Call[3%nat]search[Ld64 67(Binary BAdd(Var 2)(Const(W 2)));Ld64 67(Binary BAdd(Var 2)(Const(W 3)));Var 1;Const(W 0)])(Return[Var 3]))).
Definition exactDeclDeclares search:=FunDecl 2 4(declDeclaresBody search).
Definition declDeclares m index key:=
 let base:=add(W 1)(mul(W 8)index)in
 if X64Words.eqb(readWord m(tier0 67)base)(W 6)then
   declDeclaresRows(Z.to_nat(U(readWord m(tier0 67)(add base(W 3)))))m(readWord m(tier0 67)(add base(W 2)))key(W 0)
 else X64Words.eqb(readWord m(tier0 67)(add base(W 1)))key.
Local Opaque U W add mul readWord.
Theorem decl_declares_execution p fuel name search index key s values final:
 lookup p name=Some(exactDeclDeclares search)->lookup p search=Some(exactDeclDeclaresRows search)->
 invoke p(exec p fuel)name[index;key]s=Ok(values,final)->
 values=[boolWord(declDeclares(heap s)index key)]/\final=s.
Proof.
 intros Lookup Search Run;destruct fuel as[|fuel].
 - unfold invoke in Run;rewrite Lookup in Run;discriminate.
 - unfold invoke at 1 in Run;rewrite Lookup in Run.
   cbn[exactDeclDeclares body exec declDeclaresBody step evalC evalE evalCmp evalArgs evalBin bind heap setLoc locals localsInit nth Nat.eqb]in Run.
   set(base:=add(W 1)(mul(W 8)index))in *.
   destruct(ld64(heap s)(tier0 67)base)as[tag|error]eqn:TagRead;cbn[bind evalCmp]in Run;[|discriminate].
   pose proof(front_id_ld64 _ _ _ _ TagRead)as TagMeaning.
   destruct(X64Words.eqb tag(W 6))eqn:Tag;cbn[negb step evalE evalArgs evalBin bind heap setLoc locals localsInit nth Nat.eqb]in Run.
   + destruct(ld64(heap s)(tier0 67)(add base(W 2)))as[pointers|error]eqn:PointersRead;cbn[bind]in Run;[|discriminate].
     destruct(ld64(heap s)(tier0 67)(add base(W 3)))as[count|error]eqn:CountRead;cbn[bind]in Run;[|discriminate].
     pose proof(front_id_ld64 _ _ _ _ PointersRead)as Pointers;pose proof(front_id_ld64 _ _ _ _ CountRead)as Count.
     match type of Run with
     |context[invoke ?program ?interpreter search [pointers;count;key;W 0]?start]=>
       change interpreter with(exec p fuel)in Run;
       destruct(invoke p(exec p fuel)search[pointers;count;key;W 0]start)as[[returned after]|error]eqn:Call;cbn[bind]in Run;[|discriminate];
       destruct(decl_declares_rows_execution p fuel search pointers count key(W 0)start returned after Search Call)as[Returned After];subst after;rewrite Returned in Run
     end.
     cbn[setLocs setLoc locals heap hd tl step evalE evalArgs bind retVal Nat.eqb]in Run.
     injection Run as Values Final;subst values final;unfold declDeclares;fold base;rewrite TagMeaning,Tag,Pointers,Count.
     change(U(W 0))with 0;rewrite Z.sub_0_r;split;[reflexivity|destruct s;reflexivity].
   + destruct(ld64(heap s)(tier0 67)(add base(W 1)))as[value|error]eqn:NameRead;cbn[bind evalCmp]in Run;[|discriminate].
     pose proof(front_id_ld64 _ _ _ _ NameRead)as Name.
     destruct(X64Words.eqb value key)eqn:Match;cbn[step evalE evalArgs bind retVal heap]in Run;
       injection Run as Values Final;subst values final;unfold declDeclares;fold base;rewrite TagMeaning,Tag,Name,Match.
     all:split;[reflexivity|destruct s;reflexivity].
Qed.
End AguaLDeclDeclares.
Print Assumptions AguaLDeclDeclares.decl_declares_execution.
