(** Exact declaration key reads.  The only effectful case is an empty
    inductive vector, whose literal anonymous-name call is exposed explicitly. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLDeclKey.
Definition declKeyBody anon:=
 Seq(Assign 1(Binary BAdd(Const(W 1))(Binary BMul(Const(W 8))(Var 0))))
 (Seq(Ite(Compare Ne(Ld64 67(Var 1))(Const(W 6)))(Return[Ld64 67(Binary BAdd(Var 1)(Const(W 1)))])Skip)
 (Seq(Ite(Compare Ne(Ld64 67(Binary BAdd(Var 1)(Const(W 3))))(Const(W 0)))
   (Return[Ld64 68(Binary BAdd(Ld64 68(Ld64 67(Binary BAdd(Var 1)(Const(W 2)))))(Const(W 1)))])Skip)
 (Seq(Call[2%nat]anon[])(Return[Var 2])))).
Definition exactDeclKey anon:=FunDecl 1 3(declKeyBody anon).
Definition declKeyRead m index:=let base:=add(W 1)(mul(W 8)index)in
 if X64Words.eqb(readWord m(tier0 67)base)(W 6)then
   if X64Words.eqb(readWord m(tier0 67)(add base(W 3)))(W 0)then None
   else Some(readWord m(tier0 68)(add(readWord m(tier0 68)(readWord m(tier0 67)(add base(W 2))))(W 1)))
 else Some(readWord m(tier0 67)(add base(W 1))).
Local Opaque U W add mul readWord.
Theorem decl_key_execution p fuel name anon index s values final:
 lookup p name=Some(exactDeclKey anon)->
 invoke p(exec p fuel)name[index]s=Ok(values,final)->
 match declKeyRead(heap s)index with
 |Some key=>values=[key]/\final=s
 |None=>exists k before returned after,fuel=Datatypes.S k/\heap before=heap s/\
   invoke p(exec p k)anon[]before=Ok(returned,after)/\values=[hd(W 0)returned]/\final=State(heap after)(locals s)
 end.
Proof.
 intros Lookup Run;destruct fuel as[|fuel].
 - unfold invoke in Run;rewrite Lookup in Run;discriminate.
 - unfold invoke at 1 in Run;rewrite Lookup in Run.
   cbn[exactDeclKey body exec declKeyBody step evalC evalE evalCmp evalArgs evalBin bind heap setLoc locals localsInit nth Nat.eqb]in Run.
   set(base:=add(W 1)(mul(W 8)index))in *.
   destruct(ld64(heap s)(tier0 67)base)as[tag|error]eqn:TagRead;cbn[bind evalCmp]in Run;[|discriminate].
   pose proof(front_id_ld64 _ _ _ _ TagRead)as TagMeaning.
   destruct(X64Words.eqb tag(W 6))eqn:Tag;cbn[negb step evalE evalArgs evalBin bind heap setLoc locals localsInit nth Nat.eqb]in Run.
   + destruct(ld64(heap s)(tier0 67)(add base(W 3)))as[count|error]eqn:CountRead;cbn[bind evalCmp]in Run;[|discriminate].
     pose proof(front_id_ld64 _ _ _ _ CountRead)as Count.
     destruct(X64Words.eqb count(W 0))eqn:Empty;cbn[negb step evalE evalArgs evalBin bind heap setLoc locals localsInit nth Nat.eqb]in Run.
     * unfold declKeyRead;fold base;rewrite TagMeaning,Tag,Count,Empty.
       match type of Run with
       |context[invoke ?program ?interpreter anon []?start]=>
         change interpreter with(exec p fuel)in Run;
         destruct(invoke p(exec p fuel)anon[]start)as[[returned after]|error]eqn:Call;cbn[bind]in Run;[|discriminate];
         exists fuel,start,returned,after
       end.
       cbn[setLocs setLoc locals heap hd tl step evalE evalArgs bind retVal Nat.eqb]in Run.
       injection Run as Values Final;subst values final;repeat split;try reflexivity;exact Call.
     * destruct(ld64(heap s)(tier0 67)(add base(W 2)))as[pointers|error]eqn:PointersRead;cbn[bind]in Run;[|discriminate].
       destruct(ld64(heap s)(tier0 68)pointers)as[row|error]eqn:RowRead;cbn[bind]in Run;[|discriminate].
       destruct(ld64(heap s)(tier0 68)(add row(W 1)))as[key|error]eqn:KeyRead;cbn[bind retVal heap]in Run;[|discriminate].
       pose proof(front_id_ld64 _ _ _ _ PointersRead)as Pointers;pose proof(front_id_ld64 _ _ _ _ RowRead)as Row;pose proof(front_id_ld64 _ _ _ _ KeyRead)as Key.
       injection Run as Values Final;subst values final;unfold declKeyRead;fold base;rewrite TagMeaning,Tag,Count,Empty,Pointers,Row,Key.
       split;[reflexivity|destruct s;reflexivity].
   + destruct(ld64(heap s)(tier0 67)(add base(W 1)))as[key|error]eqn:KeyRead;cbn[bind retVal heap]in Run;[|discriminate].
     pose proof(front_id_ld64 _ _ _ _ KeyRead)as Key.
     injection Run as Values Final;subst values final;unfold declKeyRead;fold base;rewrite TagMeaning,Tag,Key.
     split;[reflexivity|destruct s;reflexivity].
Qed.
End AguaLDeclKey.
Print Assumptions AguaLDeclKey.decl_key_execution.
