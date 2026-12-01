(** Exact first unused declaration search.  Both the marks and declaration
    names are read from the current physical state, which the search retains. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet AguaLHoistZero AguaLDeclDeclaresRows AguaLDeclDeclares.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet AguaLHoistZero AguaLDeclDeclaresRows AguaLDeclDeclares.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPrepFind.
Definition prepFindBody name declares:=
 Seq(Ite(Compare Ule(Var 1)(Var 3))(Return[Const(W 0)])Skip)
 (Seq(Ite(Compare Eq(Ld64 200(Binary BAdd(Var 0)(Var 3)))(Const(W 0)))
   (Seq(Call[4%nat]declares[Var 3;Var 2])
     (Ite(Compare Ne(Var 4)(Const(W 0)))(Return[Binary BAdd(Var 3)(Const(W 1))])Skip))Skip)
 (Seq(Call[5%nat]name[Var 0;Var 1;Var 2;Binary BAdd(Var 3)(Const(W 1))])(Return[Var 5]))).
Definition exactPrepFind name declares:=FunDecl 4 6(prepFindBody name declares).
Fixpoint prepFindResult n m used key index:=match n with
 |O=>W 0
 |Datatypes.S rest=>
   if X64Words.eqb(readWord m(tier0 200)(add used index))(W 0)then
     if declDeclares m index key then add index(W 1)else prepFindResult rest m used key(add index(W 1))
   else prepFindResult rest m used key(add index(W 1))
 end.
Lemma bool_word_nonzero b:evalCmp Ne(boolWord b)(W 0)=b.
Proof. destruct b;reflexivity. Qed.
Local Opaque U W add readWord declDeclares.
Theorem prep_find_execution p fuel name declares rows used count key index s values final:
 lookup p name=Some(exactPrepFind name declares)->
 lookup p declares=Some(exactDeclDeclares rows)->lookup p rows=Some(exactDeclDeclaresRows rows)->
 invoke p(exec p fuel)name[used;count;key;index]s=Ok(values,final)->
 values=[prepFindResult(Z.to_nat(U count-U index))(heap s)used key index]/\final=s.
Proof.
 revert used count key index s values final;induction fuel as[|fuel IH];intros used count key index s values final Lookup Declares Rows Run.
 - unfold invoke in Run;rewrite Lookup in Run;discriminate.
 - unfold invoke at 1 in Run;rewrite Lookup in Run.
   cbn[exactPrepFind body exec prepFindBody step evalC evalE evalCmp evalArgs evalBin bind locals localsInit nth]in Run.
   destruct(U count<=?U index)eqn:Done;cbn[step evalE evalArgs bind retVal heap locals]in Run.
   + apply Z.leb_le in Done;injection Run as Values Final;subst values final.
     assert(Zero:Z.to_nat(U count-U index)=0%nat)by lia;rewrite Zero;split;[reflexivity|destruct s;reflexivity].
   + apply Z.leb_gt in Done;cbn[step evalE evalArgs evalBin bind heap locals localsInit nth]in Run.
     destruct(ld64(heap s)(tier0 200)(add used index))as[mark|error]eqn:Read;cbn[bind evalCmp]in Run;[|discriminate].
     pose proof(front_id_ld64 _ _ _ _ Read)as Mark.
     destruct(X64Words.eqb mark(W 0))eqn:Unused;cbn[step evalE evalArgs evalBin bind heap locals localsInit nth]in Run.
     * match type of Run with
       |context[invoke ?program ?interpreter declares [index;key]?start]=>
         change interpreter with(exec p fuel)in Run;
         destruct(invoke p(exec p fuel)declares[index;key]start)as[[returned after]|error]eqn:Call;cbn[bind]in Run;[|discriminate];
         destruct(decl_declares_execution p fuel declares rows index key start returned after Declares Rows Call)as[Returned After];subst after;rewrite Returned in Run
       end.
       cbn[setLocs setLoc locals heap hd tl step evalC evalE evalArgs evalBin bind retVal Nat.eqb]in Run.
       pose proof(bool_word_nonzero(declDeclares(heap s)index key))as Nonzero;cbn[evalCmp]in Nonzero;rewrite Nonzero in Run;destruct(declDeclares(heap s)index key)eqn:Declared;cbn[step evalE evalArgs evalBin bind retVal heap setLoc locals localsInit nth Nat.eqb]in Run.
       -- injection Run as Values Final;subst values final;rewrite(hoist_zero_count count index Done);cbn[prepFindResult];rewrite Mark,Unused,Declared.
          split;[reflexivity|destruct s;reflexivity].
       -- clear Call Returned returned.
          match type of Run with
          |context[invoke ?program ?interpreter name [used;count;key;add index(W 1)]?start]=>
            change interpreter with(exec p fuel)in Run;
            destruct(invoke p(exec p fuel)name[used;count;key;add index(W 1)]start)as[[returned after]|error]eqn:Call;cbn[bind]in Run;[|discriminate];
            destruct(IH used count key(add index(W 1))start returned after Lookup Declares Rows Call)as[Returned After];subst after;rewrite Returned in Run
          end.
          cbn[setLocs setLoc locals heap hd tl step evalE evalArgs bind retVal Nat.eqb]in Run.
          injection Run as Values Final;subst values final;rewrite(hoist_zero_count count index Done);cbn[prepFindResult];rewrite Mark,Unused,Declared.
          split;[reflexivity|destruct s;reflexivity].
     * match type of Run with
       |context[invoke ?program ?interpreter name [used;count;key;add index(W 1)]?start]=>
         change interpreter with(exec p fuel)in Run;
         destruct(invoke p(exec p fuel)name[used;count;key;add index(W 1)]start)as[[returned after]|error]eqn:Call;cbn[bind]in Run;[|discriminate];
         destruct(IH used count key(add index(W 1))start returned after Lookup Declares Rows Call)as[Returned After];subst after;rewrite Returned in Run
       end.
       cbn[setLocs setLoc locals heap hd tl step evalE evalArgs bind retVal Nat.eqb]in Run.
       injection Run as Values Final;subst values final;rewrite(hoist_zero_count count index Done);cbn[prepFindResult];rewrite Mark,Unused.
       split;[reflexivity|destruct s;reflexivity].
Qed.
End AguaLPrepFind.
Print Assumptions AguaLPrepFind.prep_find_execution.
