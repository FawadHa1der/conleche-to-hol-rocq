(** The original inductive-name search is a read-only finite scan of the
    actual permanent row vector; its boolean result is proved from execution. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet AguaLHoistZero.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet AguaLHoistZero.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLDeclDeclaresRows.
Definition declDeclaresRowsBody name:=
 Seq(Ite(Compare Ule(Var 1)(Var 3))(Return[Const(W 0)])Skip)
 (Seq(Ite(Compare Eq(Ld64 68(Binary BAdd(Ld64 68(Binary BAdd(Var 0)(Var 3)))(Const(W 1))))(Var 2))
   (Return[Const(W 1)])Skip)
 (Seq(Call[4%nat]name[Var 0;Var 1;Var 2;Binary BAdd(Var 3)(Const(W 1))])(Return[Var 4]))).
Definition exactDeclDeclaresRows name:=FunDecl 4 5(declDeclaresRowsBody name).
Fixpoint declDeclaresRows n m base key index:=match n with
 |O=>false
 |Datatypes.S rest=>if X64Words.eqb(readWord m(tier0 68)(add(readWord m(tier0 68)(add base index))(W 1)))key
   then true else declDeclaresRows rest m base key(add index(W 1))
 end.
Definition boolWord(b:bool):=if b then W 1 else W 0.
Local Opaque U W add readWord.
Theorem decl_declares_rows_execution p fuel name base count key index s values final:
 lookup p name=Some(exactDeclDeclaresRows name)->
 invoke p(exec p fuel)name[base;count;key;index]s=Ok(values,final)->
 values=[boolWord(declDeclaresRows(Z.to_nat(U count-U index))(heap s)base key index)]/\final=s.
Proof.
 revert base count key index s values final;induction fuel as[|fuel IH];intros base count key index s values final Lookup Run.
 - unfold invoke in Run;rewrite Lookup in Run;discriminate.
 - unfold invoke at 1 in Run;rewrite Lookup in Run.
   cbn[exactDeclDeclaresRows body exec declDeclaresRowsBody step evalC evalE evalCmp evalArgs evalBin bind locals localsInit nth]in Run.
   destruct(U count<=?U index)eqn:Done;cbn[step evalE evalArgs bind retVal heap locals]in Run.
   + apply Z.leb_le in Done;injection Run as Values Final;subst values final.
     assert(Zero:Z.to_nat(U count-U index)=0%nat)by lia;rewrite Zero;split;[reflexivity|destruct s;reflexivity].
   + apply Z.leb_gt in Done;cbn[step evalE evalArgs evalBin bind heap locals localsInit nth]in Run.
     destruct(ld64(heap s)(tier0 68)(add base index))as[row|error]eqn:RowRead;cbn[bind]in Run;[|discriminate].
     destruct(ld64(heap s)(tier0 68)(add row(W 1)))as[value|error]eqn:NameRead;cbn[bind]in Run;[|discriminate].
     pose proof(front_id_ld64 _ _ _ _ RowRead)as Row;pose proof(front_id_ld64 _ _ _ _ NameRead)as Name.
     cbn[evalCmp]in Run;destruct(X64Words.eqb value key)eqn:Match;cbn[step evalE evalArgs evalBin bind retVal heap locals localsInit nth]in Run.
     * injection Run as Values Final;subst values final;rewrite(hoist_zero_count count index Done);cbn[declDeclaresRows];rewrite Row,Name,Match.
       split;[reflexivity|destruct s;reflexivity].
     * match type of Run with
       |context[invoke ?program ?interpreter name [base;count;key;add index(W 1)]?start]=>
         change interpreter with(exec p fuel)in Run;
         destruct(invoke p(exec p fuel)name[base;count;key;add index(W 1)]start)as[[returned after]|error]eqn:Call;cbn[bind]in Run;[|discriminate];
         destruct(IH base count key(add index(W 1))start returned after Lookup Call)as[Returned After];subst after;rewrite Returned in Run
       end.
       cbn[setLocs setLoc locals heap hd tl step evalE evalArgs bind retVal Nat.eqb]in Run.
       injection Run as Values Final;subst values final;rewrite(hoist_zero_count count index Done);cbn[declDeclaresRows];rewrite Row,Name,Match.
       split;[reflexivity|destruct s;reflexivity].
Qed.
End AguaLDeclDeclaresRows.
Print Assumptions AguaLDeclDeclaresRows.decl_declares_rows_execution.
