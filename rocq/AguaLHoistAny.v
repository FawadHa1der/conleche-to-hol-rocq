(** The original hoist_any executes a read-only finite scan of its actual
    target cells and returns exactly whether any visited mark is nonzero. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet AguaLHoistZero.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet AguaLHoistZero.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistAny.
Definition hoistAnyBody name:=
 Seq(Ite(Compare Ule(Var 1)(Var 2))(Return[Const(W 0)])Skip)
 (Seq(Ite(Compare Ne(Ld64 200(Binary BAdd(Var 0)(Var 2)))(Const(W 0)))(Return[Const(W 1)])Skip)
 (Seq(Call[3%nat]name[Var 0;Var 1;Binary BAdd(Var 2)(Const(W 1))])(Return[Var 3]))).
Definition exactHoistAny name:=FunDecl 3 4(hoistAnyBody name).
Fixpoint hoistAny n m base index:=match n with
 |O=>false|Datatypes.S rest=>if U(readWord m(tier0 200)(add base index))=?0 then hoistAny rest m base(add index(W 1))else true end.
Definition anyWord(flag:bool):=if flag then W 1 else W 0.
Local Opaque U W add readWord.
Theorem execution p fuel name base count index s values final:
 lookup p name=Some(exactHoistAny name)->
 invoke p(exec p fuel)name[base;count;index]s=Ok(values,final)->
 values=[anyWord(hoistAny(Z.to_nat(U count-U index))(heap s)base index)]/\final=State(heap s)(locals s).
Proof.
 revert base count index s values final;induction fuel as[|fuel IH];intros base count index s values final Lookup Run.
 - unfold invoke in Run;rewrite Lookup in Run;discriminate.
 - unfold invoke at 1 in Run;rewrite Lookup in Run.
   cbn[exactHoistAny body exec hoistAnyBody step evalC evalE evalCmp evalArgs evalBin bind locals localsInit nth]in Run.
   destruct(U count<=?U index)eqn:Done;cbn[step evalE evalArgs bind retVal heap locals]in Run.
   + apply Z.leb_le in Done;injection Run as Values Final;subst values final.
     assert(Zero:Z.to_nat(U count-U index)=0%nat)by lia;rewrite Zero;split;reflexivity.
   + apply Z.leb_gt in Done;cbn[step evalC evalE evalArgs evalBin bind heap locals localsInit nth]in Run.
     destruct(ld64(heap s)(tier0 200)(add base index))as[mark|error]eqn:Read;cbn[bind evalCmp]in Run;[|discriminate].
     pose proof(front_id_ld64 _ _ _ _ Read)as Mark.
     unfold X64Words.eqb in Run;change(U(W 0))with 0 in Run.
     destruct(U mark=?0)eqn:Clear;cbn[negb step evalE evalArgs evalBin bind retVal heap locals localsInit nth]in Run.
     * match type of Run with
       |context[invoke ?program ?interpreter name[base;count;add index(W 1)]?start]=>
         change interpreter with(exec p fuel)in Run;
         destruct(invoke p(exec p fuel)name[base;count;add index(W 1)]start)as[[returned after]|error]eqn:Call;cbn[bind]in Run;[|discriminate];
         destruct(IH base count(add index(W 1))start returned after Lookup Call)as[Returned After];subst returned after
       end.
       cbn[setLocs setLoc locals heap hd tl step evalE evalArgs bind retVal Nat.eqb]in Run.
       injection Run as Values Final;subst values final;rewrite(hoist_zero_count count index Done);cbn[hoistAny];rewrite Mark,Clear;split;reflexivity.
     * injection Run as Values Final;subst values final;rewrite(hoist_zero_count count index Done);cbn[hoistAny];rewrite Mark,Clear;split;reflexivity.
Qed.
End AguaLHoistAny.
Print Assumptions AguaLHoistAny.execution.
