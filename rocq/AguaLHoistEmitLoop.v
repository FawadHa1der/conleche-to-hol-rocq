(** The actual emission recursion emits a bucket chain, optionally its own
    row, then the next bucket. All physical reads remain in program order. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet
 AguaLHoistChainLoop AguaLHoistEmitOwn AguaLHoistFrame.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistEmitLoop.
Definition body selfName chainName:=Seq(Ite(Compare Ule(Var 1)(Var 7))(Return[Const(W 0)])Skip)
 (Seq(Call[6%nat]chainName[Var 0;Var 4;Var 5;Var 6;Ld64 200(Binary BAdd(Var 3)(Var 7))])
 (Seq AguaLHoistEmitOwn.body
 (Seq(Call[8%nat]selfName[Var 0;Var 1;Var 2;Var 3;Var 4;Var 5;Var 6;Binary BAdd(Var 7)(Const(W 1))])(Return[Var 8])))).
Definition exactLoop selfName chainName:=FunDecl 8 9(body selfName chainName).
Inductive EmitRun order total target heads next out:word->word->mem->mem->Prop:=
 |emit_done cursor index m:U total<=U index->EmitRun order total target heads next out cursor index m m
 |emit_step cursor index before chainCursor middle after:U index<U total->
  AguaLHoistChainLoop.ChainRun order next out cursor(readWord before(tier0 200)(add heads index))before chainCursor middle->
  EmitRun order total target heads next out(AguaLHoistEmitOwn.ownCursor middle target chainCursor index)(add index(W 1))
   (AguaLHoistEmitOwn.ownMemory middle order target out chainCursor index)after->
  EmitRun order total target heads next out cursor index before after.
Local Opaque U W add readWord eqb AguaLHoistEmitOwn.body.
Theorem execution p fuel name chainName order total target heads next out cursor index s values final:
 lookup p name=Some(exactLoop name chainName)->lookup p chainName=Some(AguaLHoistChainLoop.exactLoop chainName)->
 invoke p(exec p fuel)name[order;total;target;heads;next;out;cursor;index]s=Ok(values,final)->
 values=[W 0]/\locals final=locals s/\EmitRun order total target heads next out cursor index(heap s)(heap final).
Proof.
 revert order total target heads next out cursor index s values final;induction fuel as[|fuel IH];
 intros order total target heads next out cursor index s values final Lookup ChainLookup Run.
 - unfold invoke in Run;rewrite Lookup in Run;discriminate.
 - unfold invoke at 1 in Run;rewrite Lookup in Run.
   cbn[exactLoop AguaL.body exec body step evalC evalE evalCmp evalArgs evalBin bind heap locals localsInit nth]in Run.
   destruct(U total<=?U index)eqn:Done;cbn[step evalE evalArgs evalBin bind heap locals localsInit nth]in Run.
   + apply Z.leb_le in Done;injection Run as Values Final;subst values final;split;[reflexivity|split;[reflexivity|constructor;exact Done]].
   + apply Z.leb_gt in Done.
     destruct(ld64(heap s)(tier0 200)(add heads index))as[headLink|error]eqn:Head;cbn[bind]in Run;[|discriminate].
     pose proof(front_id_ld64 _ _ _ _ Head)as HeadRead.
     match type of Run with
     |context[invoke p ?interpreter chainName[order;next;out;cursor;headLink]?start]=>
      change interpreter with(exec p fuel)in Run;
      destruct(invoke p(exec p fuel)chainName[order;next;out;cursor;headLink]start)as[[returned middle]|error]eqn:ChainCall;
       cbn[bind]in Run;[|discriminate];
      destruct(AguaLHoistChainLoop.execution p fuel chainName order next out cursor headLink start returned middle ChainLookup ChainCall)
       as[chainCursor[Returned[ChainLocals ChainTrace]]];subst returned
     end.
     cbn[setLocs hd tl step]in Run.
     match type of Run with
     |context[step p ?interpreter AguaLHoistEmitOwn.body ?start]=>
      change interpreter with(exec p fuel)in Run;
      destruct(step p(exec p fuel)AguaLHoistEmitOwn.body start)as[[signal own]|error]eqn:Own;
       cbn[bind]in Run;[|discriminate];
      destruct(AguaLHoistEmitOwn.execution p(exec p fuel)start signal own Own)as[Normal[OwnMemory[OwnCursor OwnLocals]]];subst signal
     end.
     cbn[bind step evalE evalArgs evalBin]in Run.
     rewrite(OwnLocals 0%nat ltac:(lia)),(OwnLocals 1%nat ltac:(lia)),(OwnLocals 2%nat ltac:(lia)),
      (OwnLocals 3%nat ltac:(lia)),(OwnLocals 4%nat ltac:(lia)),(OwnLocals 5%nat ltac:(lia)),
      (OwnLocals 7%nat ltac:(lia)),OwnCursor in Run.
     cbn[heap locals setLoc Nat.eqb]in Run,OwnMemory,OwnCursor.
     rewrite ChainLocals in Run,OwnMemory,OwnCursor.
     cbn[locals localsInit nth]in Run,OwnMemory,OwnCursor;cbn[heap]in ChainTrace.
     match type of Run with
     |context[invoke p ?interpreter name[order;total;target;heads;next;out;?newCursor;add index(W 1)]?start]=>
      change interpreter with(exec p fuel)in Run;
      destruct(invoke p(exec p fuel)name[order;total;target;heads;next;out;newCursor;add index(W 1)]start)
       as[[returned last]|error]eqn:Call;cbn[bind]in Run;[|discriminate];
      destruct(IH order total target heads next out newCursor(add index(W 1))start returned last Lookup ChainLookup Call)
       as[Returned[Restored Trace]];subst returned
     end.
     cbn[setLocs setLoc locals heap hd tl step evalE evalArgs bind retVal Nat.eqb]in Run.
     injection Run as Values Final;subst values final;split;[reflexivity|split;[reflexivity|]].
     eapply emit_step;[exact Done|rewrite HeadRead;exact ChainTrace|rewrite <-OwnMemory;exact Trace].
Qed.
Theorem frame order total target heads next out cursor index before after:
 EmitRun order total target heads next out cursor index before after->AguaLHoistFrame.HoistFrame before after.
Proof.
 intro Run;induction Run;[apply AguaLHoistFrame.refl|].
 eapply AguaLHoistFrame.trans;[eapply AguaLHoistChainLoop.frame;eassumption|].
 eapply AguaLHoistFrame.trans;[apply AguaLHoistEmitOwn.frame|exact IHRun].
Qed.
End AguaLHoistEmitLoop.
Print Assumptions AguaLHoistEmitLoop.execution.
