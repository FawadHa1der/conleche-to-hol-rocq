(** The original chain loop copies one declaration handle, then reads its
    next pointer from the post-write memory. That order is preserved here. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet
 AguaLHoistBucketMemory AguaLHoistFrame.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet AguaLHoistBucketMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistChainLoop.
Definition chainMemory m order out cursor link:=set64 m(tier0 200)(add out cursor)
 (readWord m(tier0 200)(bucketCell order link)).
Definition body selfName:=Seq(Ite(Compare Eq(Var 4)(Const(W 0)))(Return[Var 3])Skip)
 (Seq(St64 200(Binary BAdd(Var 2)(Var 3))(Ld64 200(Binary BSub(Binary BAdd(Var 0)(Var 4))(Const(W 1)))))
 (Seq(Call[5%nat]selfName[Var 0;Var 1;Var 2;Binary BAdd(Var 3)(Const(W 1));Ld64 200(Binary BSub(Binary BAdd(Var 1)(Var 4))(Const(W 1)))])
 (Return[Var 5]))).
Definition exactLoop selfName:=FunDecl 5 6(body selfName).
Inductive ChainRun order next out:word->word->mem->word->mem->Prop:=
 |done cursor m:ChainRun order next out cursor(W 0)m cursor m
 |step_next cursor link before finalCursor after:link<>W 0->
  ChainRun order next out(add cursor(W 1))
   (readWord(chainMemory before order out cursor link)(tier0 200)(bucketCell next link))
   (chainMemory before order out cursor link)finalCursor after->
  ChainRun order next out cursor link before finalCursor after.
Local Opaque U W add sub readWord eqb bound set64.
Theorem execution p fuel name order next out cursor link s values final:
 lookup p name=Some(exactLoop name)->
 invoke p(exec p fuel)name[order;next;out;cursor;link]s=Ok(values,final)->
 exists finalCursor,values=[finalCursor]/\locals final=locals s/\ChainRun order next out cursor link(heap s)finalCursor(heap final).
Proof.
 revert order next out cursor link s values final;induction fuel as[|fuel IH];
 intros order next out cursor link s values final Lookup Run.
 - unfold invoke in Run;rewrite Lookup in Run;discriminate.
 - unfold invoke at 1 in Run;rewrite Lookup in Run.
   cbn[exactLoop AguaL.body exec body step evalC evalE evalCmp evalArgs evalBin bind heap locals localsInit nth]in Run.
   destruct(eqb link(W 0))eqn:Done;cbn[step evalE evalArgs evalBin bind heap locals localsInit nth]in Run.
   + apply X64Words.eqb_spec in Done;subst link;injection Run as Values Final;subst values final.
     exists cursor;split;[reflexivity|split;[reflexivity|constructor]].
   + destruct(ld64(heap s)(tier0 200)(sub(add order link)(W 1)))as[value|error]eqn:Value;cbn[bind]in Run;[|discriminate].
     destruct(bound(add out cursor)(words(heap s)(tier0 200)))eqn:Room;
      cbn[bind step evalArgs evalE evalBin heap locals setHeap localsInit nth]in Run;[|discriminate].
     destruct(ld64(set64(heap s)(tier0 200)(add out cursor)value)(tier0 200)(sub(add next link)(W 1)))as[nextLink|error]eqn:Next;
      cbn[bind]in Run;[|discriminate].
     match type of Run with
     |context[invoke p ?interpreter name[order;next;out;add cursor(W 1);nextLink]?start]=>
      change interpreter with(exec p fuel)in Run;
      destruct(invoke p(exec p fuel)name[order;next;out;add cursor(W 1);nextLink]start)
       as[[returned last]|error]eqn:Call;cbn[bind]in Run;[|discriminate];
      destruct(IH order next out(add cursor(W 1))nextLink start returned last Lookup Call)
       as[finalCursor[Returned[Restored Trace]]];subst returned
     end.
     cbn[setLocs setLoc locals heap hd tl step evalE evalArgs bind retVal Nat.eqb]in Run.
     injection Run as Values Final;subst values final;exists finalCursor;split;[reflexivity|split;[reflexivity|]].
     apply step_next;[apply X64Words.eqb_false;exact Done|].
     unfold chainMemory,bucketCell;rewrite(front_id_ld64 _ _ _ _ Value),(front_id_ld64 _ _ _ _ Next);exact Trace.
Qed.
Theorem frame order next out cursor link before finalCursor after:
 ChainRun order next out cursor link before finalCursor after->AguaLHoistFrame.HoistFrame before after.
Proof.
 intro Run;induction Run;[apply AguaLHoistFrame.refl|].
 eapply AguaLHoistFrame.trans;[|exact IHRun].
 unfold chainMemory;apply AguaLHoistFrame.array_write;lia.
Qed.
End AguaLHoistChainLoop.
Print Assumptions AguaLHoistChainLoop.execution.
