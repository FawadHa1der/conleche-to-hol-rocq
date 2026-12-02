(** The original closure entry either returns from an already marked root,
    or marks it and calls the checked loop with exactly one pending root. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet.
Unset Implicit Arguments.
Module AguaLHoistClosureEntry.
Definition entryMemory m index root target stack:=
 set64(set64 m(tier0 200)(add target root)(add index(W 1)))(tier0 200)stack root.
Definition closureBody closeName:=
 Seq(Ite(Compare Ne(Ld64 200(Binary BAdd(Var 3)(Var 1)))(Const(W 0)))(Return[Const(W 0)])Skip)
 (Seq(St64 200(Binary BAdd(Var 3)(Var 1))(Binary BAdd(Var 0)(Const(W 1))))
 (Seq(St64 200(Var 4)(Var 1))
 (Seq(Call[5%nat]closeName[Var 0;Var 2;Var 3;Var 4;Const(W 1)])(Return[Var 5])))).
Definition exactClosure closeName:=FunDecl 5 6(closureBody closeName).
Local Opaque U W add set64 readWord eqb.
Theorem execution p fuel selfName closeName index root order target stack s values final:
 lookup p selfName=Some(exactClosure closeName)->
 invoke p(exec p fuel)selfName[index;root;order;target;stack]s=Ok(values,final)->
 locals final=locals s/\
 ((readWord(heap s)(tier0 200)(add target root)<>W 0/\values=[W 0]/\heap final=heap s)\/
 (readWord(heap s)(tier0 200)(add target root)=W 0/\
 exists innerFuel start returned after,
 heap start=entryMemory(heap s)index root target stack/\
 invoke p(exec p innerFuel)closeName[index;order;target;stack;W 1]start=Ok(returned,after)/\
 values=[hd(W 0)returned]/\heap final=heap after)).
Proof.
 intros Lookup Run;pose proof(@invoke_locals p(exec p fuel)selfName _ s values final Run)as Locals;split;[exact Locals|].
 destruct fuel as[|fuel];unfold invoke at 1 in Run;rewrite Lookup in Run;[discriminate|].
 cbn[exactClosure body exec closureBody step evalC evalE evalCmp evalArgs evalBin bind heap locals localsInit nth]in Run.
 destruct(ld64(heap s)(tier0 200)(add target root))as[old|error]eqn:Read;cbn[bind]in Run;[|discriminate].
 pose proof(front_id_ld64 _ _ _ _ Read)as Word.
 destruct(eqb old(W 0))eqn:Empty;cbn[negb step evalE evalArgs evalBin bind heap locals localsInit nth]in Run.
 - apply X64Words.eqb_spec in Empty;right;split;[rewrite Word;exact Empty|].
   destruct(bound(add target root)(words(heap s)(tier0 200)))eqn:TargetRoom;cbn[bind]in Run;[|discriminate].
   cbn[step evalE evalArgs evalBin bind heap locals setHeap localsInit nth Nat.eqb]in Run.
   match type of Run with
   |context[bound stack ?cells]=>destruct(bound stack cells)eqn:StackRoom;cbn[bind]in Run;[|discriminate]
   end.
   cbn[step evalE evalArgs evalBin bind heap locals setHeap localsInit nth Nat.eqb]in Run.
   match type of Run with
   |context[invoke p ?interpreter closeName[index;order;target;stack;W 1]?start]=>
     change interpreter with(exec p fuel)in Run;
     destruct(invoke p(exec p fuel)closeName[index;order;target;stack;W 1]start)
     as[[returned after]|error]eqn:Call;cbn[bind]in Run;[|discriminate];
     exists fuel,start,returned,after
   end.
   cbn[setLocs setLoc locals heap hd tl step evalE evalArgs bind retVal Nat.eqb]in Run.
   injection Run as Values Final;subst values final;split;[reflexivity|split;[exact Call|split;reflexivity]].
 - apply X64Words.eqb_false in Empty;left;injection Run as Values Final;subst values final.
   split;[rewrite Word;exact Empty|split;reflexivity].
Qed.
End AguaLHoistClosureEntry.
Print Assumptions AguaLHoistClosureEntry.execution.
