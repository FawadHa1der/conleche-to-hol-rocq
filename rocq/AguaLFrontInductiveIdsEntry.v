(** Original ifl_ids initializes a zero-length allocation, derives every
    loop execution and returns the exact physically populated list segment. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkReady AguaLFrontInductiveWorkSegment
 AguaLFrontInductiveIdsCode AguaLFrontInductiveIdsRead AguaLFrontInductiveIdsNumber AguaLFrontInductiveIdsSegment AguaLFrontInductiveIdsLoop.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkReady AguaLFrontInductiveWorkSegment
 AguaLFrontInductiveIdsCode AguaLFrontInductiveIdsRead AguaLFrontInductiveIdsNumber AguaLFrontInductiveIdsSegment AguaLFrontInductiveIdsLoop.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveIdsEntry.
Local Opaque U W add indIdsLoop.
Theorem ind_ids_body p fuel numName digitsName readName pushName allocate s signal final:
 IndIdsLookups p numName digitsName readName pushName allocate->WorkReady(heap s)71->locals s 3=W 0->
 step p(exec p fuel)(indIdsBody allocate numName readName pushName)s=Ok(signal,final)->
 exists entries base count,signal=Returned[base;count]/\
 indIdsReadFuel(Datatypes.S fuel)(heap s)(add(locals s 0)(W 1))=Some entries/\
 U base=U(readWord(heap s)(tier0 71)(W 0))+1/\U count=Z.of_nat(List.length entries)/\
 WorkReady(heap final)71/\WorkSegment(heap final)71 base entries/\WordStoreFrame[71]%nat(heap s)(heap final)/\
 WorkPrefix(heap s)(heap final)71(readWord(heap s)(tier0 71)(W 0)).
Proof.
 intros Lookup Ready Zero Run;cbn[indIdsBody step evalE evalArgs bind]in Run.
 destruct(invoke p(exec p fuel)allocate[W 0]s)as[[values after]|error]eqn:AllocCall;cbn[bind]in Run;[|discriminate].
 destruct(work_alloc_ready_execution p fuel allocate 71 s(W 0)values after(indIdsAllocateLookup _ _ _ _ _ _ Lookup)Ready AllocCall)
 as(Locals & base & Values & Base & Header & AfterReady & Frame & Prefix);subst values.
 change(U(W 0))with 0 in Header;rewrite Z.add_0_r in Header.
 cbn[setLocs hd tl step evalE evalArgs evalBin bind setLoc heap locals Nat.eqb]in Run.
 rewrite Locals in Run.
 set(ready:=setLoc(setLoc after 2 base)1(add(locals s 0)(W 1)))in *.
 destruct(step p(exec p fuel)(indIdsLoop numName readName pushName)ready)as[[r middle]|error]eqn:Loop;cbn[bind]in Run;[|discriminate].
 change(exec p(Datatypes.S fuel)(indIdsLoop numName readName pushName)ready=Ok(r,middle))in Loop.
 assert(Segment:WorkSegment(heap ready)71(locals ready 2)[]).
 { cbn[ready heap locals setLoc Nat.eqb];apply work_segment_empty;rewrite Header;exact Base. }
 assert(Count:U(locals ready 3)=Z.of_nat(List.length([]:list word))).
 { cbn[ready locals setLoc Nat.eqb];rewrite Locals,Zero;reflexivity. }
 destruct(ind_ids_loop p numName digitsName readName pushName allocate Lookup(Datatypes.S fuel)ready r middle[]AfterReady Segment Count Loop)
 as(entries & count & Returned & Read & Count' & FinalReady & FinalSegment & Frame' & Prefix').
 cbn[ready heap locals setLoc Nat.eqb app]in Returned,Read,FinalSegment,Frame',Prefix',Count'.
 rewrite(ind_ids_read_input(Datatypes.S fuel)(heap s)(heap after)(add(locals s 0)(W 1))(word_store_bytes _ _ _ Frame))in Read.
 subst r;cbn[bind]in Run;injection Run as Signal Final;subst signal final.
 exists entries,base,count;split;[reflexivity|split;[exact Read|split;[exact Base|split;[exact Count'|split;[exact FinalReady|split;[exact FinalSegment|split]]]]]].
 - exact(word_store_trans[71]%nat(heap s)(heap after)(heap middle)Frame Frame').
 - eapply work_prefix_trans;[exact Prefix|exact Prefix'|rewrite Header;lia].
Qed.
Theorem ind_ids_invoke p fuel name numName digitsName readName pushName allocate s start returned final:
 lookup p name=Some(exactIndIds allocate numName readName pushName)->
 IndIdsLookups p numName digitsName readName pushName allocate->WorkReady(heap s)71->
 invoke p(exec p fuel)name[start]s=Ok(returned,final)->
 locals final=locals s/\exists entries base count,returned=[base;count]/\
 indIdsReadFuel fuel(heap s)(add start(W 1))=Some entries/\
 U base=U(readWord(heap s)(tier0 71)(W 0))+1/\U count=Z.of_nat(List.length entries)/\
 WorkReady(heap final)71/\WorkSegment(heap final)71 base entries/\WordStoreFrame[71]%nat(heap s)(heap final)/\
 WorkPrefix(heap s)(heap final)71(readWord(heap s)(tier0 71)(W 0)).
Proof.
 intros Code Lookup Ready Run;apply invoke_body with(fd:=exactIndIds allocate numName readName pushName)in Run;[|exact Code].
 destruct Run as[signal[last[Body[Values Output]]]];destruct fuel;[discriminate|].
 change(step p(exec p fuel)(indIdsBody allocate numName readName pushName)(State(heap s)(localsInit[start]))=Ok(signal,last))in Body.
 destruct(ind_ids_body p fuel numName digitsName readName pushName allocate(State(heap s)(localsInit[start]))signal last
 Lookup Ready eq_refl Body)as(entries & base & count & Signal & Read & Base & Count & FinalReady & Segment & Frame & Prefix).
 subst signal final;cbn[retVal]in Values;subst returned;split;[reflexivity|].
 exists entries,base,count.
 split;[reflexivity|].
 split;[exact Read|].
 split;[exact Base|].
 split;[exact Count|].
 split;[exact FinalReady|].
 split;[exact Segment|].
 split;assumption.
Qed.
End AguaLFrontInductiveIdsEntry.
Print Assumptions AguaLFrontInductiveIdsEntry.ind_ids_invoke.
