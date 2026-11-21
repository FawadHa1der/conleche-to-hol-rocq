(** Every successful actual raw-ID loop derives its complete source scan,
    exact counter, ordered physical vector and lifetime of earlier words. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkSegment AguaLFrontInductiveIdsCode AguaLFrontInductiveIdsRead
 AguaLFrontInductiveIdsPost AguaLFrontInductiveIdsNumber AguaLFrontInductiveIdsIteration AguaLFrontInductiveIdsSegment.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkSegment AguaLFrontInductiveIdsCode AguaLFrontInductiveIdsRead
 AguaLFrontInductiveIdsPost AguaLFrontInductiveIdsNumber AguaLFrontInductiveIdsIteration AguaLFrontInductiveIdsSegment.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveIdsLoop.
Local Opaque U W add indIdsIteration indIdsNext.
Theorem ind_ids_loop p numName digitsName readName pushName allocate:
 IndIdsLookups p numName digitsName readName pushName allocate->forall fuel s signal final prefix,
 WorkReady(heap s)71->WorkSegment(heap s)71(locals s 2)prefix->U(locals s 3)=Z.of_nat(List.length prefix)->
 exec p fuel(indIdsLoop numName readName pushName)s=Ok(signal,final)->
 exists entries count,signal=Returned[locals s 2;count]/\
 indIdsReadFuel fuel(heap s)(locals s 1)=Some entries/\
 U count=Z.of_nat(List.length(prefix++entries))/\WorkReady(heap final)71/\
 WorkSegment(heap final)71(locals s 2)(prefix++entries)/\WordStoreFrame[71]%nat(heap s)(heap final)/\
 WorkPrefix(heap s)(heap final)71(readWord(heap s)(tier0 71)(W 0)).
Proof.
 intros Lookup fuel;induction fuel as[|fuel IH];intros s signal final prefix Ready Segment Count Run;[discriminate|].
 cbn[exec indIdsLoop step evalC evalE evalCmp bind]in Run;rewrite X64Words.eqb_refl in Run;cbn[bind]in Run.
 destruct(step p(exec p fuel)(indIdsIteration numName readName pushName)s)as[[r middle]|error]eqn:Iteration;
 cbn[bind]in Run;[|discriminate].
 destruct(ind_ids_iteration p fuel numName digitsName readName pushName allocate s r middle Lookup Ready Iteration)
 as[next[Model[Result Keep]]];unfold IndIdsKeep in Keep.
 destruct next as[|cursor|cursor value];cbn[IndIdsResult]in Result.
 - destruct Result as[Returned Memory];subst r;cbn[bind]in Run;injection Run as Signal Output;subst signal final.
   exists[],(locals s 3);rewrite app_nil_r;split;[reflexivity|split].
   + cbn[indIdsReadFuel];rewrite Model;reflexivity.
   + rewrite Memory;split;[exact Count|split;[exact Ready|split;[exact Segment|split;[apply word_store_refl|apply work_prefix_refl]]]].
 - destruct Result as[Normal[Memory[Cursor CountLocal]]];subst r;cbn[bind]in Run.
   change(exec p fuel(indIdsLoop numName readName pushName)middle=Ok(signal,final))in Run.
   assert(Ready':WorkReady(heap middle)71)by(rewrite Memory;exact Ready).
   assert(Segment':WorkSegment(heap middle)71(locals middle 2)prefix)by(rewrite Memory,Keep;exact Segment).
   assert(Count':U(locals middle 3)=Z.of_nat(List.length prefix))by(rewrite CountLocal;exact Count).
   destruct(IH middle signal final prefix Ready' Segment' Count' Run)
   as(entries & count & Returned & Read & Size & FinalReady & FinalSegment & Frame & Prefix).
   rewrite Keep in Returned,FinalSegment;rewrite Memory,Cursor in Read;rewrite Memory in Frame,Prefix.
   exists entries,count;split;[exact Returned|split].
   + cbn[indIdsReadFuel];rewrite Model;exact Read.
   + split;[exact Size|split;[exact FinalReady|split;[exact FinalSegment|split;assumption]]].
 - destruct Result as[Normal[Cursor[CountLocal Append]]];subst r;cbn[bind]in Run.
   change(exec p fuel(indIdsLoop numName readName pushName)middle=Ok(signal,final))in Run.
   destruct(ind_ids_append_segment(heap s)(heap middle)(locals s 2)prefix(locals s 3)value Ready Segment Count Append)
   as[Segment'[Count' Monotone]].
   pose proof Append as[Ready'[Frame[fresh[Fresh[Header[Stored Prefix]]]]]].
   rewrite <-Keep in Segment';rewrite <-CountLocal in Count'.
   destruct(IH middle signal final(prefix++[value])Ready' Segment' Count' Run)
   as(entries & count & Returned & Read & Size & FinalReady & FinalSegment & Frame' & Prefix').
   rewrite Keep in Returned,FinalSegment;rewrite Cursor in Read.
   rewrite(ind_ids_read_input fuel(heap s)(heap middle)cursor(word_store_bytes _ _ _ Frame))in Read.
   rewrite <-app_assoc in Size,FinalSegment;cbn[app]in Size,FinalSegment.
   exists(value::entries),count;split;[exact Returned|split].
   + cbn[indIdsReadFuel];rewrite Model,Read;reflexivity.
   + split;[exact Size|split;[exact FinalReady|split;[exact FinalSegment|split]]].
     * exact(word_store_trans[71]%nat(heap s)(heap middle)(heap final)Frame Frame').
     * exact(work_prefix_trans(heap s)(heap middle)(heap final)71(readWord(heap s)(tier0 71)(W 0))Prefix Prefix' Monotone).
Qed.
End AguaLFrontInductiveIdsLoop.
Print Assumptions AguaLFrontInductiveIdsLoop.ind_ids_loop.
