(** The literal suffix-copy recursion publishes precisely the source
    declarations left by the used marks, in their original order. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLPrepRest AguaLPrepRestBounds AguaLPrepRestFrame
 AguaLPrepFrontWriteMeaning AguaLPrepareCandidateMeaning AguaLPrepareUsedMeaning AguaLPrepareCopy AguaLPrepareRemaining AguaLPrepareOutput.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLPrepRest AguaLPrepRestBounds AguaLPrepRestFrame
 AguaLPrepFrontWriteMeaning AguaLPrepareCandidateMeaning AguaLPrepareUsedMeaning AguaLPrepareOutput.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLPrepRestSource.
Local Opaque U W add set64 readWord.
Theorem source pending:forall done declarations m out used total next index,
 declarations=done++pending->U index=Z.of_nat(List.length done)->U total=Z.of_nat(List.length declarations)->
 PreparationWorkspace m out used total->U next<=U index->
 let result:=prepRestResult(List.length pending)m out used next index in
 U(fst result)=U next+Z.of_nat(List.length(preparationRemaining m used(List.length done)pending))/\
 PreparationOutput(snd result)out next declarations(preparationRemaining m used(List.length done)pending).
Proof.
 induction pending as[|head rest IH];intros done declarations m out used total next index Split Index Total Geometry Order.
 - rewrite AguaLPrepareRemaining.nil;cbn[prepRestResult List.length fst snd PreparationOutput];split;[lia|exact I].
 - assert(Inside:U index<U total)by(rewrite Total,Split,app_length,Nat2Z.inj_add;cbn[List.length];rewrite Nat2Z.inj_succ;lia).
   assert(IndexNext:U(add index(W 1))=U index+1)by(apply prep_rest_increment;pose proof(U_range total);lia).
   assert(DoneSize:List.length(done++[head])=Datatypes.S(List.length done))by(rewrite app_length;cbn[List.length];lia).
   assert(SplitNext:declarations=(done++[head])++rest)by(rewrite<-app_assoc;exact Split).
   assert(IndexDone:U(add index(W 1))=Z.of_nat(List.length(done++[head])))by(rewrite DoneSize,Nat2Z.inj_succ;lia).
   assert(TailEnd:U(add index(W 1))+Z.of_nat(List.length rest)=U total).
   { rewrite Total,Split,app_length,Nat2Z.inj_add;cbn[List.length];rewrite Nat2Z.inj_succ;lia. }
   assert(OutSmall:U out+U total<wordModulus)by(destruct Geometry as[Separate[Small Room]];pose proof(U_range total);lia).
   rewrite AguaLPrepareRemaining.cons;cbn[prepRestResult List.length].
   destruct(U(readWord m(tier0 200)(add used index))=?0)eqn:Keep.
   + assert(Unused:preparationUsed m used(List.length done)=false).
     { pose proof(AguaLPrepareRemaining.keep m used index(List.length done)Index)as Same;rewrite Keep in Same;destruct(preparationUsed m used(List.length done));[discriminate|reflexivity]. }
     rewrite Unused;cbn[List.length].
     assert(NextValue:U(add next(W 1))=U next+1)by(apply prep_rest_increment;pose proof(U_range total);lia).
     set(changed:=set64 m(tier0 200)(add out next)index).
     assert(ChangedGeometry:PreparationWorkspace changed out used total)by(apply AguaLPrepareCopy.geometry;exact Geometry).
     destruct(IH(done++[head])declarations changed out used total(add next(W 1))(add index(W 1))
       SplitNext IndexDone Total ChangedGeometry ltac:(lia))as[Count Output].
     rewrite DoneSize in Count,Output.
     assert(Remaining:preparationRemaining changed used(Datatypes.S(List.length done))rest=
       preparationRemaining m used(Datatypes.S(List.length done))rest).
     { apply(AguaLPrepareCopy.remaining m out used total next index(Datatypes.S(List.length done))rest Geometry ltac:(lia)).
       rewrite Nat2Z.inj_add,Nat2Z.inj_succ;lia. }
     rewrite Remaining in Count,Output;fold changed.
     split.
     * rewrite Count,NextValue,Nat2Z.inj_succ;lia.
     * cbn[PreparationOutput];split;[|exact Output].
       rewrite(prep_rest_outside(List.length rest)changed out used(add next(W 1))(add index(W 1))(add out next)
         ltac:(lia)ltac:(lia)ltac:(left;rewrite(preparation_address out next total OutSmall ltac:(lia));lia)).
       pose proof(AguaLPrepareCopy.output m out used total next index Geometry ltac:(lia))as Written.
       unfold AguaLPrepareCopy.copy in Written;unfold changed;rewrite Written.
       rewrite Index,Nat2Z.id,Split,nth_error_app2 by lia;rewrite Nat.sub_diag;reflexivity.
   + assert(Used:preparationUsed m used(List.length done)=true).
     { pose proof(AguaLPrepareRemaining.keep m used index(List.length done)Index)as Same;rewrite Keep in Same;destruct(preparationUsed m used(List.length done));[reflexivity|discriminate]. }
     rewrite Used.
     pose proof(IH(done++[head])declarations m out used total next(add index(W 1))SplitNext IndexDone Total Geometry ltac:(lia))as Result.
     rewrite DoneSize in Result;exact Result.
Qed.
End AguaLPrepRestSource.
Print Assumptions AguaLPrepRestSource.source.
