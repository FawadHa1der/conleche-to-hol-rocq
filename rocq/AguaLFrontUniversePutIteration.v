(** Complete original ls_put iteration, retaining its permissive separator
    scan, close/EOF exits and source-derived decimal handle append. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontUniversePutCode AguaLFrontUniversePutModel
 AguaLFrontUniversePutWrites AguaLFrontUniversePutNumber.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontUniversePutCode AguaLFrontUniversePutModel
 AguaLFrontUniversePutWrites AguaLFrontUniversePutNumber.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUniversePutIteration.
Local Opaque U W add universePutFinish universePutNumber universePutNumberModel.
Theorem universe_put_iteration p fuel numName digitsName readName getName findName s signal final:
 UniversePutLookups p numName digitsName readName getName findName->
 step p(exec p fuel)(universePutIteration numName readName getName)s=Ok(signal,final)->
 exists next,universePutNext(heap s)(locals s 2)(locals s 8)(locals s 9)(locals s 1)(locals s 3)=Some next /\
 UniversePutResult s signal final next /\UniversePutKeep s final.
Proof.
 intros Lookup Run;cbn[universePutIteration step evalE evalC evalCmp bind]in Run.
 unfold universePutNext;destruct(U(len8(heap s)243)<=?U(locals s 1))eqn:End;cbn[bind]in Run.
 - destruct(step p(exec p fuel)universePutFinish s)as[[r middle]|error]eqn:Finish;cbn[bind]in Run;[|discriminate].
   destruct(universe_put_finish p(exec p fuel)s r middle Finish)as[Model[Returned Keep]].
   subst r;cbn[bind]in Run;injection Run as Signal Output;subst signal final.
   eexists;split;[exact Model|split;[split;reflexivity|exact Keep]].
 - cbn[step evalE bind]in Run;unfold ld8 in Run.
   destruct(getZ(bytes(heap s)243)(U(locals s 1)))as[b|]eqn:Byte;cbn[mapResult checked bind]in Run;[|discriminate].
   unfold getD;rewrite Byte;cbn[step evalE evalC evalCmp setLoc heap locals Nat.eqb bind]in Run.
   destruct(eqb(W(UB b))(W 93))eqn:Close;cbn[bind]in Run.
   + destruct(step p(exec p fuel)universePutFinish(setLoc s 4(W(UB b))))as[[r middle]|error]eqn:Finish;
     cbn[bind]in Run;[|discriminate].
     destruct(universe_put_finish p(exec p fuel)(setLoc s 4(W(UB b)))r middle Finish)as[Model[Returned Keep]].
     subst r;cbn[bind]in Run;injection Run as Signal Output;subst signal final.
     eexists;split;[exact Model|split;[split;reflexivity|]].
     intros j InJ;rewrite(Keep j InJ);cbn in InJ;repeat destruct InJ as[<-|InJ];try contradiction;reflexivity.
   + cbn[step evalC evalE evalCmp bind setLoc locals Nat.eqb]in Run.
     destruct(U(W 48)<=?U(W(UB b)))eqn:Low;cbn[bind andb]in Run|-*.
     * destruct(U(W(UB b))<=?U(W 57))eqn:High;cbn[bind]in Run|-*.
       -- destruct(universe_put_number p fuel numName digitsName readName getName findName(setLoc s 4(W(UB b)))
           signal final Lookup Run)as[next[Model[Result Keep]]].
          exists next;split;[exact Model|split;[destruct next;exact Result|]].
          intros j InJ;rewrite(Keep j InJ);cbn in InJ;repeat destruct InJ as[<-|InJ];try contradiction;reflexivity.
       -- cbn[step evalE evalBin bind setLoc locals Nat.eqb]in Run;injection Run as Signal Output;subst signal final.
          eexists;split;[reflexivity|split;[repeat split;reflexivity|]].
          intros j InJ;cbn in InJ;repeat destruct InJ as[<-|InJ];try contradiction;reflexivity.
     * cbn[step evalE evalBin bind setLoc locals Nat.eqb]in Run;injection Run as Signal Output;subst signal final.
       eexists;split;[reflexivity|split;[repeat split;reflexivity|]].
       intros j InJ;cbn in InJ;repeat destruct InJ as[<-|InJ];try contradiction;reflexivity.
Qed.
End AguaLFrontUniversePutIteration.
Print Assumptions AguaLFrontUniversePutIteration.universe_put_iteration.
