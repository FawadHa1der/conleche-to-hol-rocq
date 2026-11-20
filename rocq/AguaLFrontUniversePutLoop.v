(** Every successful finite execution of the actual unconditional while
    loop returns the computed pool slice and preserves its fixed locals. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontUniversePutCode AguaLFrontUniversePutModel
 AguaLFrontUniversePutWrites AguaLFrontUniversePutNumber AguaLFrontUniversePutIteration.
Import ListNotations X64Words AguaL AguaLFrontUniversePutCode AguaLFrontUniversePutModel
 AguaLFrontUniversePutWrites AguaLFrontUniversePutNumber AguaLFrontUniversePutIteration.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUniversePutLoop.
Local Opaque U W add universePutIteration universePutNext.
Theorem universe_put_loop p numName digitsName readName getName findName:
 UniversePutLookups p numName digitsName readName getName findName->
 forall fuel s signal final,
 exec p fuel(universePutLoop numName readName getName)s=Ok(signal,final)->
 exists count,signal=Returned[locals s 2;count] /\
 universePutFuel fuel(heap s)(locals s 2)(locals s 8)(locals s 9)(locals s 1)(locals s 3)=Some(count,heap final) /\
 UniversePutKeep s final.
Proof.
 intros Lookup fuel;induction fuel as[|fuel IH];intros s signal final Run;[discriminate|].
 cbn[exec universePutLoop step evalC evalE evalCmp bind]in Run.
 rewrite X64Words.eqb_refl in Run;cbn[bind]in Run.
 destruct(step p(exec p fuel)(universePutIteration numName readName getName)s)as[[r middle]|error]eqn:Iteration;
 cbn[bind]in Run;[|discriminate].
 destruct(universe_put_iteration p fuel numName digitsName readName getName findName s r middle Lookup Iteration)
  as[next[Model[Result Keep]]].
 cbn[universePutFuel];rewrite Model;destruct next as[count after|cursor count after];cbn in Result.
 - destruct Result as[Returned Memory];subst r;cbn[bind]in Run;injection Run as Signal Output;subst signal final.
   exists count;repeat split;try reflexivity;try exact Keep;rewrite Memory;reflexivity.
 - destruct Result as[Normal[Memory[Cursor Count]]];subst r;cbn[bind]in Run.
   change(exec p fuel(universePutLoop numName readName getName)middle=Ok(signal,final))in Run.
   destruct(IH middle signal final Run)as[result[Returned[After Frame]]].
   rewrite(Keep 2%nat ltac:(simpl;auto))in Returned.
   rewrite Memory,Cursor,Count in After.
   rewrite(Keep 2%nat ltac:(simpl;auto)),(Keep 8%nat ltac:(simpl;auto)),(Keep 9%nat ltac:(simpl;auto))in After.
   exists result;split;[exact Returned|split;[exact After|]].
   intros j InJ;rewrite(Frame j InJ);apply Keep;exact InJ.
Qed.
End AguaLFrontUniversePutLoop.
Print Assumptions AguaLFrontUniversePutLoop.universe_put_loop.
