(** Every successful finite execution of the actual unconditional while
    loop returns the computed parameter slice and preserves its fixed locals. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontParamPutCode AguaLFrontParamPutModel
 AguaLFrontParamPutWrites AguaLFrontParamPutNumber AguaLFrontParamPutIteration.
Import ListNotations X64Words AguaL AguaLFrontParamPutCode AguaLFrontParamPutModel
 AguaLFrontParamPutWrites AguaLFrontParamPutNumber AguaLFrontParamPutIteration.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontParamPutLoop.
Local Opaque U W add paramPutIteration paramPutNext.
Theorem param_put_loop p numName digitsName readName getName findName:
 ParamPutLookups p numName digitsName readName getName findName->
 forall fuel s signal final,
 exec p fuel(paramPutLoop numName readName getName)s=Ok(signal,final)->
 exists count,signal=Returned[locals s 2;count] /\
 paramPutFuel fuel(heap s)(locals s 2)(locals s 1)(locals s 3)=Some(count,heap final) /\
 ParamPutKeep s final.
Proof.
 intros Lookup fuel;induction fuel as[|fuel IH];intros s signal final Run;[discriminate|].
 cbn[exec paramPutLoop step evalC evalE evalCmp bind]in Run.
 rewrite X64Words.eqb_refl in Run;cbn[bind]in Run.
 destruct(step p(exec p fuel)(paramPutIteration numName readName getName)s)as[[r middle]|error]eqn:Iteration;
 cbn[bind]in Run;[|discriminate].
 destruct(param_put_iteration p fuel numName digitsName readName getName findName s r middle Lookup Iteration)
  as[next[Model[Result Keep]]].
 cbn[paramPutFuel];rewrite Model;destruct next as[count after|cursor count after];cbn in Result.
 - destruct Result as[Returned Memory];subst r;cbn[bind]in Run;injection Run as Signal Output;subst signal final.
   exists count;repeat split;try reflexivity;try exact Keep;rewrite Memory;reflexivity.
 - destruct Result as[Normal[Memory[Cursor Count]]];subst r;cbn[bind]in Run.
   change(exec p fuel(paramPutLoop numName readName getName)middle=Ok(signal,final))in Run.
   destruct(IH middle signal final Run)as[result[Returned[After Frame]]].
   rewrite(Keep 2%nat ltac:(simpl;auto))in Returned.
   rewrite Memory,Cursor,Count in After.
   rewrite(Keep 2%nat ltac:(simpl;auto))in After.
   exists result;split;[exact Returned|split;[exact After|]].
   intros j InJ;rewrite(Frame j InJ);apply Keep;exact InJ.
Qed.
End AguaLFrontParamPutLoop.
Print Assumptions AguaLFrontParamPutLoop.param_put_loop.
