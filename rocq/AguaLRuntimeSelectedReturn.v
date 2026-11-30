(** A selected branch that returns cannot execute the following tail.
    The postcondition may record exact allocation growth and readback. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64Words AguaL.
Import X64Words AguaL.
Unset Implicit Arguments.
Module AguaLRuntimeSelectedReturn.
Theorem runtime_selected_return p k test branch tail s signal final(P:state->list word->Prop):
 evalC test s=Ok true->
 (forall result after,step p k branch s=Ok(result,after)->exists values,result=Returned values/\P after values)->
 step p k(Seq(Ite test branch Skip)tail)s=Ok(signal,final)->
 exists values,signal=Returned values/\P final values.
Proof.
 intros Selected Branch Run;cbn[step]in Run;rewrite Selected in Run;cbn[bind]in Run.
 destruct(step p k branch s)as[[result after]|error]eqn:Call;cbn[bind]in Run;[|discriminate Run].
 destruct(Branch result after eq_refl)as[values[Result Post]];subst result;cbn[bind]in Run.
 injection Run as Signal Final;subst signal final;exists values;auto.
Qed.
Theorem runtime_call_sequence p k xs name args tail s actual signal final:
 evalArgs args s=Ok actual->step p k(Seq(Call xs name args)tail)s=Ok(signal,final)->
 exists values after,invoke p k name actual s=Ok(values,after)/\step p k tail(setLocs after xs values)=Ok(signal,final).
Proof.
 intros Arguments Run;cbn[step]in Run;rewrite Arguments in Run;cbn[bind]in Run.
 destruct(invoke p k name actual s)as[[values after]|error]eqn:Call;cbn[bind]in Run;[|discriminate Run].
 exists values,after;split;[reflexivity|exact Run].
Qed.
Theorem runtime_skip_branch p k test branch tail s signal final:
 evalC test s=Ok false->step p k(Seq(Ite test branch Skip)tail)s=Ok(signal,final)->step p k tail s=Ok(signal,final).
Proof. intros Selected Run;cbn[step]in Run;rewrite Selected in Run;exact Run. Qed.
Theorem runtime_immediate_return p k test args tail s values signal final:
 evalC test s=Ok true->evalArgs args s=Ok values->
 step p k(Seq(Ite test(Return args)Skip)tail)s=Ok(signal,final)->signal=Returned values/\final=s.
Proof.
 intros Selected Values Run;cbn[step]in Run;rewrite Selected in Run;cbn[bind]in Run;rewrite Values in Run;cbn[bind]in Run.
 injection Run as Signal Final;auto.
Qed.
End AguaLRuntimeSelectedReturn.
Print Assumptions AguaLRuntimeSelectedReturn.runtime_selected_return.
