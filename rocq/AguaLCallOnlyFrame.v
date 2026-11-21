(** A wrapper with only local control and checked calls composes the exact
    heap relation of its actual callees. The contracts are later discharged
    by concrete callee-closed source footprint proofs. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import AguaL AguaLStage AguaLBceState AguaLHeapReadOnly.
Import ListNotations AguaL AguaLStage AguaLBceState AguaLHeapReadOnly.
Unset Implicit Arguments.
Module AguaLCallOnlyFrame.
Fixpoint callOnlyb(calls:string->bool)c:=match c with
 |Skip|Assign _ _|Break|Return _|Stop _=>true
 |Seq a b|Ite _ a b=>callOnlyb calls a&&callOnlyb calls b
 |Call _ name _=>calls name
 |_=>false end.
Theorem call_only_step_frame(R:mem->mem->Prop)calls p k:
 (forall m,R m m)->(forall a b c,R a b->R b c->R a c)->
 (forall name args s values final,calls name=true->invoke p k name args s=Ok(values,final)->R(heap s)(heap final))->
 forall c s r final,callOnlyb calls c=true->step p k c s=Ok(r,final)->R(heap s)(heap final).
Proof.
 intros Refl Trans Calls c;induction c;intros initial r final Safe Run;cbn[callOnlyb]in Safe;try discriminate;cbn[step]in Run.
 - injection Run as Signal State;subst r final;apply Refl.
 - read_eval Run;injection Run as Signal State;subst r final;apply Refl.
 - apply andb_true_iff in Safe as[A B].
   destruct(step p k c1 initial)as[[signal mid]|error]eqn:First;cbn[bind]in Run;[|discriminate].
   pose proof(IHc1 initial signal mid A First)as Frame;destruct signal.
   + apply Trans with(b:=heap mid);[exact Frame|eapply IHc2;eassumption].
   + injection Run as Signal State;subst r final;exact Frame.
   + injection Run as Signal State;subst r final;exact Frame.
 - apply andb_true_iff in Safe as[A B];read_eval Run;destruct b;[eapply IHc1|eapply IHc2];eassumption.
 - injection Run as Signal State;subst r final;apply Refl.
 - read_eval Run;injection Run as Signal State;subst r final;apply Refl.
 - read_eval Run;destruct(invoke p k s l1 initial)as[[values middle]|error]eqn:Call;cbn[bind]in Run;[|discriminate].
   injection Run as Signal State;subst r final;rewrite setLocs_heap;eapply Calls;eassumption.
 - read_eval Run;discriminate.
Qed.
Theorem call_only_invoke_frame(R:mem->mem->Prop)calls p fuel name fd args s values final:
 (forall m,R m m)->(forall a b c,R a b->R b c->R a c)->
 (forall callee actual before result after,calls callee=true->
 invoke p(exec p fuel)callee actual before=Ok(result,after)->R(heap before)(heap after))->
 lookup p name=Some fd->callOnlyb calls(body fd)=true->
 invoke p(exec p(S fuel))name args s=Ok(values,final)->R(heap s)(heap final).
Proof.
 intros Refl Trans Calls Lookup Safe Run;apply invoke_body with(fd:=fd)in Run;[|exact Lookup].
 destruct Run as[r[last[Body[Values Output]]]];subst final.
 exact(call_only_step_frame R calls p(exec p fuel)Refl Trans Calls(body fd)(State(heap s)(localsInit args))r last Safe Body).
Qed.
End AguaLCallOnlyFrame.
Print Assumptions AguaLCallOnlyFrame.call_only_invoke_frame.
