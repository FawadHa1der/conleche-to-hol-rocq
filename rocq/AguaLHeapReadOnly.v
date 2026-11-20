(** Successful execution of a call-free read-only statement preserves the heap.
    Assignments and all checked read expressions retain their actual semantics. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import AguaL AguaLStage.
Import ListNotations AguaL AguaLStage.
Unset Implicit Arguments.
Module AguaLHeapReadOnly.
Fixpoint heapReadOnlyb c:=match c with
 |Skip|Assign _ _|Break|Return _|Stop _=>true
 |Seq a b|Ite _ a b=>heapReadOnlyb a&&heapReadOnlyb b
 |_=>false end.
Ltac read_eval Run:=repeat match type of Run with
 |context[evalE ?e ?s]=>destruct(evalE e s)as[?|?]eqn:?;cbn[bind]in Run;try discriminate
 |context[evalArgs ?es ?s]=>destruct(evalArgs es s)as[?|?]eqn:?;cbn[bind]in Run;try discriminate
 |context[evalC ?c ?s]=>destruct(evalC c s)as[?|?]eqn:?;cbn[bind]in Run;try discriminate
 end.
Theorem heap_read_only_step p k c s r final:heapReadOnlyb c=true->step p k c s=Ok(r,final)->heap final=heap s.
Proof.
 revert s r final;induction c;intros initial r final Safe Run;cbn[heapReadOnlyb]in Safe;try discriminate;cbn[step]in Run.
 - injection Run as Signal State;subst r final;reflexivity.
 - read_eval Run;injection Run as Signal State;subst r final;reflexivity.
 - apply andb_true_iff in Safe as[A B].
   destruct(step p k c1 initial)as[[signal mid]|error]eqn:First;cbn[bind]in Run;[|discriminate].
   pose proof(IHc1 initial signal mid A First)as Heap;destruct signal.
   + rewrite(IHc2 mid r final B Run);exact Heap.
   + injection Run as Signal State;subst r final;exact Heap.
   + injection Run as Signal State;subst r final;exact Heap.
 - apply andb_true_iff in Safe as[A B];read_eval Run;destruct b;[eapply IHc1|eapply IHc2];eassumption.
 - injection Run as Signal State;subst r final;reflexivity.
 - read_eval Run;injection Run as Signal State;subst r final;reflexivity.
 - read_eval Run;discriminate.
Qed.
Theorem heap_read_only_invoke p fuel name fd args s values final:
 lookup p name=Some fd->heapReadOnlyb(body fd)=true->
 invoke p(exec p fuel)name args s=Ok(values,final)->final=s.
Proof.
 intros Lookup Safe Run;apply invoke_body with(fd:=fd)in Run;[|exact Lookup].
 destruct Run as[r[last[Body[Values Output]]]];destruct fuel as[|fuel];[discriminate|].
 pose proof(heap_read_only_step p(exec p fuel)(body fd)(State(heap s)(localsInit args))r last Safe Body)as Heap.
 subst final;cbn[heap]in Heap;rewrite Heap;destruct s;reflexivity.
Qed.
End AguaLHeapReadOnly.
Print Assumptions AguaLHeapReadOnly.heap_read_only_invoke.
