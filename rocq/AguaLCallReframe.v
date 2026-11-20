(** Exact restoration of caller locals across real calls. These equations
    normalize nested frontend calls without assuming any call succeeds. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL.
Import ListNotations X64Words AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLCallReframe.
Definition firstCallResult(r:result(list word*state)):=match r with
 |Error e=>Error e|Ok(values,after)=>Ok([hd(W 0)values],after)end.
Lemma call_first_restore p k name args s ls:
 (r<-invoke p k name args(State(heap s)ls);;
 let '(values,after):=r in Ok([hd(W 0)values],State(heap after)(locals s)))=
 firstCallResult(invoke p k name args s).
Proof.
 unfold invoke,firstCallResult;cbn[heap];destruct(lookup p name)as[fd|];[|reflexivity].
 destruct(k(body fd)(State(heap s)(localsInit args)))as[[signal after]|error];reflexivity.
Qed.
Lemma call_heap_continuation A p k name args s ls(next:list word->mem->result A):
 (r<-invoke p k name args(State(heap s)ls);;let '(values,after):=r in next values(heap after))=
 (r<-invoke p k name args s;;let '(values,after):=r in next values(heap after)).
Proof.
 unfold invoke;cbn[heap];destruct(lookup p name)as[fd|];[|reflexivity].
 destruct(k(body fd)(State(heap s)(localsInit args)))as[[signal after]|error];reflexivity.
Qed.
Lemma call_restored_bind A p k name args s(next:list word->state->result A):
 (r<-invoke p k name args s;;let '(values,after):=r in next values(State(heap after)(locals s)))=
 (r<-invoke p k name args s;;let '(values,after):=r in next values after).
Proof.
 unfold invoke;destruct(lookup p name)as[fd|];[|reflexivity].
 destruct(k(body fd)(State(heap s)(localsInit args)))as[[signal after]|error];reflexivity.
Qed.
End AguaLCallReframe.
Print Assumptions AguaLCallReframe.call_heap_continuation.
