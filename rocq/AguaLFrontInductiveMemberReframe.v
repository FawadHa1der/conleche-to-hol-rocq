(** Exact caller-frame transport for a real invocation, preserving every
    error and deriving the restored locals from the invocation semantics. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64Words AguaL.
Import ListNotations X64Words AguaL.
Unset Implicit Arguments.
Module AguaLFrontInductiveMemberReframe.
Lemma member_invoke_reframe p k name args s ls:
 invoke p k name args(State(heap s)ls)=
 match invoke p k name args s with
 |Error e=>Error e|Ok(values,after)=>Ok(values,State(heap after)ls)end.
Proof.
 unfold invoke;cbn[heap];destruct(lookup p name)as[fd|];[|reflexivity].
 destruct(k(body fd)(State(heap s)(localsInit args)))as[[signal after]|error];reflexivity.
Qed.
End AguaLFrontInductiveMemberReframe.
