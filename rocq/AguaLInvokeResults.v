(** Successful real calls have a unique result at every sufficient fuel,
    and a read-only call can be re-expressed with the original caller locals. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import AguaL AguaLFuel.
Import AguaL AguaLFuel.
Unset Implicit Arguments.
Module AguaLInvokeResults.
Theorem invoke_success_unique p first second name args s values final other ending:
 invoke p(exec p first)name args s=Ok(values,final)->
 invoke p(exec p second)name args s=Ok(other,ending)->values=other/\final=ending.
Proof.
 intros First Second.
 pose proof(@invoke_extends p(exec p first)(exec p(Nat.max first second))
 (fun c st result=>@exec_success_more p first(Nat.max first second)c st result(Nat.le_max_l first second))
 name args s(values,final)First)as A.
 pose proof(@invoke_extends p(exec p second)(exec p(Nat.max first second))
 (fun c st result=>@exec_success_more p second(Nat.max first second)c st result(Nat.le_max_r first second))
 name args s(other,ending)Second)as B.
 rewrite A in B;injection B as Values Final;auto.
Qed.
Theorem invoke_read_only_reframe p k name args s ls values:
 invoke p k name args(State(heap s)ls)=Ok(values,State(heap s)ls)->
 invoke p k name args s=Ok(values,s).
Proof.
 unfold invoke;cbn[heap];destruct(lookup p name)as[fd|];[|discriminate].
 destruct(k(body fd)(State(heap s)(localsInit args)))as[[signal final]|error];cbn[bind];[|discriminate].
 intro Run;injection Run as Values Heap;rewrite Values,Heap;destruct s;reflexivity.
Qed.
End AguaLInvokeResults.
Print Assumptions AguaLInvokeResults.invoke_success_unique.
