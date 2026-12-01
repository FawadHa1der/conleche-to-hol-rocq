(** Changing only caller locals leaves the actual invoked body and result heap
    unchanged; the interpreter restores precisely the new caller locals. *)
From ConLeche Require Import AguaL.
Import AguaL.
Unset Implicit Arguments.
Module AguaLInvokeCallerFrame.
Theorem invoke_caller_frame p k name args before after values final:
 heap after=heap before->invoke p k name args before=Ok(values,final)->
 invoke p k name args after=Ok(values,State(heap final)(locals after)).
Proof.
 intros Heap;unfold invoke;destruct(lookup p name)as[fd|];[|discriminate].
 rewrite Heap;destruct(k(body fd)(State(heap before)(localsInit args)))as[[signal result]|error];cbn[bind];[|discriminate].
 intro Run;injection Run as Values Final;subst values final;reflexivity.
Qed.
End AguaLInvokeCallerFrame.
Print Assumptions AguaLInvokeCallerFrame.invoke_caller_frame.
