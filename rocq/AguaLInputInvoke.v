(** A complete literal-ROM call is the original input call on the projected
    memory, with the same return values and exactly restored caller locals. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import AguaL AguaLBceLoads AguaLInputSpecialization AguaLInputView AguaLInputCalls.
Import ListNotations AguaL AguaLBceLoads AguaLInputSpecialization AguaLInputView AguaLInputCalls.
Unset Implicit Arguments.
Module AguaLInputInvoke.
Definition InputSound input data rename names(original actual:stmt->state->result(AguaL.signal*state)):=forall command s signal final,
 inputCommandSafe names command=true->actual(specializeStmt input data rename command)s=Ok(signal,final)->
 original command(inputState input data s)=Ok(signal,inputState input data final).
Theorem input_invoke input data rename names source target original actual name args s returned final:
 InputClosed input data rename names source target->InputSound input data rename names original actual->
 In name names->invoke target actual(rename name)args s=Ok(returned,final)->
 invoke source original name args(inputState input data s)=Ok(returned,inputState input data final).
Proof.
 intros Closed Sound Member Run;destruct(Closed name Member)as[fd[Source[Target Safe]]].
 unfold invoke in *;rewrite Target in Run;rewrite Source.
 cbn[specializeFunction body]in Run.
 destruct(bind_ok Run)as[[signal after][Body Result]].
 pose proof(Sound(body fd)(State(heap s)(localsInit args))signal after Safe Body)as Original.
 change(original(body fd)(State(inputMemory input data(heap s))(localsInit args))=Ok(signal,inputState input data after))in Original.
 cbn[inputState heap];rewrite Original;cbn[bind].
 injection Result as Returned Final;subst returned final;reflexivity.
Qed.
End AguaLInputInvoke.
Print Assumptions AguaLInputInvoke.input_invoke.
