(** The original front_run control always returns exactly one word.
    This excludes treating a missing frontend return as successful zero. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontRunCode
 AguaLFrontRunIteration AguaLFrontRunInitialization.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontRunCode AguaLFrontRunIteration AguaLFrontRunInitialization.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontRunResultShape.
Local Opaque U W add eqb invoke exec.
Lemma iteration p k name s signal final:
 step p k(frontRunIteration name)s=Ok(signal,final)->
 signal=Normal\/exists value,signal=Returned[value].
Proof.
 intro Run;unfold frontRunIteration in Run;cbn[step evalArgs evalE bind]in Run.
 destruct(invoke p k name[locals s 0]s)as[[values middle]|error]eqn:Call;cbn[bind]in Run;[|discriminate].
 cbn[step evalC evalCmp evalE evalBin bind setLocs setLoc locals Nat.eqb hd tl]in Run.
 repeat match type of Run with
 |context[if ?test then _ else _]=>destruct test eqn:?;cbn[step evalC evalCmp evalE evalBin bind setLocs setLoc locals Nat.eqb hd tl]in Run
 end.
 all:injection Run as Signal Final;subst signal;first[left;reflexivity|right;eexists;reflexivity].
Qed.
Lemma loop p fuel name:forall s signal final,
 exec p fuel(frontRunLoop name)s=Ok(signal,final)->
 signal=Normal\/exists value,signal=Returned[value].
Proof.
 induction fuel as[|fuel IH];intros s signal final Run;[discriminate|].
 rewrite front_run_loop_unfold in Run.
 destruct(U(locals s 0)<?U(W(Z.of_nat(List.length(bytes(heap s)243)))))eqn:Inside.
 - destruct(step p(exec p fuel)(frontRunIteration name)s)as[[sig middle]|error]eqn:Body;cbn[bind]in Run;[|discriminate].
   destruct(iteration p(exec p fuel)name s sig middle Body)as[Normal|[value Returned]].
   + subst sig;eapply IH;exact Run.
   + subst sig;injection Run as Signal Final;subst signal;right;exists value;reflexivity.
 - injection Run as Signal Final;subst signal;left;reflexivity.
Qed.
Lemma tail p fuel name s signal final:
 step p(exec p fuel)(frontRunTail name)s=Ok(signal,final)->
 exists value,signal=Returned[value].
Proof.
 intro Run.
 change(bind(exec p(Datatypes.S fuel)(frontRunLoop name)s)
 (fun result=>let '(sig,middle):=result in match sig with Normal=>Ok(Returned[W 0],middle)|_=>Ok(sig,middle)end)=Ok(signal,final))in Run.
 destruct(exec p(Datatypes.S fuel)(frontRunLoop name)s)as[[sig middle]|error]eqn:Loop;cbn[bind]in Run;[|discriminate].
 destruct(loop p(Datatypes.S fuel)name s sig middle Loop)as[Normal|[value Returned]].
 - subst sig;injection Run as Signal Final;subst signal;exists(W 0);reflexivity.
 - subst sig;injection Run as Signal Final;subst signal;exists value;reflexivity.
Qed.
Theorem invocation p fuel name initName lineName s values final:
 lookup p name=Some(exactFrontRun initName lineName)->
 invoke p(exec p fuel)name[]s=Ok(values,final)->exists value,values=[value].
Proof.
 intros Lookup Run;destruct(front_run_initialization p fuel name initName lineName s values final Lookup Run)
 as[k[initValues[ready[signal[last[Fuel[Init[Tail[Values Final]]]]]]]]].
 destruct(tail p k lineName(setLocs ready[1%nat]initValues)signal last Tail)as[value Signal].
 exists value;rewrite Values,Signal;reflexivity.
Qed.
End AguaLFrontRunResultShape.
Print Assumptions AguaLFrontRunResultShape.invocation.
