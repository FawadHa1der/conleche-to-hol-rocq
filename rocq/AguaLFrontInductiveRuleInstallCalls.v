(** The original rule installer exposes both checked raw ID loads and its
    actual lookup invocations, followed by the actual eleven stores. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontInductiveRuleInstallCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontInductiveRuleInstallCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRuleInstallCalls.
Local Opaque U W add invoke exec ld64 indRuleStores.
Theorem ind_rule_body_calls p fuel s signal final:
 step p(exec p fuel)indRuleBody s=Ok(signal,final)->
 exists n nameValues named ty exprValues typed,
 ld64(heap s)(tier0 71)(locals s 1)=Ok n/\
 invoke p(exec p fuel)"name_get"[n]s=Ok(nameValues,named)/\
 ld64(heap(setLocs named[2%nat]nameValues))(tier0 71)(add(locals(setLocs named[2%nat]nameValues)1)(W 2))=Ok ty/\
 invoke p(exec p fuel)"expr_get"[ty](setLocs named[2%nat]nameValues)=Ok(exprValues,typed)/\
 step p(exec p fuel)indRuleStores(setLocs typed[3%nat]exprValues)=Ok(signal,final).
Proof.
 intro Run;unfold indRuleBody in Run;cbn[step evalArgs evalE evalBin bind]in Run.
 destruct(ld64(heap s)(tier0 71)(locals s 1))as[n|error]eqn:N;cbn[bind]in Run;[|discriminate].
 destruct(invoke p(exec p fuel)"name_get"[n]s)as[[nameValues named]|error]eqn:Name;cbn[bind]in Run;[|discriminate].
 destruct(ld64(heap(setLocs named[2%nat]nameValues))(tier0 71)(add(locals(setLocs named[2%nat]nameValues)1)(W 2)))as[ty|error]eqn:T;cbn[bind]in Run;[|discriminate].
 destruct(invoke p(exec p fuel)"expr_get"[ty](setLocs named[2%nat]nameValues))as[[exprValues typed]|error]eqn:Ty;cbn[bind]in Run;[|discriminate].
 exists n,nameValues,named,ty,exprValues,typed;repeat split;assumption.
Qed.
End AguaLFrontInductiveRuleInstallCalls.
Print Assumptions AguaLFrontInductiveRuleInstallCalls.ind_rule_body_calls.
