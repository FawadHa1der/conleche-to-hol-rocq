(** Complete actual apply_rec result/error equation.  Each selected helper
    is the real interpreter invocation at the correct smaller fuel. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontApplyRecCode AguaLFrontApplyRecDispatch.
Import ListNotations X64Words AguaL AguaLFrontApplyRecCode AguaLFrontApplyRecDispatch.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontApplyRecExecution.
Definition ignoreValues(r:result(list word*state)):=
 match r with Error e=>Error e|Ok(_,after)=>Ok([W 0],after)end.
Definition applyRecRun p k strName numName levelName pl idx a c d s :=
 if U pl=?0 then Error(Aborted(W 0))else
 if U pl=?7 then Ok([W 0],s)else
 if (U idx=?U applyRecNone)||(U a=?U applyRecNone)then Error(Aborted applyRecLong)else
 if U pl=?1 then ignoreValues(invoke p k strName[idx;a;c;d]s)else
 if (U c=?U applyRecNone)&&((U pl=?2)||((U pl=?4)||(U pl=?5)))then Error(Aborted applyRecLong)else
 if U pl=?2 then ignoreValues(invoke p k numName[idx;a;c]s)else
 ignoreValues(invoke p k levelName[idx;sub pl(W 2);a;c]s).
Local Opaque U W word byte.
Lemma call_zero_restore p k name args s ls :
 (r<-callZero p k name args(State(heap s)ls);;
  let '(signal,after):=r in Ok(retVal signal,State(heap after)(locals s)))=
 ignoreValues(invoke p k name args s).
Proof.
 unfold callZero,ignoreValues,invoke;cbn[heap].
 destruct(lookup p name)as[fd|];[|reflexivity].
 destruct(k(body fd)(State(heap s)(localsInit args)))as[[signal after]|error];cbn[bind setLoc heap retVal];reflexivity.
Qed.
Local Opaque callZero.
Theorem apply_rec_invoke p fuel name strName numName levelName s pl idx a c d :
 lookup p name=Some(exactApplyRec strName numName levelName) ->
 invoke p(exec p(Datatypes.S fuel))name[pl;idx;a;c;d]s=
 applyRecRun p(exec p fuel)strName numName levelName pl idx a c d s.
Proof.
 intro Lookup.
 change(match lookup p name with
 |None=>Error(NoFunction name)
 |Some fd=>r<-exec p(Datatypes.S fuel)(body fd)(State(heap s)(localsInit[pl;idx;a;c;d]));;
 let '(signal,after):=r in Ok(retVal signal,State(heap after)(locals s))end=
 applyRecRun p(exec p fuel)strName numName levelName pl idx a c d s).
 rewrite Lookup;cbn[exactApplyRec body exec];rewrite apply_rec_dispatch.
 unfold applyRecDispatch,applyRecRun;cbn[locals localsInit nth].
 repeat match goal with |-context[if ?test then _ else _]=>destruct test eqn:?;cbn[bind orb andb retVal heap]end.
 all:try discriminate;try apply call_zero_restore;destruct s;reflexivity.
Qed.
Print Assumptions apply_rec_invoke.
End AguaLFrontApplyRecExecution.
