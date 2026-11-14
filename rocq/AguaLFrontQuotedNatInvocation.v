(** The actual quoted-number validator always completes with two call
    levels. No input bounds or prior successful call are required. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontSkipCode
 AguaLFrontQuotedNatCode AguaLFrontQuotedNatComplete.
Import ListNotations X64Words AguaL AguaLFrontSkipCode AguaLFrontQuotedNatCode AguaLFrontQuotedNatComplete.
Unset Implicit Arguments.
Module AguaLFrontQuotedNatInvocation.
Theorem quoted_nat_complete p fuel name digitsName s index:
 lookup p name=Some(exactQuotedNat digitsName) ->lookup p digitsName=Some(exactSkip decimalClasses) ->
 invoke p(exec p(Datatypes.S(Datatypes.S fuel)))name[index]s=Ok([quotedNatValue(heap s)index],s).
Proof.
 intros Name Digits;destruct(quoted_nat_body_complete p fuel digitsName(State(heap s)(localsInit[index]))Digits)
 as[t[Body Memory]].
 unfold invoke;rewrite Name.
 change(bind(step p(exec p(Datatypes.S fuel))(quotedNatBody digitsName)(State(heap s)(localsInit[index])))
 (fun result=>let '(signal,last):=result in Ok(retVal signal,State(heap last)(locals s)))=
 Ok([quotedNatValue(heap s)index],s)).
 rewrite Body;cbn[bind retVal locals localsInit nth];rewrite Memory;destruct s;reflexivity.
Qed.
End AguaLFrontQuotedNatInvocation.
Print Assumptions AguaLFrontQuotedNatInvocation.quoted_nat_complete.
