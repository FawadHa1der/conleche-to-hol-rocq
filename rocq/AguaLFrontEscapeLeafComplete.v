(** Actual bounded input and hexadecimal-digit leaf calls execute on
    every reached argument, including zero/default and rejected results. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLByteCommand AguaLFrontByteIn AguaLFrontHexValue.
Import ListNotations X64Words AguaL AguaLByteCommand AguaLFrontByteIn AguaLFrontHexValue.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontEscapeLeafComplete.
Local Opaque word byte U W B UB sub.
Theorem front_byte_body_complete p k s:
 U(locals s 1%nat)<=Z.of_nat(List.length(bytes(heap s)243)) ->
 step p k frontByteInBody s=Ok(Returned[frontByteAt(heap s)(locals s 1%nat)(locals s 0%nat)],s).
Proof.
 intro Bound;unfold frontByteInBody,frontByteAt;cbn[step evalC evalE evalCmp evalArgs bind].
 destruct(U(locals s 0%nat)<?U(locals s 1%nat))eqn:Inside;cbn[bind];[|reflexivity].
 apply Z.ltb_lt in Inside;pose proof(U_range(locals s 0%nat)).
 destruct(@getZ_exists_bound _ (bytes(heap s)243)(U(locals s 0%nat))ltac:(lia))as[value Read].
 unfold ld8,mapResult,checked,getD;rewrite Read;reflexivity.
Qed.
Theorem front_byte_complete p fuel name s index ending:
 lookup p name=Some exactFrontByteIn ->U ending<=Z.of_nat(List.length(bytes(heap s)243)) ->
 invoke p(exec p(Datatypes.S fuel))name[index;ending]s=Ok([frontByteAt(heap s)ending index],s).
Proof.
 intros Name Bound;unfold invoke;rewrite Name.
 change(bind(step p(exec p fuel)frontByteInBody(State(heap s)(localsInit[index;ending])))
 (fun result=>let '(signal,last):=result in Ok(retVal signal,State(heap last)(locals s)))=
 Ok([frontByteAt(heap s)ending index],s)).
 rewrite front_byte_body_complete by exact Bound;cbn[bind retVal heap locals localsInit hd tl Nat.eqb];destruct s;reflexivity.
Qed.
Theorem front_hex_value_complete p fuel name s cp:
 lookup p name=Some exactFrontHexValue ->
 invoke p(exec p(Datatypes.S fuel))name[cp]s=Ok(frontHexResult(frontHexNibble cp),s).
Proof.
 intro Name;unfold invoke;rewrite Name.
 change(bind(step p(exec p fuel)frontHexValueBody(State(heap s)(localsInit[cp])))
 (fun result=>let '(signal,last):=result in Ok(retVal signal,State(heap last)(locals s)))=
 Ok(frontHexResult(frontHexNibble cp),s)).
 rewrite front_hex_value_body;cbn[bind retVal heap locals localsInit hd tl Nat.eqb];destruct s;reflexivity.
Qed.
End AguaLFrontEscapeLeafComplete.
Print Assumptions AguaLFrontEscapeLeafComplete.front_byte_complete.
Print Assumptions AguaLFrontEscapeLeafComplete.front_hex_value_complete.
