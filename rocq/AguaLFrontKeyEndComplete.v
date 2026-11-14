(** The exact bounded key scan and guarded quote inspection terminate for
    every input word; escaped, malformed and unterminated keys return zero. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLByteCommand AguaLFrontMatchSafe
 AguaLFrontKeyEndCode AguaLFrontKeyEndExecution.
Import ListNotations X64Words AguaL AguaLByteCommand AguaLFrontMatchSafe
 AguaLFrontKeyEndCode AguaLFrontKeyEndExecution.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontKeyEndComplete.
Local Opaque U W B UB word byte len8 scanN eqb.
Theorem key_end_body_complete p k s:exists q t,step p k keyEndBody s=Ok(q,t).
Proof.
 unfold keyEndBody;cbn[step evalC evalE evalCmp evalArgs bind].
 destruct(U(len8(heap s)243)<=?U(locals s 0))eqn:Outside;cbn[bind step evalE evalArgs];[eauto|].
 cbn[src8];apply Z.leb_gt in Outside.
 assert(Before:(U(locals s 0)<=?U(len8(heap s)243))=true)by(apply Z.leb_le;lia).
 assert(Within:(U(len8(heap s)243)<=?Z.of_nat(List.length(bytes(heap s)243)))=true)
 by(apply Z.leb_le;apply len8_no_larger).
 rewrite Before,Within;cbn[andb bind step evalC evalE evalCmp setLoc locals heap Nat.eqb].
 set(ending:=W(scanN(bytes(heap s)243)keyClasses(U(locals s 0))(U(len8(heap s)243)))).
 destruct(U ending<?U(len8(heap s)243))eqn:Inside;cbn[bind step evalC evalE evalCmp].
 - apply Z.ltb_lt in Inside;pose proof(len8_no_larger(heap s)243);pose proof(U_range ending).
   destruct(@getZ_exists_bound _ (bytes(heap s)243)(U ending)ltac:(lia))as[b Read].
   unfold ld8;cbn[setLoc heap];rewrite Read;cbn[bind checked mapResult].
   destruct(eqb(W(UB b))(W 34));cbn[bind step evalArgs evalE setLoc locals Nat.eqb];eauto.
 - cbn[step evalArgs evalE bind];eauto.
Qed.
Theorem key_end_complete p fuel name s index:
 lookup p name=Some exactKeyEnd ->
 invoke p(exec p(Datatypes.S fuel))name[index]s=Ok([keyEndValue(heap s)index],s).
Proof.
 intro Lookup;destruct(key_end_body_complete p(exec p fuel)(State(heap s)(localsInit[index])))as[q[t Run]].
 destruct(key_end_body p(exec p fuel)(State(heap s)(localsInit[index]))q t Run)as[Signal Heap].
 subst q;unfold invoke;rewrite Lookup.
 change(bind(step p(exec p fuel)keyEndBody(State(heap s)(localsInit[index])))
  (fun result=>let '(signal,last):=result in Ok(retVal signal,State(heap last)(locals s)))=
  Ok([keyEndValue(heap s)index],s)).
 rewrite Run;cbn[bind retVal heap locals localsInit nth];rewrite Heap;destruct s;reflexivity.
Qed.
End AguaLFrontKeyEndComplete.
Print Assumptions AguaLFrontKeyEndComplete.key_end_complete.
