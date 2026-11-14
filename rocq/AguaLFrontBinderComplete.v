(** Opening-quote safety and actual finite execution of scan_binder_info,
    including all four ordered alternatives and ordinary lexical failure. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLByteCommand
 AguaLFrontMatchCode AguaLFrontMatchSafe AguaLFrontBinderCode AguaLFrontBinderChoices
 AguaLFrontBinderExecution AguaLFrontBinderTriesComplete.
Import ListNotations X64Words X64CompilerBin AguaL AguaLByteCommand AguaLFrontMatchCode
 AguaLFrontMatchSafe AguaLFrontBinderCode AguaLFrontBinderChoices
 AguaLFrontBinderExecution AguaLFrontBinderTriesComplete.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontBinderComplete.
Local Opaque word byte U W B UB add eqb.
Theorem binder_body_complete p fuel name s:
 lookup p name=Some(exactMatch wordLiteralBytes) ->(15<fuel)%nat ->
 exists q t,step p(exec p fuel)(binderBody name)s=Ok(q,t).
Proof.
 intros Lookup Enough;unfold binderBody,binderGuard;cbn[step evalC evalCmp evalE bind].
 destruct(U(locals s 0%nat)<?U(len8(heap s)243))eqn:Inside;cbn[bind].
 - apply Z.ltb_lt in Inside;pose proof(len8_no_larger(heap s)243);pose proof(U_range(locals s 0%nat)).
   destruct(@getZ_exists_bound _ (bytes(heap s)243)(U(locals s 0%nat))ltac:(lia))as[value Read].
   unfold ld8,mapResult,checked;rewrite Read;cbn[bind].
   destruct(eqb(W(UB value))(W 34));cbn[bind].
   + destruct(binder_tries_complete p fuel name binderCases s Lookup(binder_cases_ready fuel Enough))as[q[t Run]].
     destruct(binder_tries p fuel name binderCases s q t Lookup Run)as[Signal Heap].
     rewrite Run,Signal;cbn[bind];eauto.
   + cbn[step evalArgs evalE bind];eauto.
 - cbn[step evalArgs evalE bind];eauto.
Qed.
Theorem binder_complete p fuel name matchName s index:
 lookup p name=Some(exactBinder matchName) ->lookup p matchName=Some(exactMatch wordLiteralBytes) ->
 (16<fuel)%nat ->invoke p(exec p fuel)name[index]s=Ok([binderValue(heap s)index],s).
Proof.
 intros Lookup Match Enough;destruct fuel as[|fuel];[lia|].
 destruct(binder_body_complete p fuel matchName(State(heap s)(localsInit[index]))Match ltac:(lia))as[q[t Run]].
 destruct(binder_body p fuel matchName(State(heap s)(localsInit[index]))q t Match Run)as[Signal Heap].
 subst q;unfold invoke;rewrite Lookup.
 change(bind(step p(exec p fuel)(binderBody matchName)(State(heap s)(localsInit[index])))
  (fun result=>let '(signal,last):=result in Ok(retVal signal,State(heap last)(locals s)))=
  Ok([binderValue(heap s)index],s)).
 rewrite Run;cbn[bind retVal heap locals localsInit nth];rewrite Heap;destruct s;reflexivity.
Qed.
End AguaLFrontBinderComplete.
Print Assumptions AguaLFrontBinderComplete.binder_complete.
