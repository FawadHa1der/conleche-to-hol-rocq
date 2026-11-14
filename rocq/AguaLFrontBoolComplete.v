(** Constructed execution for scan_bool, including both literal comparisons
    and the distinct successful-false and lexical-failure outcomes. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontMatchCode
 AguaLFrontMatchTotal AguaLFrontMatchInvocation AguaLFrontBoolCode AguaLFrontBoolExecution.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontMatchCode
 AguaLFrontMatchTotal AguaLFrontMatchInvocation AguaLFrontBoolCode AguaLFrontBoolExecution.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontBoolComplete.
Local Opaque word byte U W B UB add eqb matchValue.
Theorem bool_body_complete p fuel name s:
 lookup p name=Some(exactMatch boolLiteralBytes) ->(5<fuel)%nat ->
 exists q t,step p(exec p fuel)(boolBody name)s=Ok(q,t).
Proof.
 intros Lookup Enough;unfold boolBody;cbn[step evalArgs evalE bind].
 rewrite(match_complete p fuel name boolLiteralBytes s(locals s 0%nat)(W 0)(W 4)
  Lookup ltac:(change(0+4<=9);lia)ltac:(change(4<fuel)%nat;lia)).
 cbn[step evalC evalCmp evalArgs evalE evalBin bind setLocs setLoc locals heap Nat.eqb hd tl].
 destruct(negb(eqb(matchValue(heap s)boolLiteralBytes(locals s 0%nat)(W 0)(W 4)(W 0))(W 0)));
 cbn[step evalArgs evalE evalBin bind setLoc locals Nat.eqb hd tl];[eauto|].
 set(after:=setLoc s 1(matchValue(heap s)boolLiteralBytes(locals s 0%nat)(W 0)(W 4)(W 0))).
 rewrite(match_complete p fuel name boolLiteralBytes after(locals s 0%nat)(W 4)(W 5)
  Lookup ltac:(change(4+5<=9);lia)ltac:(change(5<fuel)%nat;lia)).
 unfold after;cbn[heap setLocs setLoc locals hd tl Nat.eqb].
 cbn[step evalC evalCmp evalArgs evalE evalBin bind setLoc locals Nat.eqb hd tl].
 destruct(negb(eqb(matchValue(heap s)boolLiteralBytes(locals s 0%nat)(W 4)(W 5)(W 0))(W 0)));
 cbn[step evalArgs evalE evalBin bind setLoc locals Nat.eqb hd tl];eauto.
Qed.
Theorem bool_complete p fuel name matchName s index:
 lookup p name=Some(exactBool matchName) ->lookup p matchName=Some(exactMatch boolLiteralBytes) ->
 (6<fuel)%nat ->
 invoke p(exec p fuel)name[index]s=Ok(boolValue(heap s)index,s).
Proof.
 intros Lookup Match Enough;destruct fuel as[|fuel];[lia|].
 destruct(bool_body_complete p fuel matchName(State(heap s)(localsInit[index]))Match ltac:(lia))as[q[t Run]].
 destruct(bool_body p fuel matchName(State(heap s)(localsInit[index]))q t Match Run)as[Signal Heap].
 subst q;unfold invoke;rewrite Lookup.
 change(bind(step p(exec p fuel)(boolBody matchName)(State(heap s)(localsInit[index])))
  (fun result=>let '(signal,last):=result in Ok(retVal signal,State(heap last)(locals s)))=
  Ok(boolValue(heap s)index,s)).
 rewrite Run;cbn[bind retVal heap locals localsInit nth];rewrite Heap;destruct s;reflexivity.
Qed.
End AguaLFrontBoolComplete.
Print Assumptions AguaLFrontBoolComplete.bool_complete.
