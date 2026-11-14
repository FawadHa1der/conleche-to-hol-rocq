(** Ordinary call execution of the verified character decoder in the
    actual UTF8 validator; helper contracts are derived from exact lookup. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontUtf8CharCode
  AguaLFrontUtf8CharModel AguaLFrontUtf8CharExecution AguaLFrontUtf8ValidCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontUtf8CharCode
  AguaLFrontUtf8CharModel AguaLFrontUtf8CharExecution AguaLFrontUtf8ValidCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUtf8ValidTail.
Definition Utf8CharContract p name:=forall fuel state index ending values final,
  invoke p(exec p fuel)name[index;ending]state=Ok(values,final) ->
  values=[fst(utf8CharModel(heap state)index ending);snd(utf8CharModel(heap state)index ending)] /\ final=state.
Lemma utf8_char_contract p name : lookup p name=Some exactUtf8Char -> Utf8CharContract p name.
Proof. intros Lookup fuel state index ending values final;apply utf8_char_invoke;exact Lookup. Qed.
Local Opaque word byte U W B UB add sub eqb utf8CharModel.
Ltac reduce_tail Run:=cbn[step evalC evalE evalCmp evalArgs evalBin bind setLocs setLoc hd tl locals heap Nat.eqb]in Run.
Theorem utf8_valid_tail p fuel name s signal final : Utf8CharContract p name ->
  step p(exec p fuel)(utf8ValidTail name)s=Ok(signal,final) ->
  heap final=heap s /\ locals final 1=locals s 1 /\
  match utf8ValidTailModel(heap s)(locals s 0)(locals s 1)with
  |ValidDone value=>signal=Returned[value]
  |ValidNext next=>signal=Normal /\ locals final 0=next end.
Proof.
  intros Char Run;unfold utf8ValidTail in Run;reduce_tail Run;unfold utf8ValidTailModel.
  destruct(U(locals s 0)<?U(locals s 1))eqn:Before;cbn[bind]in Run.
  - destruct(invoke p(exec p fuel)name[locals s 0;locals s 1]s)as[[values mid]|error]eqn:Call;
      cbn[bind]in Run;[|discriminate].
    destruct(Char fuel s(locals s 0)(locals s 1)values mid Call)as[Values Same];subst values mid;reduce_tail Run.
    destruct(eqb(snd(utf8CharModel(heap s)(locals s 0)(locals s 1)))(W 0));reduce_tail Run;
      injection Run as Signal State;subst signal final;repeat split;reflexivity.
  - injection Run as Signal State;subst signal final;repeat split;reflexivity.
Qed.
Print Assumptions utf8_valid_tail.
End AguaLFrontUtf8ValidTail.
