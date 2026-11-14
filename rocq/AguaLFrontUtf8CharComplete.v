(** Actual UTF-8 character decoding executes all reached reads under its
    source interval and four-byte headroom premises. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLByteCommand
 AguaLFrontUtf8CharCode AguaLFrontUtf8CharModel AguaLFrontUtf8CharInput AguaLFrontUtf8CharExecution.
Import ListNotations X64Words X64CompilerBin AguaL AguaLByteCommand
 AguaLFrontUtf8CharCode AguaLFrontUtf8CharModel AguaLFrontUtf8CharInput AguaLFrontUtf8CharExecution.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUtf8CharComplete.
Local Opaque word byte U W B UB add sub.
Theorem utf8_char_body_exists p k s:
 U(locals s 0%nat)<U(locals s 1%nat) ->
 U(locals s 1%nat)<=Z.of_nat(List.length(bytes(heap s)243)) ->
 U(locals s 1%nat)+4<wordModulus ->
 exists q t,step p k utf8CharBody s=Ok(q,t).
Proof.
 intros Inside Bound Room;pose proof(U_range(locals s 0%nat))as IndexRange.
 assert(At1:U(add(locals s 0%nat)(W 1))=U(locals s 0%nat)+1)
 by(apply(utf8_char_offset _ (locals s 1%nat));lia).
 assert(At2:U(add(locals s 0%nat)(W 2))=U(locals s 0%nat)+2)
 by(apply(utf8_char_offset _ (locals s 1%nat));lia).
 assert(At3:U(add(locals s 0%nat)(W 3))=U(locals s 0%nat)+3)
 by(apply(utf8_char_offset _ (locals s 1%nat));lia).
 unfold utf8CharBody,utf8CharBad,utf8Char2Body,utf8Char3Body,utf8Char4Body,
 utf8CharGuard,utf8CharLoad,utf8CharAt,utf8ContinuationBad,utf8Char3Bad,utf8Char4Bad,
 utf8Char2Value,utf8Char3Value,utf8Char4Value,utf8Shift,utf8Mask.
 repeat first[progress cbn[utf8CharBad utf8ContinuationBad step evalC evalE evalCmp evalBin evalArgs bind setLoc locals heap Nat.eqb]
 |progress unfold ld8,mapResult,checked
 |match goal with |-context[getZ ?xs ?i]=>
   let Within:=fresh "Within" in assert(Within:0<=i<Z.of_nat(List.length xs))by
    (repeat match goal with H:(_<=?_)=false|-_=>apply Z.leb_gt in H end;
     rewrite ?At1,?At2,?At3 in *;lia);
   let value:=fresh "value" in let Read:=fresh "Read" in
   destruct(@getZ_exists_bound _ xs i Within)as[value Read];rewrite Read
   end
 |match goal with |-context[if ?test then _ else _]=>destruct test eqn:? end
 |solve[eauto]].
Qed.
Theorem utf8_char_complete p fuel name s index ending:
 lookup p name=Some exactUtf8Char -> U index<U ending ->
 U ending<=Z.of_nat(List.length(bytes(heap s)243)) -> U ending+4<wordModulus ->
 invoke p(exec p(Datatypes.S fuel))name[index;ending]s=
 Ok([fst(utf8CharModel(heap s)index ending);snd(utf8CharModel(heap s)index ending)],s).
Proof.
 intros Name Inside Bound Room.
 destruct(utf8_char_body_exists p(exec p fuel)(State(heap s)(localsInit[index;ending]))Inside Bound Room)
 as[q[t Body]].
 destruct(utf8_char_body p(exec p fuel)(State(heap s)(localsInit[index;ending]))q t Body)as[Signal Heap].
 unfold invoke;rewrite Name;change(bind(step p(exec p fuel)utf8CharBody(State(heap s)(localsInit[index;ending])))
  (fun result=>let '(signal,last):=result in Ok(retVal signal,State(heap last)(locals s)))=
 Ok([fst(utf8CharModel(heap s)index ending);snd(utf8CharModel(heap s)index ending)],s)).
 rewrite Body;cbn[bind];subst q;cbn[retVal localsInit locals heap Nat.eqb hd tl];rewrite Heap;destruct s;reflexivity.
Qed.
End AguaLFrontUtf8CharComplete.
Print Assumptions AguaLFrontUtf8CharComplete.utf8_char_complete.
