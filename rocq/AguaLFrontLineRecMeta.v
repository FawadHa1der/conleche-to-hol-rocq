(** Exact anonymous metadata handling: guarded opening brace, the actual
    braced scanner, progress rejection, and metadata tag assignment. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontLineRecCode AguaLFrontByteGuard.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontLineRecCode AguaLFrontByteGuard.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLineRecMeta.
Definition LineMetaCall p call value m:=forall s start,heap s=m->
 invoke p call "skip_braced"[start;W 0]s=Ok(value m start(W 0),s).
Definition lineRecMetaModel value s:=
 if negb(eqb(locals s 3%nat)(W 0))then(Returned lineRecError,s)else
 if negb(byteGuardValue(heap s)(locals s 12%nat)(W 123))then(Returned lineRecError,s)else
 let ready:=setLocs s[13%nat](value(heap s)(add(locals s 12%nat)(W 1))(W 0))in
 if eqb(locals ready 13%nat)(W 0)then(Returned lineRecError,ready)else
 if U(locals ready 13%nat)<=?U(locals ready 10%nat)then(Returned lineRecError,ready)else
 (Normal,setLoc(setLoc ready 4(W 7))3(W 5)).
Local Opaque word byte U W eqb.
Theorem line_rec_meta p call value s:LineMetaCall p call value(heap s)->
 step p call lineRecMeta s=Ok(lineRecMetaModel value s).
Proof.
 intro Calls;unfold lineRecMeta,lineRecMetaModel;cbn[step].
 change(evalC(Compare Ne(Var 3)(Const(W 0)))s)with(Ok(negb(eqb(locals s 3%nat)(W 0)))).
 cbn[bind];destruct(negb(eqb(locals s 3%nat)(W 0)));cbn[bind];[reflexivity|].
 change(CAnd(Compare Ult(Var 12)(Len8 243))(Compare Eq(Ld8 243(Var 12))(Const(W 123))))with(byteGuard 12(W 123)).
 change(evalC(CNot(byteGuard 12(W 123)))s)with(bind(evalC(byteGuard 12(W 123))s)(fun b=>Ok(negb b))).
 rewrite byte_guard_complete;cbn[bind];destruct(negb(byteGuardValue(heap s)(locals s 12%nat)(W 123)));cbn[bind];[reflexivity|].
 cbn[step evalArgs evalE evalBin bind];rewrite(Calls s(add(locals s 12%nat)(W 1))eq_refl).
 cbn[bind step evalC evalE evalCmp setLocs setLoc locals heap Nat.eqb hd tl].
 destruct(eqb(hd(W 0)(value(heap s)(add(locals s 12%nat)(W 1))(W 0)))(W 0));
 cbn[bind step evalC evalE evalCmp setLoc locals Nat.eqb];[reflexivity|].
 destruct(U(hd(W 0)(value(heap s)(add(locals s 12%nat)(W 1))(W 0)))<=?U(locals s 10%nat));reflexivity.
Qed.
End AguaLFrontLineRecMeta.
Print Assumptions AguaLFrontLineRecMeta.line_rec_meta.
