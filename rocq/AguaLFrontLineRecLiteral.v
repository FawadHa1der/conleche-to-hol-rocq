(** Actual quoted-number and string literal branches. The number is computed
    by read_nat on the emitted interior span; string bytes remain a span. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontLineRecCode AguaLFrontReadNatValue.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontLineRecCode AguaLFrontReadNatValue.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLineRecLiteral.
Record LineLiteralCalls p call quoted string m:Prop:={
 line_quoted_call:forall s start,heap s=m->invoke p call "scan_quoted_nat"[start]s=Ok([quoted m start],s);
 line_string_call:forall s start,heap s=m->invoke p call "scan_string"[start]s=Ok([string m start],s);
 line_literal_read_call:forall s start,heap s=m->eqb(quoted m start)(W 0)=false->
 invoke p call "read_nat"[add start(W 1);sub(quoted m start)(W 1)]s=
 Ok([readNatValue m(add start(W 1))(sub(quoted m start)(W 1))],s)}.
Definition lineLiteralSaved s:=setLoc(setLoc(setLoc s 7(add(locals s 12%nat)(W 1)))8(sub(locals s 13%nat)(W 1)))3(W 3).
Definition lineRecLiteralModel quoted string s:=
 if negb(eqb(locals s 3%nat)(W 0))then(Returned lineRecError,s)else
 let number:=eqb(locals s 11%nat)(W 35)in
 let ending:=if number then quoted(heap s)(locals s 12%nat)else string(heap s)(locals s 12%nat)in
 let ready:=setLoc s 13 ending in
 if eqb ending(W 0)then(Returned lineRecError,ready)else
 if U ending<=?U(locals s 10%nat)then(Returned lineRecError,ready)else
 let tagged:=if number then setLoc(setLoc ready 4(W 16))6(readNatValue(heap s)(add(locals s 12%nat)(W 1))(sub ending(W 1)))
 else setLoc(setLoc ready 4(W 17))6(W 0)in(Normal,lineLiteralSaved tagged).
Local Opaque word byte U W eqb readNatValue.
Theorem line_rec_literal p call quoted string s:
 LineLiteralCalls p call quoted string(heap s)->
 step p call lineRecLiteral s=Ok(lineRecLiteralModel quoted string s).
Proof.
 intro Calls;unfold lineRecLiteral,lineRecLiteralModel;cbn[step evalC evalE evalCmp bind].
 destruct(negb(eqb(locals s 3%nat)(W 0)));cbn[bind];[reflexivity|].
 destruct(eqb(locals s 11%nat)(W 35))eqn:Number;cbn[bind step evalArgs evalE].
 - rewrite(line_quoted_call _ _ _ _ _ Calls s(locals s 12%nat)eq_refl).
   cbn[bind step evalC evalE evalCmp setLocs setLoc locals heap Nat.eqb hd tl].
   destruct(eqb(quoted(heap s)(locals s 12%nat))(W 0))eqn:Nonzero;
   cbn[bind step evalC evalE evalCmp setLoc locals Nat.eqb];[reflexivity|].
   destruct(U(quoted(heap s)(locals s 12%nat))<=?U(locals s 10%nat));
   cbn[bind step evalC evalE evalCmp setLoc locals Nat.eqb];[reflexivity|].
   rewrite Number;cbn[bind step evalArgs evalE evalBin setLoc locals Nat.eqb].
   rewrite(line_literal_read_call _ _ _ _ _ Calls(setLoc(setLoc s 13(quoted(heap s)(locals s 12%nat)))4(W 16))
   (locals s 12%nat)eq_refl Nonzero).
   unfold lineLiteralSaved;cbn[bind step evalArgs evalE evalBin setLocs setLoc locals Nat.eqb hd tl];reflexivity.
 - rewrite(line_string_call _ _ _ _ _ Calls s(locals s 12%nat)eq_refl).
   cbn[bind step evalC evalE evalCmp setLocs setLoc locals heap Nat.eqb hd tl].
   destruct(eqb(string(heap s)(locals s 12%nat))(W 0));
   cbn[bind step evalC evalE evalCmp setLoc locals Nat.eqb];[reflexivity|].
   destruct(U(string(heap s)(locals s 12%nat))<=?U(locals s 10%nat));
   cbn[bind step evalC evalE evalCmp setLoc locals Nat.eqb];[reflexivity|].
   rewrite Number;unfold lineLiteralSaved;cbn[bind step evalE evalBin setLoc locals Nat.eqb];reflexivity.
Qed.
End AguaLFrontLineRecLiteral.
Print Assumptions AguaLFrontLineRecLiteral.line_rec_literal.
