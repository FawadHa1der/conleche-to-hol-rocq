(** The actual expression-record branch, including the upstream choice of
    required-field masks and the complete three-word payload. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontLineRecCode AguaLFrontLineRecStructured.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontLineRecCode AguaLFrontLineRecStructured.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLineRecExpression.
Definition lineExprRequired key:=if eqb key(W 2)||eqb key(W 9)then W 3 else
 if eqb key(W 30)then W 27 else if eqb key(W 48)then W 7 else W 15.
Definition lineExprTag key:=if eqb key(W 2)then W 10 else if eqb key(W 29)then W 11 else
 if eqb key(W 14)then W 12 else if eqb key(W 30)then W 13 else if eqb key(W 48)then W 14 else W 15.
Definition lineExprSaved s:=
 let key:=locals s 11%nat in
 let left:=if eqb key(W 2)||eqb key(W 29)||eqb key(W 14)||eqb key(W 30)||eqb key(W 48)
 then locals s 15%nat else locals s 18%nat in
 let right:=if eqb key(W 2)||eqb key(W 29)||eqb key(W 14)then locals s 16%nat else
 if eqb key(W 30)||eqb key(W 48)then locals s 17%nat else locals s 16%nat in
 setLoc(setLoc(setLoc(setLoc(setLoc s 4(lineExprTag key))6 left)7 right)8(locals s 16%nat))3(W 3).
Definition lineRecExprModel recordValue s:=
 if negb(eqb(locals s 3%nat)(W 0))then(Returned lineRecError,s)else
 let required:=lineExprRequired(locals s 11%nat)in
 let ready:=setLocs(setLoc s 19 required)[13%nat;15%nat;16%nat;17%nat;18%nat]
 (recordValue(heap s)(locals s 12%nat)(locals s 11%nat)required)in
 if eqb(locals ready 13%nat)(W 0)then(Returned lineRecError,ready)else
 if U(locals ready 13%nat)<=?U(locals ready 10%nat)then(Returned lineRecError,ready)else
 (Normal,lineExprSaved ready).
Local Opaque word byte U W eqb.
Theorem line_rec_expr p call listValue pairValue recordValue s:
 LineStructuredCalls p call listValue pairValue recordValue(heap s)->
 step p call lineRecExpr s=Ok(lineRecExprModel recordValue s).
Proof.
 intro Calls;unfold lineRecExpr,lineRecExprModel,lineExprRequired;
 cbn[step evalC evalE evalCmp bind].
 destruct(negb(eqb(locals s 3%nat)(W 0)));cbn[bind];[reflexivity|].
 destruct(eqb(locals s 11%nat)(W 2))eqn:Key2;
 destruct(eqb(locals s 11%nat)(W 9))eqn:Key9;
 destruct(eqb(locals s 11%nat)(W 30))eqn:Key30;
 destruct(eqb(locals s 11%nat)(W 48))eqn:Key48;
 cbn[orb bind step evalC evalE evalCmp evalArgs setLoc locals Nat.eqb];
 try rewrite Key30;try rewrite Key48;
 cbn[bind step evalE evalArgs setLoc locals Nat.eqb];
 match goal with |-context[invoke p call "sub_rec"[?start;?kind;?required]?ready]=>
 rewrite(line_record_call _ _ _ _ _ _ Calls ready start kind required eq_refl)end;
 cbn[bind step evalC evalE evalCmp setLocs setLoc locals heap Nat.eqb hd tl].
 all:repeat match goal with |-context[if eqb ?endpoint(W 0)then _ else _]=>
 destruct(eqb endpoint(W 0))eqn:Nonzero;cbn[bind step evalC evalE evalCmp setLoc locals Nat.eqb];[reflexivity|]end.
 all:match goal with |-context[U ?endpoint<=?U ?position]=>
 destruct(U endpoint<=?U position);cbn[bind step evalC evalE evalCmp setLoc locals Nat.eqb];[reflexivity|]end.
 all:unfold lineExprSaved,lineExprTag;cbn[setLoc locals Nat.eqb];
 rewrite Key2,Key30,Key48;destruct(eqb(locals s 11%nat)(W 29)),(eqb(locals s 11%nat)(W 14));
 cbn[bind step evalE evalC evalCmp setLoc locals Nat.eqb];
 try rewrite Key30;try rewrite Key48;reflexivity.
Qed.
End AguaLFrontLineRecExpression.
Print Assumptions AguaLFrontLineRecExpression.line_rec_expr.
