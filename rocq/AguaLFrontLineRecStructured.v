(** Real list-pair and name-record branches of line_rec. Child outputs are
    computed by separately proved scanners; no payload is invented here. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontLineRecCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontLineRecCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLineRecStructured.
Record LineStructuredCalls p call listValue pairValue recordValue m:Prop:={
 line_list_call:forall s start,heap s=m->invoke p call "scan_nat_list"[start]s=Ok(listValue m start,s);
 line_pair_call:forall s start,heap s=m->invoke p call "rec_nat_list"[start]s=Ok(pairValue m start,s);
 line_record_call:forall s start kind required,heap s=m->
 invoke p call "sub_rec"[start;kind;required]s=Ok(recordValue m start kind required,s)}.
Definition linePairSaved s:=setLoc(setLoc s 4(if eqb(locals s 11%nat)(W 32)then W 4 else W 5))3(W 2).
Definition lineRecPairModel listValue pairValue s:=
 if negb(eqb(locals s 3%nat)(W 0))then(Returned lineRecError,s)else
 let ready:=setLocs s[13%nat;14%nat](listValue(heap s)(locals s 12%nat))in
 if eqb(locals ready 13%nat)(W 0)then(Returned lineRecError,ready)else
 if negb(eqb(locals ready 14%nat)(W 2))then(Returned lineRecError,ready)else
 if U(locals ready 13%nat)<=?U(locals ready 10%nat)then(Returned lineRecError,ready)else
 (Normal,linePairSaved(setLocs ready[19%nat;6%nat;7%nat](pairValue(heap ready)(locals ready 12%nat)))).
Definition lineNameSaved s:=let next:=if eqb(locals s 11%nat)(W 56)then
 setLoc(setLoc(setLoc(setLoc s 4(W 1))6(locals s 15%nat))7(locals s 16%nat))8(locals s 17%nat)else
 setLoc(setLoc(setLoc s 4(W 2))6(locals s 15%nat))7(locals s 16%nat)in setLoc next 3(W 1).
Definition lineRecNameModel recordValue s:=
 if negb(eqb(locals s 3%nat)(W 0))then(Returned lineRecError,s)else
 let ready:=setLocs s[13%nat;15%nat;16%nat;17%nat;18%nat](recordValue(heap s)(locals s 12%nat)(locals s 11%nat)(W 3))in
 if eqb(locals ready 13%nat)(W 0)then(Returned lineRecError,ready)else
 if U(locals ready 13%nat)<=?U(locals ready 10%nat)then(Returned lineRecError,ready)else
 (Normal,lineNameSaved ready).
Local Opaque word byte U W eqb.
Theorem line_rec_pair p call listValue pairValue recordValue s:
 LineStructuredCalls p call listValue pairValue recordValue(heap s)->
 step p call lineRecPair s=Ok(lineRecPairModel listValue pairValue s).
Proof.
 intro Calls;unfold lineRecPair,lineRecPairModel;cbn[step evalC evalE evalCmp bind].
 destruct(negb(eqb(locals s 3%nat)(W 0)));cbn[bind step evalC evalE evalCmp setLocs setLoc locals heap Nat.eqb hd tl];[reflexivity|].
 cbn[step evalArgs evalE bind];rewrite(line_list_call _ _ _ _ _ _ Calls s(locals s 12%nat)eq_refl).
 cbn[bind step evalC evalE evalCmp setLocs setLoc locals heap Nat.eqb hd tl].
 destruct(eqb(hd(W 0)(listValue(heap s)(locals s 12%nat)))(W 0));cbn[bind step evalC evalE evalCmp setLocs setLoc locals heap Nat.eqb hd tl];[reflexivity|].
 destruct(negb(eqb(hd(W 0)(tl(listValue(heap s)(locals s 12%nat))))(W 2)));cbn[bind step evalC evalE evalCmp setLocs setLoc locals heap Nat.eqb hd tl];[reflexivity|].
 destruct(U(hd(W 0)(listValue(heap s)(locals s 12%nat)))<=?U(locals s 10%nat));cbn[bind step evalC evalE evalCmp setLocs setLoc locals heap Nat.eqb hd tl];[reflexivity|].
 cbn[step evalArgs evalE bind setLoc locals Nat.eqb].
 pose proof(line_pair_call _ _ _ _ _ _ Calls (setLocs s[13%nat;14%nat](listValue(heap s)(locals s 12%nat))) (locals s 12%nat)eq_refl)as Pair.
 cbn[setLocs hd tl]in Pair;rewrite Pair.
 cbn[bind step evalE evalC evalCmp setLocs setLoc locals heap Nat.eqb hd tl];unfold linePairSaved.
 cbn[setLoc locals Nat.eqb];destruct(eqb(locals s 11%nat)(W 32));reflexivity.
Qed.
Theorem line_rec_name p call listValue pairValue recordValue s:
 LineStructuredCalls p call listValue pairValue recordValue(heap s)->
 step p call lineRecName s=Ok(lineRecNameModel recordValue s).
Proof.
 intro Calls;unfold lineRecName,lineRecNameModel;cbn[step evalC evalE evalCmp bind].
 destruct(negb(eqb(locals s 3%nat)(W 0)));cbn[bind step evalC evalE evalCmp setLocs setLoc locals heap Nat.eqb hd tl];[reflexivity|].
 cbn[step evalArgs evalE bind];rewrite(line_record_call _ _ _ _ _ _ Calls s(locals s 12%nat)(locals s 11%nat)(W 3)eq_refl).
 cbn[bind step evalC evalE evalCmp setLocs setLoc locals heap Nat.eqb hd tl].
 destruct(eqb(hd(W 0)(recordValue(heap s)(locals s 12%nat)(locals s 11%nat)(W 3)))(W 0));cbn[bind step evalC evalE evalCmp setLocs setLoc locals heap Nat.eqb hd tl];[reflexivity|].
 destruct(U(hd(W 0)(recordValue(heap s)(locals s 12%nat)(locals s 11%nat)(W 3)))<=?U(locals s 10%nat));cbn[bind step evalC evalE evalCmp setLocs setLoc locals heap Nat.eqb hd tl];[reflexivity|].
 unfold lineNameSaved;cbn[setLoc locals Nat.eqb];destruct(eqb(locals s 11%nat)(W 56));
 cbn[bind step evalE setLoc locals Nat.eqb];reflexivity.
Qed.
End AguaLFrontLineRecStructured.
Print Assumptions AguaLFrontLineRecStructured.line_rec_pair.
Print Assumptions AguaLFrontLineRecStructured.line_rec_name.
