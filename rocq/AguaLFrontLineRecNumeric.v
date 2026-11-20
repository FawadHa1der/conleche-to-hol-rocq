(** Exact index and scalar payload branches of line_rec, with constructed
    numeric children and the real fixed-width/sentinel payload values. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontLineRecCode AguaLFrontLineRecClose
 AguaLFrontLineRecNumericBounds AguaLFrontLineRecNumericCalls AguaLFrontSlotNatCode AguaLFrontReadNatValue.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontLineRecCode AguaLFrontLineRecClose
 AguaLFrontLineRecNumericBounds AguaLFrontLineRecNumericCalls AguaLFrontSlotNatCode AguaLFrontReadNatValue.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLineRecNumeric.
Definition lineIndexKind key:=if eqb key(W 21)then W 1 else if eqb key(W 19)then W 2 else W 3.
Definition lineRecIndexModel s:=
 if negb(eqb(locals s 2%nat)(W 0))then(Returned lineRecError,s)else
 let ending:=slotNatValue(heap s)(locals s 10%nat)(locals s 12%nat)in
 let ready:=setLoc s 13 ending in if eqb ending(W 0)then(Returned lineRecError,ready)else
 (Normal,setLoc(setLoc ready 5(readNatValue(heap s)(locals s 12%nat)ending))2(lineIndexKind(locals s 11%nat))).
Definition lineScalarExpr s kind:=setLoc(setLoc(setLoc(setLoc(setLoc s 4(W kind))6(locals s 14%nat))7(W 0))8(W 0))3(W 3).
Definition lineScalarLevel s kind:=setLoc(setLoc(setLoc s 4(W kind))6(locals s 14%nat))3(W 2).
Definition lineScalarSaved s:=if eqb(locals s 11%nat)(W 7)then lineScalarExpr s 8 else
 if eqb(locals s 11%nat)(W 55)then lineScalarExpr s 9 else
 if eqb(locals s 11%nat)(W 59)then lineScalarLevel s 3 else lineScalarLevel s 6.
Definition lineRecScalarModel s:=
 if negb(eqb(locals s 3%nat)(W 0))then(Returned lineRecError,s)else
 let ending:=slotNatValue(heap s)(locals s 10%nat)(locals s 12%nat)in
 let ready:=setLoc s 13 ending in if eqb ending(W 0)then(Returned lineRecError,ready)else
 (Normal,lineScalarSaved(setLoc ready 14(readNatValue(heap s)(locals s 12%nat)ending))).
Local Opaque word byte U W add eqb slotNatValue readNatValue.
Theorem line_rec_index p call s:LineNumericCalls p call(heap s)->
 step p call lineRecIndex s=Ok(lineRecIndexModel s).
Proof.
 intro Calls;unfold lineRecIndex,lineRecIndexModel;cbn[step evalC evalE evalCmp bind].
 destruct(negb(eqb(locals s 2%nat)(W 0)));cbn[bind];[reflexivity|].
 cbn[step evalArgs evalE bind];rewrite(line_slot_call _ _ _ Calls s(locals s 10%nat)(locals s 12%nat)eq_refl).
 cbn[bind setLocs hd tl step evalC evalE evalCmp setLoc locals Nat.eqb].
 destruct(eqb(slotNatValue(heap s)(locals s 10%nat)(locals s 12%nat))(W 0))eqn:Nonzero;cbn[bind];[reflexivity|].
 destruct(slot_nat_interval _ _ _ Nonzero)as[Position[Start End]].
 cbn[step evalArgs evalE bind setLoc locals Nat.eqb].
 rewrite(line_read_call _ _ _ Calls(setLoc s 13(slotNatValue(heap s)(locals s 10%nat)(locals s 12%nat)))
 (locals s 12%nat)(slotNatValue(heap s)(locals s 10%nat)(locals s 12%nat))eq_refl End).
 cbn[bind setLocs hd tl step evalC evalE evalCmp setLoc locals Nat.eqb];unfold lineIndexKind.
 destruct(eqb(locals s 11%nat)(W 21)),(eqb(locals s 11%nat)(W 19));reflexivity.
Qed.
Theorem line_rec_scalar p call s:LineNumericCalls p call(heap s)->
 step p call lineRecScalar s=Ok(lineRecScalarModel s).
Proof.
 intro Calls;unfold lineRecScalar,lineRecScalarModel;cbn[step evalC evalE evalCmp bind].
 destruct(negb(eqb(locals s 3%nat)(W 0)));cbn[bind];[reflexivity|].
 cbn[step evalArgs evalE bind];rewrite(line_slot_call _ _ _ Calls s(locals s 10%nat)(locals s 12%nat)eq_refl).
 cbn[bind setLocs hd tl step evalC evalE evalCmp setLoc locals Nat.eqb].
 destruct(eqb(slotNatValue(heap s)(locals s 10%nat)(locals s 12%nat))(W 0))eqn:Nonzero;cbn[bind];[reflexivity|].
 destruct(slot_nat_interval _ _ _ Nonzero)as[Position[Start End]].
 cbn[step evalArgs evalE bind setLoc locals Nat.eqb].
 rewrite(line_read_call _ _ _ Calls(setLoc s 13(slotNatValue(heap s)(locals s 10%nat)(locals s 12%nat)))
 (locals s 12%nat)(slotNatValue(heap s)(locals s 10%nat)(locals s 12%nat))eq_refl End).
 cbn[bind setLocs hd tl step evalC evalE evalCmp setLoc locals Nat.eqb];unfold lineScalarSaved.
 cbn[setLoc locals Nat.eqb];destruct(eqb(locals s 11%nat)(W 7)),(eqb(locals s 11%nat)(W 55)),(eqb(locals s 11%nat)(W 59));
 cbn[bind step evalE setLoc locals Nat.eqb];reflexivity.
Qed.
End AguaLFrontLineRecNumeric.
Print Assumptions AguaLFrontLineRecNumeric.line_rec_index.
Print Assumptions AguaLFrontLineRecNumeric.line_rec_scalar.
