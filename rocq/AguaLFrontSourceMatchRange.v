(** No-lookahead-room bridge for the physical literal matcher. Each literal
    byte is nonzero, so the first missing input byte forces failure before a
    later modular addition could wrap. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontMatchRange
 AguaLFrontSourceMatchByte ScanTypes Scan ScanCursor.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontMatchRange
 AguaLFrontSourceMatchByte ScanTypes.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceMatchRange.
Local Opaque word byte U W B UB add eqb.
Theorem range_source prefix suffix m table index offset :
 skipn offset(tableNaturals table)=prefix++suffix ->
 (offset+List.length prefix<=List.length table)%nat ->Forall(fun c=>c<>O)prefix ->
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus ->Z.of_nat(List.length table)<wordModulus ->
 Z.of_nat index<wordModulus ->
 matchRange(List.length prefix)m table(W(Z.of_nat index))(W(Z.of_nat offset))=
 match Scan.stripBytes prefix(skipn index(frontInput m))with Some _=>true|None=>false end.
Proof.
 revert index offset;induction prefix as[|c prefix IH];intros index offset Slice Bounds Nonzero InputSize TableSize Index.
 - reflexivity.
 - inversion Nonzero as[|? ? HeadNonzero TailNonzero];subst.
   change(skipn offset(tableNaturals table)=c::(prefix++suffix))in Slice.
   destruct(ScanCursor.suffix_head _ _ _ _ Slice)as[Head Tail];unfold ScanCursor.byteAt in Head.
   cbn[List.length matchRange];rewrite match_byte_natural by lia;rewrite Head.
   assert(InputLength:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
   destruct(Nat.lt_ge_cases index(List.length(frontInput m)))as[Inside|Outside].
   + rewrite(ScanCursor.suffix_cons _ _ Inside);cbn[Scan.stripBytes].
     unfold ScanCursor.byteAt;rewrite Nat.eqb_sym.
     destruct(Nat.eqb c(nth index(frontInput m)O));cbn[andb];[|reflexivity].
     rewrite !add_one_natural;apply IH;try assumption;cbn[List.length]in Bounds;lia.
   + rewrite nth_overflow by exact Outside.
     assert(Mismatch:Nat.eqb O c=false)by(apply Nat.eqb_neq;lia).
     rewrite Mismatch;cbn[andb];rewrite ScanCursor.suffix_end by exact Outside;reflexivity.
Qed.
End AguaLFrontSourceMatchRange.
Print Assumptions AguaLFrontSourceMatchRange.range_source.
