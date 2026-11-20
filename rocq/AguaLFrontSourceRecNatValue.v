(** The actual canonical rec_nat_list payload is derived from the validated
    source list, with its exact endpoint and first two sentinel-aware values. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontRecNatLoop AguaLFrontRecNatInvocation
 AguaLFrontRecNatModelTotal AguaLFrontSourceRecNatState AguaLFrontSourceRecNatLoop AguaLFrontSourceNatListWords
 Scan ScanCursor ScanCursorResult ScanCursorNatList.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontRecNatLoop AguaLFrontRecNatInvocation
 AguaLFrontRecNatModelTotal AguaLFrontSourceRecNatState AguaLFrontSourceRecNatLoop AguaLFrontSourceNatListWords ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceRecNatValue.
Local Opaque word byte U W add recNatFuel recNatValue.
Theorem rec_nat_value_source m i values ending:
 Z.of_nat(List.length(bytes m 243))<wordModulus->
 ScanCursorNatList.scanNatList(frontInput m)i=Success values ending->
 exists a b,recNatValue m(W(Z.of_nat i))=[W(Z.of_nat ending);a;b] /\ FirstTwo values a b.
Proof.
 intros Size Read;unfold ScanCursorNatList.scanNatList,ScanCursorNatList.scanNatListLoop in Read.
 destruct(Nat.eqb(ScanCursor.byteAt(frontInput m)i)91)eqn:Opening;[|discriminate].
 assert(Frame:RecSourceState m(Datatypes.S i)[](recNatInitial m(W(Z.of_nat i)))).
 { constructor;cbn[recNatInitial setLoc heap locals localsInit nth List.length rev FirstTwo];try reflexivity;try exact I;
   apply natural_increment. }
 destruct(rec_nat_source_loop _ m Size(Datatypes.S i)[]true values ending _ Frame ltac:(cbn[List.length];lia)Read)
 as[a[b[last[Run Related]]]].
 destruct(rec_nat_value_model m(W(Z.of_nat i)))as[canonical Canonical].
 destruct(rec_nat_fuel_unique _ _ _ _ _ _ _ Run Canonical)as[Values State].
 exists a,b;split;[symmetry;exact Values|exact Related].
Qed.
End AguaLFrontSourceRecNatValue.
Print Assumptions AguaLFrontSourceRecNatValue.rec_nat_value_source.
