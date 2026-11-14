(** Exact one-escape refinement, including unknown escapes, incomplete hex,
    lone surrogates, valid pairs, and non-consuming malformed lookahead. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanEscapeStep ScanFastHexSlice
  ScanFastEscapeOne ScanFastContinuation.
Import ListNotations ScanTypes.
Open Scope nat_scope.
Unset Implicit Arguments.
Module ScanFastEscapeSource.

Definition erase (b:Bytes) (r:option(Z*nat)) : option(nat*Bytes) :=
  option_map (ScanFastContinuation.readout b) r.

Theorem afterSlash b j d rest : skipn (S j) b=d::rest ->
  erase b (ScanFastEscapeOne.escape b j)=ScanEscapeStep.afterSlash d rest.
Proof.
  intro suffix; pose proof (ScanCursor.suffix_head b (S j) d rest suffix) as [head tail].
  unfold erase,ScanFastEscapeOne.escape,ScanEscapeStep.afterSlash.
  replace (j+1+1+1+1+1+1) with (j+6) by lia.
  replace (j+1+1) with (S(S j)) by lia.
  replace (j+1) with (S j) by lia; rewrite head,ScanFastEscapeOne.simple_refines.
  destruct (Scan.simpleEscape d) as [cp|] eqn:E.
  - cbn [option_map]. unfold ScanFastContinuation.readout; cbn [fst snd].
    rewrite Nat2Z.id,tail; reflexivity.
  - cbn [option_map]. destruct (d=?117); [|reflexivity].
    cbn [negb]. rewrite ScanFastHexSlice.hex4_suffix,tail.
    unfold ScanEscapeStep.unicode.
    destruct rest as [|a [|c [|h [|e last]]]]; try reflexivity.
    assert (last_suffix:skipn (j+6) b=last).
    { pose proof (f_equal (skipn 4) tail) as H.
      rewrite skipn_skipn in H. replace (4+S(S j)) with (j+6) in H by lia.
      exact H. }
    destruct (Scan.hex4 a c h e) as [v|]; [|reflexivity].
    cbn [option_map].
    change (Z.of_nat v <? 55296)%Z with (Z.of_nat v <? Z.of_nat 55296)%Z.
    change (57344 <=? Z.of_nat v)%Z with (Z.of_nat 57344 <=? Z.of_nat v)%Z.
    change (56320 <=? Z.of_nat v)%Z with (Z.of_nat 56320 <=? Z.of_nat v)%Z.
    rewrite <-ScanFastEscapeOne.nat_lt_z,<-!ScanFastEscapeOne.nat_le_z.
    destruct ((v <?55296)||(57344<=?v)).
    + cbn [option_map]. unfold ScanFastContinuation.readout; cbn [fst snd]. rewrite Nat2Z.id,last_suffix; reflexivity.
    + destruct (56320<=?v).
      * cbn [option_map]. unfold ScanFastContinuation.readout; cbn [fst snd]. rewrite last_suffix; reflexivity.
      * cbn [option_map]. rewrite ScanFastContinuation.source,last_suffix; reflexivity.
Qed.

Theorem trailing_slash b j : skipn (S j) b=[] -> ScanFastEscapeOne.escape b j=None.
Proof.
  intro empty. assert (head:ScanCursor.byteAt b (S j)=0).
  { replace (S j) with (S j+0) by lia. rewrite ScanFastHexSlice.byteAt_suffix,empty; reflexivity. }
  unfold ScanFastEscapeOne.escape; replace (j+1) with (S j) by lia.
  rewrite head; reflexivity.
Qed.

End ScanFastEscapeSource.
Print Assumptions ScanFastEscapeSource.afterSlash.
Print Assumptions ScanFastEscapeSource.trailing_slash.
