(** The optimized physical scan skips exactly a safe source prefix and
    stops at a source control byte, quote, backslash, or input end. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontInputSlice
  AguaLFrontHasEscapeSlice AguaLFrontEscapeRun AguaLFrontEscapeRunFacts
  AguaLFrontStrCloseCode AguaLFrontStrCloseScan AguaLFrontStrCloseInput
  ScanCursor ScanCursorStringEnd AguaLFrontSourceCloseSkip.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontInputSlice
  AguaLFrontHasEscapeSlice AguaLFrontEscapeRun AguaLFrontEscapeRunFacts
  AguaLFrontStrCloseCode AguaLFrontStrCloseScan AguaLFrontStrCloseInput AguaLFrontSourceCloseSkip.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceCloseScan.
Local Opaque word byte U W B UB add sub escapeScan.
Lemma close_scan_index m index : Z.of_nat(List.length(bytes m 243))<wordModulus ->
  U index<=U(len8 m 243) ->
  Z.to_nat(U(escapeScan m stringCloseClasses(len8 m 243)index))=
  (Z.to_nat(U index)+closePlainCount(skipn(Z.to_nat(U index))(bytes m 243)))%nat.
Proof.
  intros Size Order;rewrite close_scan_count by exact Order;rewrite close_full_slice by exact Size.
  rewrite Z2Nat.inj_add by(pose proof(U_range index);lia);rewrite Nat2Z.id;reflexivity.
Qed.
Theorem source_close_scan m index : Z.of_nat(List.length(bytes m 243))<wordModulus ->
  U index<=U(len8 m 243) ->
  ScanCursorStringEnd.strClose(frontInput m)(Z.to_nat(U index))=
  ScanCursorStringEnd.strClose(frontInput m)(Z.to_nat(U(escapeScan m stringCloseClasses(len8 m 243)index))).
Proof.
  intros Size Order;rewrite close_scan_index by assumption.
  set(input:=skipn(Z.to_nat(U index))(bytes m 243)).
  set(prefix:=map(fun b=>Z.to_nat(UB b))(firstn(closePlainCount input)input)).
  assert(Length:List.length prefix=closePlainCount input).
  { unfold prefix;rewrite length_map,length_firstn,Nat.min_l by apply close_plain_length;reflexivity. }
  rewrite <-Length;apply(source_close_skip_prefix _ _ prefix(map(fun b=>Z.to_nat(UB b))(skipn(closePlainCount input)input))).
  - unfold frontInput;rewrite skipn_map;fold input;unfold prefix;rewrite <-map_app,firstn_skipn;reflexivity.
  - unfold prefix;apply Forall_map;apply Forall_impl with(P:=fun b=>32<=UB b /\ UB b<>34 /\ UB b<>92).
    + intros b [Low [Quote Slash]];pose proof(UB_range b);lia.
    + apply close_plain_prefix.
Qed.
Theorem source_close_scan_stop m index : Z.of_nat(List.length(bytes m 243))<wordModulus ->
  U index<=U(len8 m 243) -> U(escapeScan m stringCloseClasses(len8 m 243)index)<U(len8 m 243) ->
  let c:=ScanCursor.byteAt(frontInput m)(Z.to_nat(U(escapeScan m stringCloseClasses(len8 m 243)index)))in
  (c<32)%nat \/ c=34%nat \/ c=92%nat.
Proof.
  intros Size Order Before;cbn zeta;unfold ScanCursor.byteAt.
  pose proof(close_scan_count m(len8 m 243)index Order)as Count.
  rewrite close_full_slice in Count by exact Size;rewrite input_length_word in Before by exact Size.
  set(input:=skipn(Z.to_nat(U index))(bytes m 243))in *.
  assert(Inside:(closePlainCount input<List.length input)%nat).
  { assert(Length:List.length input=(List.length(bytes m 243)-Z.to_nat(U index))%nat)by(unfold input;apply length_skipn).
    pose proof(U_range index);lia. }
  pose proof(close_plain_stop input Inside)as Stop.
  rewrite close_scan_index by assumption;rewrite <-nth_skipn;unfold frontInput;rewrite skipn_map;fold input.
  change(let c:=nth(closePlainCount input)(map(fun b=>Z.to_nat(UB b))input)(Z.to_nat(UB(B 0)))in
    (c<32)%nat \/ c=34%nat \/ c=92%nat).
  rewrite(@map_nth byte nat(fun b=>Z.to_nat(UB b))input(B 0)(closePlainCount input)).
  unfold closeStop in Stop;repeat rewrite orb_true_iff in Stop.
  pose proof(UB_range(nth(closePlainCount input)input(B 0))).
  destruct Stop as[[Low|Quote]|Slash];[apply Z.ltb_lt in Low|apply Z.eqb_eq in Quote|apply Z.eqb_eq in Slash];lia.
Qed.
Print Assumptions source_close_scan.
Print Assumptions source_close_scan_stop.
End AguaLFrontSourceCloseScan.
