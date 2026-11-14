(** Skipping the real maximal ASCII run preserves exact source UTF8
    validity, derived byte by byte from the source decoder. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputSlice AguaLFrontEscapeRun
  AguaLFrontUtf8ValidCode AguaLFrontAsciiScan Scan.
Import ListNotations X64Words AguaL AguaLFrontInputSlice AguaLFrontEscapeRun AguaLFrontUtf8ValidCode AguaLFrontAsciiScan.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceAsciiScan.
Lemma ascii_decode_prefix prefix rest : Forall(fun c=>(c<128)%nat)prefix ->
  Scan.decodeUTF8(prefix++rest)=option_map(app prefix)(Scan.decodeUTF8 rest).
Proof.
  intro Ascii;induction Ascii as[|c prefix Inside Tail IH].
  - cbn[app];destruct(Scan.decodeUTF8 rest);reflexivity.
  - cbn[app Scan.decodeUTF8];rewrite(proj2(Nat.ltb_lt _ _)Inside),IH.
    destruct(Scan.decodeUTF8 rest);reflexivity.
Qed.
Lemma ascii_valid_prefix prefix rest : Forall(fun c=>(c<128)%nat)prefix ->
  Scan.validUTF8(prefix++rest)=Scan.validUTF8 rest.
Proof. intro Ascii;unfold Scan.validUTF8;rewrite ascii_decode_prefix by exact Ascii;destruct(Scan.decodeUTF8 rest);reflexivity. Qed.
Theorem source_ascii_scan m ending index : U index<=U ending ->
  Scan.validUTF8(frontRemaining m ending index)=
    Scan.validUTF8(frontRemaining m ending(escapeScan m asciiClasses ending index)).
Proof.
  intro Order;rewrite front_remaining_after_ascii by exact Order;rewrite !front_remaining_slice,skipn_map.
  set(input:=frontSlice m ending index).
  transitivity(Scan.validUTF8(map(fun b=>Z.to_nat(UB b))(firstn(asciiCount input)input)++
    map(fun b=>Z.to_nat(UB b))(skipn(asciiCount input)input))).
  - rewrite <-map_app,firstn_skipn;reflexivity.
  - apply ascii_valid_prefix;apply Forall_map;apply Forall_impl with(P:=fun b=>UB b<128).
    + intros b Bound;pose proof(UB_range b);lia.
    + apply ascii_count_prefix.
Qed.
Print Assumptions source_ascii_scan.
End AguaLFrontSourceAsciiScan.
