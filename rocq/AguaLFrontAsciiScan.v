(** Exact maximal ASCII run selected by the literal validator Scan8 table. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontInputSlice
  AguaLFrontEscapeRun AguaLFrontEscapeRunFacts AguaLFrontUtf8ValidCode.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontInputSlice
  AguaLFrontEscapeRun AguaLFrontEscapeRunFacts AguaLFrontUtf8ValidCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontAsciiScan.
Fixpoint asciiCount input:=match input with []=>O|b::rest=>if UB b<?128 then Datatypes.S(asciiCount rest)else O end.
Local Opaque word byte U W B UB.
Lemma ascii_class_byte b : getD(B 0)asciiClasses(UB b)=if UB b<?128 then B 0 else B 1.
Proof.
  replace(UB b)with(Z.of_nat(Z.to_nat(UB b)))at 1 by(rewrite Z2Nat.id by apply(UB_range _);reflexivity).
  rewrite getD_natural;unfold asciiClasses.
  transitivity((fun n=>if Nat.ltb n 128 then B 0 else B 1)(nth(Z.to_nat(UB b))(seq 0 256)0%nat)).
  { exact(@map_nth nat byte(fun n=>if Nat.ltb n 128 then B 0 else B 1)(seq 0 256)0%nat(Z.to_nat(UB b))). }
  rewrite seq_nth by(pose proof(UB_range b);lia).
  change((if Nat.ltb(Z.to_nat(UB b))128 then B 0 else B 1)=(if UB b<?128 then B 0 else B 1)).
  destruct(Nat.ltb(Z.to_nat(UB b))128)eqn:N,(UB b<?128)eqn:Z;try reflexivity;
    apply Nat.ltb_lt in N||apply Nat.ltb_ge in N;apply Z.ltb_lt in Z||apply Z.ltb_ge in Z;pose proof(UB_range b);lia.
Qed.
Lemma ascii_class_zero b : (UB(getD(B 0)asciiClasses(UB b))=?0)=(UB b<?128).
Proof. rewrite ascii_class_byte;destruct(UB b<?128);reflexivity. Qed.
Lemma ascii_count_length input : (asciiCount input<=List.length input)%nat.
Proof. induction input;cbn[asciiCount List.length];[lia|destruct(UB a<?128);lia]. Qed.
Lemma ascii_count_prefix input : Forall(fun b=>UB b<128)(firstn(asciiCount input)input).
Proof.
  induction input as[|b rest IH];[constructor|];cbn[asciiCount];destruct(UB b<?128)eqn:Ascii;[|constructor].
  cbn[firstn];constructor;[apply Z.ltb_lt;exact Ascii|exact IH].
Qed.
Theorem ascii_scan_tail input i ending : i<=ending -> scanTail input asciiClasses i ending=
  i+Z.of_nat(asciiCount(firstn(Z.to_nat(ending-i))input)).
Proof.
  revert i;induction input as[|b rest IH];intros i Order.
  - rewrite firstn_nil;cbn[scanTail asciiCount];lia.
  - cbn[scanTail];destruct(i<?ending)eqn:Before.
    + apply Z.ltb_lt in Before;assert(Length:Z.to_nat(ending-i)=Datatypes.S(Z.to_nat(ending-(i+1))))by lia.
      rewrite Length;cbn[firstn asciiCount];rewrite ascii_class_zero.
      destruct(UB b<?128);[rewrite IH by lia;rewrite Nat2Z.inj_succ;lia|lia].
    + apply Z.ltb_ge in Before;assert(Eq:ending-i=0)by lia;rewrite Eq;change(Z.to_nat 0)with 0%nat;cbn[firstn asciiCount];lia.
Qed.
Theorem ascii_scan_count m ending index : U index<=U ending ->
  U(escapeScan m asciiClasses ending index)=U index+Z.of_nat(asciiCount(frontSlice m ending index)).
Proof. intro Order;rewrite escape_scan_unsigned by exact Order;unfold scanN;apply ascii_scan_tail;exact Order. Qed.
Theorem ascii_scan_index m ending index : U index<=U ending ->
  Z.to_nat(U(escapeScan m asciiClasses ending index))=(Z.to_nat(U index)+asciiCount(frontSlice m ending index))%nat.
Proof.
  intro Order;rewrite ascii_scan_count by exact Order;rewrite Z2Nat.inj_add by(pose proof(U_range index);lia);rewrite Nat2Z.id;reflexivity.
Qed.
Theorem front_remaining_after_ascii m ending index : U index<=U ending ->
  frontRemaining m ending(escapeScan m asciiClasses ending index)=skipn(asciiCount(frontSlice m ending index))(frontRemaining m ending index).
Proof. intro Order;unfold frontRemaining;rewrite ascii_scan_index by exact Order;rewrite skipn_skipn;f_equal;lia. Qed.
Print Assumptions ascii_scan_count.
End AguaLFrontAsciiScan.
