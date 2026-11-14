(** The actual Scan8 plain run is exactly the maximal backslash-free
    prefix of the supplied bounded input slice. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontEscapeClass
  AguaLFrontEscapeLoopCode AguaLFrontEscapeRun AguaLFrontEscapeRunFacts.
Import ListNotations X64Words AguaL AguaLFrontEscapeClass AguaLFrontEscapeLoopCode
  AguaLFrontEscapeRun AguaLFrontEscapeRunFacts.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontPlainScan.
Local Opaque word byte U W B UB.
Fixpoint plainCount (input:list byte) : nat := match input with
  | []=>O | b::rest=>if Z.eqb(UB b)92 then O else Datatypes.S(plainCount rest) end.
Lemma plain_count_length input : (plainCount input<=List.length input)%nat.
Proof. induction input;cbn[plainCount List.length];[lia|destruct(Z.eqb(UB a)92);lia]. Qed.
Lemma plain_count_prefix input :
  Forall(fun b=>UB b<>92)(firstn(plainCount input)input).
Proof.
  induction input as [|b rest IH];[constructor|].
  cbn [plainCount];destruct(Z.eqb(UB b)92)eqn:Slash;[constructor|].
  cbn [firstn];constructor;[apply Z.eqb_neq;exact Slash|exact IH].
Qed.
Lemma plain_count_stop input : (plainCount input<List.length input)%nat ->
  UB(nth(plainCount input)input(B 0))=92.
Proof.
  induction input as [|b rest IH];[cbn;lia|].
  cbn [plainCount];destruct(Z.eqb(UB b)92)eqn:Slash.
  - intro Inside;cbn[nth];apply Z.eqb_eq;exact Slash.
  - cbn[List.length nth];intro Inside;apply IH;lia.
Qed.
Local Opaque word byte U W B UB.
Theorem scan_tail_plain input i ending : i<=ending ->
  scanTail input escapeClasses i ending=
    i+Z.of_nat(plainCount(firstn(Z.to_nat(ending-i))input)).
Proof.
  revert i;induction input as [|b rest IH];intros i Order.
  - rewrite firstn_nil;cbn[scanTail plainCount];lia.
  - cbn[scanTail];destruct(i<?ending)eqn:Before.
    + apply Z.ltb_lt in Before.
      assert(Length:Z.to_nat(ending-i)=Datatypes.S(Z.to_nat(ending-(i+1))))by lia.
      rewrite Length;cbn[firstn plainCount];rewrite escape_class_zero.
      destruct(Z.eqb(UB b)92);cbn[negb];[lia|].
      rewrite IH by lia;rewrite Nat2Z.inj_succ;lia.
    + apply Z.ltb_ge in Before;assert(Eq:ending-i=0)by lia.
      rewrite Eq;change(Z.to_nat 0)with 0%nat;cbn[firstn plainCount];lia.
Qed.
Theorem escape_plain_count m ending index : U index<=U ending ->
  U(sub(escapeScan m escapeClasses ending index)index)=
    Z.of_nat(plainCount(firstn(Z.to_nat(U ending-U index))(skipZ(bytes m 243)(U index)))).
Proof.
  intro Order;rewrite escape_run_count,escape_scan_unsigned by exact Order.
  unfold scanN;rewrite scan_tail_plain by exact Order;lia.
Qed.
Print Assumptions scan_tail_plain.
Print Assumptions escape_plain_count.
End AguaLFrontPlainScan.
