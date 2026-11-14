(** Exact maximal-prefix length of the physical optimized scan. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputSlice AguaLFrontEscapeRun
  AguaLFrontEscapeRunFacts AguaLFrontSkipCode AguaLFrontSkipClass.
Import ListNotations X64Words AguaL AguaLFrontInputSlice AguaLFrontEscapeRun
  AguaLFrontEscapeRunFacts AguaLFrontSkipCode AguaLFrontSkipClass.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSkipCount.
Fixpoint skipCount (p:nat->bool) (input:list byte):=match input with
 |[]=>O|b::rest=>if p(Z.to_nat(UB b))then Datatypes.S(skipCount p rest)else O end.
Local Opaque word byte U W B UB.
Theorem skip_scan_tail p input i ending : i<=ending -> scanTail input(skipClasses p)i ending=
 i+Z.of_nat(skipCount p(firstn(Z.to_nat(ending-i))input)).
Proof.
 revert i;induction input as[|b rest IH];intros i Order.
 - rewrite firstn_nil;cbn[scanTail skipCount];lia.
 - cbn[scanTail];destruct(i<?ending)eqn:Before.
   + apply Z.ltb_lt in Before.
     assert(Length:Z.to_nat(ending-i)=Datatypes.S(Z.to_nat(ending-(i+1))))by lia.
     rewrite Length;cbn[firstn skipCount];rewrite skip_class_zero.
     destruct(p(Z.to_nat(UB b)));[rewrite IH by lia;rewrite Nat2Z.inj_succ;lia|lia].
   + apply Z.ltb_ge in Before;assert(Eq:ending-i=0)by lia;rewrite Eq;
     change(Z.to_nat 0)with 0%nat;cbn[firstn skipCount];lia.
Qed.
Theorem skip_scan_count p m ending index : U index<=U ending ->
 U(escapeScan m(skipClasses p)ending index)=U index+Z.of_nat(skipCount p(frontSlice m ending index)).
Proof. intro Order;rewrite escape_scan_unsigned by exact Order;unfold scanN;apply skip_scan_tail;exact Order. Qed.
Print Assumptions skip_scan_count.
End AguaLFrontSkipCount.
