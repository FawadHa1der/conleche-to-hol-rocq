(** Whenever the real maximal plain-run scan stops before the bounded
    input end, its next physical source byte is exactly a backslash. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputSlice AguaLFrontPlainScan AguaLFrontPlainSuffix
  AguaLFrontEscapeLoopCode AguaLFrontEscapeRun AguaLFrontEscapeRunFacts.
Import ListNotations X64Words AguaL AguaLFrontInputSlice AguaLFrontPlainScan AguaLFrontPlainSuffix
  AguaLFrontEscapeLoopCode AguaLFrontEscapeRun AguaLFrontEscapeRunFacts.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontPlainBoundary.
Local Opaque word byte U W B UB add sub escapeScan.
Theorem plain_scan_backslash m ending index : U index<=U ending ->
  U ending<=Z.of_nat(List.length(bytes m 243)) -> U(escapeScan m escapeClasses ending index)<U ending ->
  exists rest,frontRemaining m ending(escapeScan m escapeClasses ending index)=92%nat::rest.
Proof.
  intros Order End Before.
  pose proof(front_remaining_length m ending index Order End)as Length.
  rewrite front_remaining_slice,length_map in Length.
  pose proof(escape_plain_count m ending index Order)as Count;rewrite escape_run_count in Count by exact Order.
  change(U(escapeScan m escapeClasses ending index)-U index=Z.of_nat(plainCount(frontSlice m ending index)))in Count.
  assert(Inside:(plainCount(frontSlice m ending index)<List.length(frontSlice m ending index))%nat)by lia.
  assert(Head:nth 0(frontRemaining m ending(escapeScan m escapeClasses ending index))0%nat=92%nat).
  { rewrite front_remaining_after_plain by exact Order;rewrite nth_skipn,Nat.add_0_r,front_remaining_slice.
    change(nth(plainCount(frontSlice m ending index))(map(fun b=>Z.to_nat(UB b))(frontSlice m ending index))
      (Z.to_nat(UB(B 0)))=92%nat).
    rewrite(@map_nth byte nat(fun b=>Z.to_nat(UB b))(frontSlice m ending index)(B 0)(plainCount(frontSlice m ending index))),
      (plain_count_stop _ Inside);reflexivity. }
  destruct(frontRemaining m ending(escapeScan m escapeClasses ending index))as[|b rest]eqn:Remaining;
    cbn[nth]in Head;[discriminate|subst b;exists rest;reflexivity].
Qed.
Print Assumptions plain_scan_backslash.
End AguaLFrontPlainBoundary.
