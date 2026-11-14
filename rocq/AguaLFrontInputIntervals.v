(** Physical input windows split at an ordered cursor. These identities
    expose the raw-byte prefix consumed by the validating string loop. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontInputSlice.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontInputSlice.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInputIntervals.
Lemma input_interval_split {A}(input:list A) i j k : (i<=j<=k)%nat ->
  skipn i(firstn k input)=skipn i(firstn j input)++skipn j(firstn k input).
Proof.
  intros[Before End].
  pose proof(skipn_firstn_comm i j(firstn k input))as Slice.
  rewrite firstn_firstn,Nat.min_l in Slice by exact End.
  rewrite Slice.
  rewrite <-(firstn_skipn(j-i)(skipn i(firstn k input)))at 1.
  rewrite skipn_skipn;replace(j-i+i)%nat with j by lia;reflexivity.
Qed.
Local Opaque word byte U W.
Theorem front_remaining_split m start middle ending : U start<=U middle<=U ending ->
  frontRemaining m ending start=frontRemaining m middle start++frontRemaining m ending middle.
Proof.
  intro Order;unfold frontRemaining;apply input_interval_split;
    pose proof(U_range start);pose proof(U_range middle);pose proof(U_range ending);lia.
Qed.
Print Assumptions front_remaining_split.
End AguaLFrontInputIntervals.
