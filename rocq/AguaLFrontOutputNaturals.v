(** The emitted plain-copy word trace is exactly the maximal raw prefix
    of the bounded natural-byte input used by the source scanner. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputSlice AguaLFrontInputSliceRead
  AguaLFrontPlainScan AguaLFrontPlainWords AguaLFrontEscapeLoopCode AguaLFrontEscapeRun.
Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputSlice AguaLFrontInputSliceRead AguaLFrontPlainScan
  AguaLFrontPlainWords AguaLFrontEscapeLoopCode AguaLFrontEscapeRun.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontOutputNaturals.
Definition outputNaturals values:=map(fun value=>Z.to_nat(U value))values.
Local Opaque word byte U W B UB add sub escapeScan.
Lemma escape_run_words_plain_length m ending index : U index<=U ending ->
  List.length(escapeRunWords m escapeClasses ending index)=plainCount(frontSlice m ending index).
Proof.
  intro Order;apply Nat2Z.inj;rewrite escape_run_words_length,escape_plain_count by exact Order;reflexivity.
Qed.
Theorem plain_words_natural m ending index : U index<=U ending ->
  outputNaturals(escapeRunWords m escapeClasses ending index)=
    firstn(plainCount(frontSlice m ending index))(frontRemaining m ending index).
Proof.
  intro Order;pose proof(plain_count_length(frontSlice m ending index))as Count.
  assert(Length:List.length(frontRemaining m ending index)=List.length(frontSlice m ending index)).
  { rewrite front_remaining_slice,length_map;reflexivity. }
  apply(@nth_ext nat _ _ 0%nat 0%nat).
  - unfold outputNaturals;rewrite length_map,escape_run_words_plain_length by exact Order.
    rewrite length_firstn,Length,Nat.min_l by exact Count;reflexivity.
  - intros n Inside;unfold outputNaturals in *;rewrite length_map,escape_run_words_plain_length in Inside by exact Order.
    change(nth n(map(fun value:word=>Z.to_nat(U value))(escapeRunWords m escapeClasses ending index))
      (Z.to_nat(U(W 0)))=nth n(firstn(plainCount(frontSlice m ending index))(frontRemaining m ending index))0%nat).
    rewrite(@map_nth word nat(fun value=>Z.to_nat(U value))(escapeRunWords m escapeClasses ending index)(W 0)n).
    rewrite escape_run_words_at by(rewrite escape_run_words_plain_length by exact Order;exact Inside).
    rewrite(word_constant_value(UB(getD(B 0)(bytes m 243)(U index+Z.of_nat n))))
      by(pose proof(UB_range(getD(B 0)(bytes m 243)(U index+Z.of_nat n)));unfold wordModulus;lia).
    rewrite nth_firstn,(proj2(Nat.ltb_lt _ _)Inside),front_remaining_at by(rewrite Length;lia).
    reflexivity.
Qed.
Print Assumptions plain_words_natural.
End AguaLFrontOutputNaturals.
