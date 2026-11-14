(** The real has_escape scan predicate detects precisely a backslash in
    the supplied bounded physical byte slice, including its length clamp. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontInputSlice
  AguaLFrontPlainScan AguaLFrontEscapeRun AguaLFrontEscapeRunFacts AguaLFrontEscapeLoopCode AguaLFrontHasEscapeCode.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontInputSlice
  AguaLFrontPlainScan AguaLFrontEscapeRun AguaLFrontEscapeRunFacts AguaLFrontEscapeLoopCode AguaLFrontHasEscapeCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontHasEscapeSlice.
Local Opaque word byte U W B UB add sub escapeScan.
Lemma plain_count_present input : Nat.ltb(plainCount input)(List.length input)=
  existsb(fun b=>Z.eqb(UB b)92)input.
Proof.
  induction input as[|b rest IH];[reflexivity|].
  cbn[plainCount List.length existsb];destruct(Z.eqb(UB b)92);[reflexivity|].
  change(Nat.ltb(plainCount rest)(List.length rest)=existsb(fun b=>Z.eqb(UB b)92)rest);exact IH.
Qed.
Lemma plain_count_source input : Nat.ltb(plainCount input)(List.length input)=
  existsb(Nat.eqb 92)(map(fun b=>Z.to_nat(UB b))input).
Proof.
  rewrite plain_count_present;induction input as[|b rest IH];[reflexivity|].
  cbn[existsb map];rewrite IH;f_equal.
  destruct(Z.eqb(UB b)92)eqn:Z, (Nat.eqb 92(Z.to_nat(UB b)))eqn:N;try reflexivity;
    apply Z.eqb_eq in Z || apply Z.eqb_neq in Z;
    apply Nat.eqb_eq in N || apply Nat.eqb_neq in N;pose proof(UB_range b);lia.
Qed.
Lemma input_length_word m : Z.of_nat(List.length(bytes m 243))<wordModulus ->
  U(len8 m 243)=Z.of_nat(List.length(bytes m 243)).
Proof. intro Size;unfold len8;rewrite word_constant_value;lia. Qed.
Lemma has_escape_end_bound m ending : Z.of_nat(List.length(bytes m 243))<wordModulus ->
  U(hasEscapeEnd m ending)<=Z.of_nat(List.length(bytes m 243)).
Proof.
  intro Size;unfold hasEscapeEnd;rewrite input_length_word by exact Size.
  destruct(Z.of_nat(List.length(bytes m 243))<?U ending)eqn:Before;
    [rewrite input_length_word by exact Size;lia|apply Z.ltb_ge in Before;exact Before].
Qed.
Lemma has_escape_clamp m ending index : Z.of_nat(List.length(bytes m 243))<wordModulus ->
  frontRemaining m(hasEscapeEnd m ending)index=frontRemaining m ending index.
Proof.
  intro Size;unfold hasEscapeEnd;rewrite input_length_word by exact Size.
  destruct(Z.of_nat(List.length(bytes m 243))<?U ending)eqn:Before;[|reflexivity].
  apply Z.ltb_lt in Before;unfold frontRemaining;rewrite input_length_word by exact Size;rewrite Nat2Z.id.
  assert(Length:List.length(frontInput m)=List.length(bytes m 243))by(unfold frontInput;apply length_map).
  rewrite !firstn_all2 by(rewrite Length;pose proof(U_range ending);lia);reflexivity.
Qed.
Theorem has_escape_slice m index ending : Z.of_nat(List.length(bytes m 243))<wordModulus ->
  hasEscapeValue m escapeClasses index ending=
    if existsb(Nat.eqb 92)(frontRemaining m ending index)then W 1 else W 0.
Proof.
  intro Size;rewrite <-(has_escape_clamp m ending index Size);unfold hasEscapeValue.
  set(e:=hasEscapeEnd m ending).
  pose proof(has_escape_end_bound m ending Size)as End;change(U e<=Z.of_nat(List.length(bytes m 243)))in End.
  destruct(U e<=?U index)eqn:Before.
  - apply Z.leb_le in Before.
    assert(Empty:frontRemaining m e index=[]).
    { unfold frontRemaining;apply skipn_all2;rewrite length_firstn;pose proof(Nat.le_min_l(Z.to_nat(U e))(List.length(frontInput m)));lia. }
    rewrite Empty;reflexivity.
  - apply Z.leb_gt in Before.
    pose proof(escape_plain_count m e index ltac:(lia))as Count;rewrite escape_run_count in Count by lia.
    change(U(escapeScan m escapeClasses e index)-U index=Z.of_nat(plainCount(frontSlice m e index)))in Count.
    pose proof(front_remaining_length m e index ltac:(lia)End)as Length;rewrite front_remaining_slice,length_map in Length.
    rewrite front_remaining_slice,<-plain_count_source.
    destruct(U(escapeScan m escapeClasses e index)<?U e)eqn:Scan;
      destruct(Nat.ltb(plainCount(frontSlice m e index))(List.length(frontSlice m e index)))eqn:Present;try reflexivity;
      apply Z.ltb_lt in Scan || apply Z.ltb_ge in Scan;
      apply Nat.ltb_lt in Present || apply Nat.ltb_ge in Present;lia.
Qed.
Print Assumptions has_escape_slice.
End AguaLFrontHasEscapeSlice.
