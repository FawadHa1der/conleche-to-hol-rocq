(** The exact zero-extended byte sequence copied by an optimized plain
    string run, indexed by the real scan result. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontEscapeRun AguaLFrontEscapeRunFacts.
Import X64Words AguaL AguaLFrontInputList AguaLFrontEscapeRun AguaLFrontEscapeRunFacts.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontPlainWords.
Definition escapeRunWords m classes ending index :=
  map(fun n=>W(UB(getD(B 0)(bytes m 243)(U index+Z.of_nat n))))
    (seq 0(Z.to_nat(U(sub(escapeScan m classes ending index)index)))).
Local Opaque word byte U W add sub escapeScan.
Lemma escape_run_words_length m classes ending index :
  Z.of_nat(List.length(escapeRunWords m classes ending index))=U(sub(escapeScan m classes ending index)index).
Proof. unfold escapeRunWords;rewrite map_length,seq_length,Z2Nat.id;[reflexivity|apply(U_range _)]. Qed.
Lemma escape_run_words_at m classes ending index n :
  (n<List.length(escapeRunWords m classes ending index))%nat ->
  nth n(escapeRunWords m classes ending index)(W 0)=
    W(UB(getD(B 0)(bytes m 243)(U index+Z.of_nat n))).
Proof.
  unfold escapeRunWords;intro Inside;rewrite map_length,seq_length in Inside.
  rewrite(@nth_indep word
    (map(fun n=>W(UB(getD(B 0)(bytes m 243)(U index+Z.of_nat n))))
      (seq 0(Z.to_nat(U(sub(escapeScan m classes ending index)index)))) ) n (W 0)
    (W(UB(getD(B 0)(bytes m 243)(U index+Z.of_nat 0)))))
    by(rewrite map_length,seq_length;exact Inside).
  rewrite(@map_nth nat word(fun n=>W(UB(getD(B 0)(bytes m 243)(U index+Z.of_nat n))))
    (seq 0(Z.to_nat(U(sub(escapeScan m classes ending index)index)))) 0%nat n).
  rewrite seq_nth by exact Inside;reflexivity.
Qed.
Lemma escape_run_words_get m classes ending index i :
  0<=i<U(sub(escapeScan m classes ending index)index) ->
  getD(W 0)(escapeRunWords m classes ending index)i=
    W(UB(getD(B 0)(bytes m 243)(U index+i))).
Proof.
  intro Inside;replace i with(Z.of_nat(Z.to_nat i))by(rewrite Z2Nat.id;lia).
  rewrite getD_natural,escape_run_words_at;[reflexivity|].
  apply Nat2Z.inj_lt;rewrite escape_run_words_length,Z2Nat.id;lia.
Qed.
Print Assumptions escape_run_words_get.
End AguaLFrontPlainWords.
