(** Exact telescope lengths on a valid family. For n declarations the
    earlier procedure emitted 2^(n+1)-2 local variables. The verified
    optimization emits n. Both resulting queries are valid in the
    original LeanPort empty environment. *)
From Joint Require Export StratChainCost.
Import ListNotations Repeated ChainCost.
Set Implicit Arguments.
Unset Strict Implicit.

Module ChainSavings.
Definition process (packed : bool) :=
  if packed then (fun ds => packedHistory ds 0) else (fun ds => lowerHistory ds 0).

Fixpoint increase (packed : bool) i k :=
  let h := slots packed k in
  match i with
  | 0 => h
  | S j => h + increase packed j (2*h)
  end.

Lemma output_length packed i k G x y D p q :
  front i k G x y -> 0 < k ->
  process packed (chain i) G x y = Some (query D p q) ->
  length D = length G + increase packed i k.
Proof.
  revert k G x y. induction i as [|i ih]; intros k G x y h pos run.
  - refine (@step_length packed 0 k G x y D p q h pos _). destruct packed; cbn [process chain
      packedHistory packedOne lowerHistory lowerOne step] in run |- *.
    + destruct (packedConstant (entry 0) 0 G x y) as [[B u v]|] eqn:s;
        [now injection run as -> -> ->|discriminate].
    + destruct (lowerConstant (entry 0) 0 G x y) as [[B u v]|] eqn:s;
        [now injection run as -> -> ->|discriminate].
  - assert (next : match step packed (S i) G x y with
      | Some (query B u v) => process packed (chain i) B u v
      | None => None end = Some (query D p q)) by (destruct packed;exact run).
    destruct (step packed (S i) G x y) as [[B u v]|] eqn:s; [|discriminate].
    pose proof (step_length h pos s) as lengthB.
    pose proof (step_front h pos s) as smaller.
    assert (nz : 0 < 2*slots packed k) by (destruct packed;cbn [slots];lia).
    rewrite (ih _ _ _ _ smaller nz next), lengthB. cbn [increase]. lia.
Qed.

Lemma increase_packed i k : increase true i k = S i.
Proof.
  revert k. induction i; intro k; cbn [increase slots]; [reflexivity|].
  rewrite IHi. lia.
Qed.

Lemma increase_original i k : increase false i k + k = k * 2^(S i).
Proof.
  revert k. induction i as [|i ih]; intro k.
  - cbn [increase slots Nat.pow]. lia.
  - change (k + increase false i (2*k) + k = k * (2 * 2^(S i))).
    pose proof (ih (2*k)). nia.
Qed.

Definition output packed i := process packed (chain i) [] (atLevel i) (atLevel i).

Lemma output_valid packed i : validQuery venv_empty 0 (output packed i).
Proof.
  destruct (chain_ready i) as [E [hist [typed _]]].
  assert (good : VCtxWF E 0 [] /\ VIsDefEqU E 0 [] (atLevel i) (atLevel i)).
  { exact (conj I (ex_intro _ _ typed)). }
  destruct packed; [exact (proj2 (packedHistory_correct hist) good)|
    exact (proj2 (lowerHistory_correct hist) good)].
Qed.

Definition width q :=
  match q with Some (query G _ _) => length G | None => 0 end.

Lemma width_increase packed i : width (output packed i) = increase packed i 2.
Proof.
  pose proof (output_valid packed i) as good.
  destruct (output packed i) as [[D p q]|] eqn:h; [|contradiction].
  exact (@output_length packed i 2 [] (atLevel i) (atLevel i) D p q (@at_front i) ltac:(lia) h).
Qed.

Theorem linear_vs_exponential i :
  width (output true i) = S i /\ width (output false i) + 2 = 2^(S (S i)).
Proof.
  rewrite !width_increase, increase_packed. split; [reflexivity|].
  exact (increase_original i 2).
Qed.

Example depth_twenty :
  width (output true 19) = 20 /\ width (output false 19) + 2 = 2^21.
Proof. exact (linear_vs_exponential 19). Qed.

Example depth_six :
  width (output true 5) = 6 /\ width (output false 5) = 126.
Proof. vm_compute. now split. Qed.

Print Assumptions output_valid.
Print Assumptions linear_vs_exponential.
Print Assumptions depth_twenty.
Print Assumptions depth_six.
End ChainSavings.
