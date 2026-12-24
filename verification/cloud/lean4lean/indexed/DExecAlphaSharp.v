(** The least number of forks that can falsify the inference
    forecast without the bounded alpha term, and the largest possible excess at any fixed size. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker.
From Joint Require Import NestedCore BodyChecks SyncDetect ShapeBase DLeafBase DExecLevel DExecAlphaBase DExecInfer.
Import ListNotations.

Fixpoint forks t :=
  match t with leaf => 0 | fork a b => S (forks a + forks b) end.
Fixpoint comb n :=
  match n with 0 => leaf | S m => fork (comb m) leaf end.

Lemma exact_nodes t : nodes t = 26 * forks t + 25.
Proof. induction t;cbn [nodes forks];lia. Qed.

Lemma miss t : extra t <= forks t - 8.
Proof.
  induction t as [|a ia b ib];[reflexivity|].
  cbn [extra]. rewrite exact_nodes. cbn [forks].
  destruct (Nat.leb_spec (26*S (forks a + forks b)+25) 256);lia.
Qed.

Lemma square t : 2 + extra (fork t t) <= 3 + (forks t - 8).
Proof.
  pose proof (miss t). cbn [extra]. destruct (nodes (fork t t) <=? 256);lia.
Qed.

Lemma size n : forks (comb n) = n.
Proof. induction n;cbn [forks comb];lia. Qed.

Lemma worst n : extra (comb n) = n - 8.
Proof.
  induction n as [|n ih];[reflexivity|].
  cbn [comb extra]. rewrite exact_nodes. cbn [forks]. rewrite size.
  destruct (Nat.leb_spec (26*S (n+0)+25) 256);lia.
Qed.

Lemma rectangular n : 9 <= n -> 2 + extra (fork (comb n) (comb n)) = n - 5.
Proof.
  intro le. cbn [extra]. rewrite exact_nodes. cbn [forks]. rewrite size,worst.
  destruct (Nat.leb_spec (26*S (n+n)+25) 256);lia.
Qed.

Theorem excess t k : price t k - infer_cost t k <= forks t - 14.
Proof.
  pose proof (square t). unfold price,infer_cost. lia.
Qed.

Theorem small t k : forks t < 15 -> price t k = infer_cost t k.
Proof.
  intro le. pose proof (square t). unfold price,infer_cost. lia.
Qed.

Theorem attained n : price (comb n) 0 - infer_cost (comb n) 0 = n - 14.
Proof.
  destruct (le_lt_dec 9 n).
  - pose proof (rectangular n l).
    destruct n as [|n];[lia|]. unfold price,infer_cost.
    change (spine (comb (S n))) with 3. lia.
  - rewrite small by (rewrite size;lia). lia.
Qed.

Theorem witness c j b :
  let t := comb 15 in
  infer_cost t 0 = 9 /\
  synth 9 (gate t 0 c j b) = Decline OutOfFuel /\
  synth 10 (gate t 0 c j b) =
    (if Bool.eqb c b then Accept (target t 0 c j b) else Reject TypeMismatch).
Proof.
  cbv zeta. rewrite !infer_call.
  pose proof (attained 15) as h.
  assert (e : infer_cost (comb 15) 0 = 9) by reflexivity.
  assert (p : price (comb 15) 0 = 10) by lia.
  rewrite e,p. now split.
Qed.

Print Assumptions exact_nodes.
Print Assumptions miss.
Print Assumptions square.
Print Assumptions size.
Print Assumptions worst.
Print Assumptions rectangular.
Print Assumptions excess.
Print Assumptions small.
Print Assumptions attained.
Print Assumptions witness.
