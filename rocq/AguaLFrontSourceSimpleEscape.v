(** Exact boolean decision form of the source simple-escape table. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import Scan.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceSimpleEscape.
Lemma nat_eq_z a b : Nat.eqb a b=Z.eqb(Z.of_nat a)(Z.of_nat b).
Proof.
 destruct(Nat.eqb a b)eqn:N;destruct(Z.eqb(Z.of_nat a)(Z.of_nat b))eqn:Z;try reflexivity;
 apply Nat.eqb_eq in N || apply Nat.eqb_neq in N;
 apply Z.eqb_eq in Z || apply Z.eqb_neq in Z;lia.
Qed.
Lemma simple_escape_decision n : Scan.simpleEscape n=
 if Nat.eqb n 34||(Nat.eqb n 92||Nat.eqb n 47) then Some n
 else if Nat.eqb n 98 then Some 8%nat else if Nat.eqb n 102 then Some 12%nat
 else if Nat.eqb n 110 then Some 10%nat else if Nat.eqb n 114 then Some 13%nat
 else if Nat.eqb n 116 then Some 9%nat else None.
Proof. do 118(destruct n as[|n];[reflexivity|]);reflexivity. Qed.
Print Assumptions simple_escape_decision.
End AguaLFrontSourceSimpleEscape.
