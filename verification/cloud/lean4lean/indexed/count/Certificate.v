(** A compact check of a proposed list of binary register values.
    No search needed for the positive side of large examples. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From Count Require Import Chain.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition sum_in (s:list N) x :=
  existsb (fun a=>existsb (fun b=>N.eqb (a+b) x) s) s.

Fixpoint valid (xs:list N) :=
  match xs with
  | []=>false
  | [x]=>N.eqb x 1
  | x::rest=>sum_in rest x && valid rest
  end.

Lemma sound xs : valid xs=true -> chain (map N.to_nat xs).
Proof.
  induction xs as [|x t ih];[discriminate|].
  destruct t as [|y t].
  - cbn [valid]. intro eq. apply N.eqb_eq in eq. subst. constructor.
  - change ((sum_in (y::t) x && valid (y::t))%bool=true -> chain (map N.to_nat (x::y::t))).
    rewrite Bool.andb_true_iff. intros [inside ok].
    apply existsb_exists in inside as (a & i & inside).
    apply existsb_exists in inside as (b & j & eq).
    apply N.eqb_eq in eq. subst x. rewrite map_cons,N2Nat.inj_add.
    apply next;[apply ih|apply in_map|apply in_map];assumption.
Qed.

Theorem witness n d xs : valid xs=true -> length xs<=S n ->
  hd 0%N xs=N.of_nat (S d) -> fits n d.
Proof.
  intros ok len eq. exists (map N.to_nat xs). split;[now apply sound|].
  split;[now rewrite length_map|]. destruct xs as [|x t];[discriminate|].
  cbn [hd] in eq. left. now rewrite eq,Nat2N.id.
Qed.

Definition boundary :=
  [100001;99873;98336;49168;24584;12292;6146;3073;1537;1536;1024;512;
   256;128;64;32;16;8;4;2;1]%N.
Definition before :=
  [100000;99968;99840;66560;33280;32768;16384;8192;4096;2048;1024;512;
   256;128;64;32;16;8;4;2;1]%N.

Theorem hundred d : N.of_nat (S d)=100001%N -> fits 20 d.
Proof. intro eq. apply (@witness 20 d boundary);[vm_compute;reflexivity|reflexivity|now rewrite eq]. Qed.
Theorem predecessor d : N.of_nat (S d)=100000%N -> fits 20 d.
Proof. intro eq. apply (@witness 20 d before);[vm_compute;reflexivity|reflexivity|now rewrite eq]. Qed.

Print Assumptions sound.
Print Assumptions witness.
Print Assumptions hundred.
Print Assumptions predecessor.

Definition eager_before :=
  [1000000;918016;459008;229504;163968;81984;81920;65536;32768;16384;8192;
   4096;2048;1024;512;256;128;64;32;16;8;4;2;1]%N.
Theorem million d : N.of_nat (S d)=1000000%N -> fits 23 d.
Proof. intro eq. apply (@witness 23 d eager_before);[vm_compute;reflexivity|reflexivity|now rewrite eq]. Qed.
Theorem successor d : N.of_nat (S d)=1000001%N -> fits 24 d.
Proof. intro eq. apply (@witness 24 d (1000001%N::eager_before));[vm_compute;reflexivity|reflexivity|now rewrite eq]. Qed.

Print Assumptions million.
Print Assumptions successor.
