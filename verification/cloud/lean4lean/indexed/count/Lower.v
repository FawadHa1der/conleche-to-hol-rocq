(** Finite nonexistence certificates by the verified search.
    These target weights are one greater than expansion counts. *)
From Stdlib Require Import NArith.
From Count Require Search.

Example normal_last : Search.test 19 100000%N=false.
Proof. vm_compute. reflexivity. Qed.
Example normal_limit : Search.test 19 100001%N=false.
Proof. vm_compute. reflexivity. Qed.
Example eager_last : Search.test 22 1000000%N=false.
Proof. vm_compute. reflexivity. Qed.
Example eager_limit : Search.test 22 1000001%N=false.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions normal_last.
Print Assumptions normal_limit.
Print Assumptions eager_last.
Print Assumptions eager_limit.

From LeanPort Require Import WhnfPolicy.
From Count Require Limits Spectrum.

Theorem normal n :
  (Spectrum.possible n (Nat.pred normal_whnf_rounds) <-> 20<=n) /\
  (Spectrum.possible n normal_whnf_rounds <-> 20<=n).
Proof. exact (Limits.ordinary normal_last normal_limit n). Qed.

Theorem eager :
  (forall n,Spectrum.possible n (Nat.pred eager_whnf_rounds) <-> 23<=n) /\
  (forall n,Spectrum.possible n eager_whnf_rounds -> 23<=n) /\
  (forall n,24<=n -> Spectrum.possible n eager_whnf_rounds).
Proof. exact (Limits.eager eager_last eager_limit). Qed.

Print Assumptions normal.
Print Assumptions eager.
