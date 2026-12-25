(** Public admission, query recognition and weak-head success are
    three different observations. The selection procedure reads all
    requested names, including calls hidden below an assumption. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData
  PickTable NeutralRead NeutralCost NeutralAdmit.
From Joint Require MixedOld MixedNew MixedFast.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition p:=index 41.
Definition q:=index 3.
Definition r:=index 70.
Definition z:=index 19.
Definition b:=arr (arr (leaf 0) (leaf 0)) (leaf 0).
Definition x:=EBVar 0.
Definition g:=ctx [b].
Definition ns:=[q;p;r].
Definition stub:=ax ns b 0.
Definition cycle:=node ns b 0 [0].
Definition forward:=node ns b 1 [0].
Definition old:=[forward;stub].
Definition start:=[ask ns b 0 None;ask ns b 1 (Some [0])].
Definition fresh:=ask ns b 2 None.
Definition added:=ax ns b 2::old.

(** No requests. The first requested old name determines the
    non-leaf domain. Reversing shadow order exposes a cycle. *)
Example shadow :
  MixedFast.run [stub;cycle] [] [q;q] 0=Some ([q],b,[0;0],[stub;cycle]) /\
  MixedFast.run [cycle;stub] [] [q;q] 0=None /\
  MixedFast.run [cycle;stub] [] [] 0=Some ([],leaf 0,[],[cycle;stub]) /\
  whnf 2 [stub;cycle] [] g (calls ns [0;0] x)=Accept (calls ns [0;0] x).
Proof. vm_compute. repeat split. Qed.

(** The assumption is the final request and has no old dependencies.
    The untouched query suffix p nevertheless needs both p and q. *)
Example query_only :
  check_declarations 32 [] start=Accept old /\
  check_declarations 2 old [fresh]=Accept added /\
  MixedFast.run old [fresh] [r] 2=Some ([],b,[0],added) /\
  MixedFast.run old [fresh] [r;p] 2=Some ([q;p],b,[2;1],added) /\
  MixedFast.run old [fresh] [r;p] 1=None /\
  check_declarations 1 old [fresh]=Decline OutOfFuel /\
  plan (costs [None;Some [0];None]) [2;1]=(0,[2;1]) /\
  check 32 added [] g (calls ns [2;1] x) (paint b)=Accept tt /\
  whnf 2 added [] g (calls ns [2;1] x)=Accept (calls ns [2;1] x).
Proof. vm_compute. repeat split. Qed.

Definition more:=[ask ns b 1 (Some [0]);fresh].
Definition src:=calls ns [1;2;0] x.
Definition dst:=calls ns [0;2;0] x.

(** The projected definitions retain names and syntax dependencies.
    Running their bodies would incorrectly eliminate both terminals. *)
Example projection :
  MixedFast.run [stub] more [p;r;q] 32=Some ([q],b,[1;2;0],added) /\
  check_declarations 32 [stub] more=Accept added /\
  check_declarations 32 (MixedOld.project [stub]) (map MixedNew.project more)=
    Accept (MixedOld.project added) /\
  whnf 3 added [] g src=Accept dst /\
  whnf 3 (MixedOld.project added) [] g src=Accept x /\
  check 32 added [] g dst (paint b)=Accept tt /\
  check_defeq 32 added [] g src dst=Accept tt.
Proof. vm_compute. repeat split. Qed.

Definition hidden:=calls [r;z] [0;1] x.
Example missing :
  check_declarations 2 old [fresh]=Accept added /\
  MixedFast.run old [fresh] [r;z] 2=None /\
  whnf 2 added [] g hidden=Accept hidden /\
  check 32 added [] g hidden (paint b)=Reject UnknownConstant /\
  whnf 3 (MixedOld.project added) [] g hidden=Reject UnknownConstant.
Proof. vm_compute. repeat split. Qed.

Theorem no_dictionary :
  ~exists prior a,MixedFast.form prior a old [fresh] [r;z].
Proof.
  intro possible.
  destruct (proj2 (@MixedFast.exact old [fresh] [r;z] 2 added)
    (conj possible (proj1 (proj2 query_only)))) as (prior & a & w & yes).
  rewrite (proj1 (proj2 missing)) in yes. discriminate.
Qed.

(** Even a well-typed missing dependency may lie outside the
    forwarding grammar. Installing the eta expansion below repairs
    the prior lookup and the public call check. The reader still
    rejects the suffix, which weak-head execution never examines. *)
Definition eta:=ELam NameAnon BDefault (paint b)
  (ELam NameAnon BDefault (paint (D (leaf 0))) (EApp (EBVar 1) (EBVar 0))).
Definition proposal:=submit exposed z [] (paint (D b)) eta.
Definition expanded:=entry exposed z [] (paint (D b)) eta::old.
Definition completed:=ax ns b 2::expanded.

Example typed_suffix :
  check_declarations 5 old [proposal]=Accept expanded /\
  check_declarations 2 expanded [fresh]=Accept completed /\
  check 5 completed [] g hidden (paint b)=Accept tt /\
  whnf 2 completed [] g hidden=Accept hidden /\
  MixedFast.run expanded [fresh] [r] 2=Some ([],b,[0],completed) /\
  MixedFast.run expanded [fresh] [r;z] 2=None.
Proof. vm_compute. repeat split. Qed.

Theorem outside :
  ~exists prior a,MixedFast.form prior a expanded [fresh] [r;z].
Proof.
  intro possible.
  destruct (proj2 (@MixedFast.exact expanded [fresh] [r;z] 2 completed)
    (conj possible (proj1 (proj2 typed_suffix)))) as (prior & a & w & yes).
  destruct typed_suffix as (_ & _ & _ & _ & _ & none).
  pose proof (eq_trans (eq_sym none) yes) as contradiction. discriminate contradiction.
Qed.

(** A malformed assumption cannot be recovered as an identity by
    the projection, even when its name and domain would fit. *)
Example unsafe :
  let bad:=InputAxiom r [] (paint (D b)) true in
  MixedFast.run old [bad] [r] 32=None /\
  check_declarations 32 old [bad]=Decline UnsupportedDeclaration /\
  MixedFast.run old [ask ns b 0 None] [q] 32=None /\
  check_declarations 32 old [ask ns b 0 None]=Reject DuplicateDeclaration.
Proof. vm_compute. repeat split. Qed.

Print Assumptions shadow.
Print Assumptions query_only.
Print Assumptions projection.
Print Assumptions missing.
Print Assumptions no_dictionary.
Print Assumptions typed_suffix.
Print Assumptions outside.
Print Assumptions unsafe.
