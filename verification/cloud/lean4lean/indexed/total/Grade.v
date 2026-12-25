(** Compute the exact depth needed to eliminate head lets without
    executing substitution. Each binding stores the depth needed
    if control reaches its initializer. Trailing metadata is free. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax.
From Peel Require Strip.
From Zeta Require Swap Sweep Refinement.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition delay n:=match n with 0=>0 | S _=>S n end.
Fixpoint grade (env:list nat) y :=
  match y with
  | EBVar i=>nth i env 0
  | EMData x=>delay (grade env x)
  | ELet _ _ v b _=>S (grade (grade env v::env) b)
  | _=>0
  end.

Lemma shifted i (a p e:list nat) :
  nth (if length p <=? i then length a+i else i) (p++a++e) 0=nth i (p++e) 0.
Proof.
  induction p as [|x p ih] in i|-*.
  - change (nth (length a+i) (a++e) 0=nth i e 0).
    induction a;[reflexivity|exact IHa].
  - destruct i as [|i];[reflexivity|].
    cbn [length Nat.leb]. rewrite Nat.add_succ_r.
    specialize (ih i). destruct (length p <=? i);exact ih.
Qed.

Lemma weaken y a p e :
  grade (p++a++e) (lift (length a) (length p) y)=grade (p++e) y.
Proof.
  induction y in p|-*;cbn [grade lift];try reflexivity.
  - apply shifted.
  - rewrite IHy2. f_equal. exact (IHy3 (grade (p++e) y2::p)).
  - now rewrite IHy.
Qed.

Lemma insert i v (p e:list nat) :
  grade (p++e) (subst (length p) v (EBVar i))=nth i (p++grade e v::e) 0.
Proof.
  cbn [subst]. destruct (Nat.eqb_spec i (length p)) as [->|ne].
  - change (grade (p++e) (Swap.up (length p) v)=nth (length p) (p++grade e v::e) 0).
    rewrite Swap.lifted. pose proof (@weaken v p [] e) as W. cbn [app length] in W. rewrite W. clear W.
    induction p;[reflexivity|exact IHp].
  - cbn [grade]. induction p as [|x p ih] in i,ne|-*.
    + destruct i;[contradiction|reflexivity].
    + destruct i as [|i];[reflexivity|]. cbn [length Nat.ltb].
      replace (S (length p) <? S i) with (length p <? i) by reflexivity.
      specialize (ih i ltac:(cbn [length] in ne;lia)).
      destruct (Nat.ltb_spec (length p) i);[destruct i;[lia|exact ih]|exact ih].
Qed.

Theorem substitute b v p e :
  grade (p++e) (subst (length p) v b)=grade (p++grade e v::e) b.
Proof.
  induction b in p|-*;try reflexivity.
  - apply insert.
  - cbn [subst grade]. rewrite IHb2. f_equal. exact (IHb3 (grade (p++grade e v::e) b2::p)).
  - cbn [subst grade]. now rewrite IHb.
Qed.

Lemma contract n ty v b flag :
  grade [] (ELet n ty v b flag)=S (grade [] (instantiate b v)).
Proof. cbn [grade]. f_equal. symmetry. exact (@substitute b v [] []). Qed.

Lemma clear y : Refinement.pending (Strip.bare y)=false <-> grade [] y=0.
Proof.
  induction y;try (split;reflexivity).
  - destruct n;split;reflexivity.
  - split;discriminate.
  - cbn [Strip.bare grade]. rewrite IHy. destruct (grade [] y);cbn [delay];lia.
Qed.

Theorem settled k y :
  Refinement.pending (Strip.bare (Sweep.reduce k y))=false <-> grade [] y<=k.
Proof.
  induction k as [|k ih] in y|-*.
  - cbn [Sweep.reduce]. rewrite clear. lia.
  - destruct y;try (rewrite clear;cbn [Sweep.reduce grade];lia).
    + destruct n;rewrite clear;cbn [Sweep.reduce grade nth];lia.
    + rewrite contract. cbn [Sweep.reduce Strip.bare]. rewrite ih. lia.
    + cbn [Sweep.reduce Strip.bare grade]. rewrite ih. destruct (grade [] y);cbn [delay];lia.
Qed.

Theorem least k y :
  (forall m, k<=m -> Sweep.reduce m y=Sweep.reduce k y) <-> grade [] y<=k.
Proof.
  split.
  - intro same. apply settled. rewrite <- (same (k+grade [] y)) by lia.
    apply settled. lia.
  - intros enough m le. apply Refinement.fixed;[exact le|now apply settled].
Qed.

Fixpoint weight y :=
  match y with
  | EMData x=>S (weight x)
  | ELet _ _ v b _=>S (weight v + weight b)
  | _=>0
  end.

Lemma bounded y e n :
  Forall (fun d=>d<=n) e -> grade e y<=weight y+n.
Proof.
  induction y in e,n|-*;cbn [grade weight];intro ok;try lia.
  - clear -ok. induction ok as [|a l le all ih] in n0|-*.
    + destruct n0;cbn;lia.
    + destruct n0;[exact le|apply ih].
  - specialize (IHy2 e n ok). specialize (IHy3 (grade e y2::e) (weight y2+n)).
    assert (extra:Forall (fun d => d<=weight y2+n) (grade e y2::e)).
    { constructor;[exact IHy2|]. eapply Forall_impl;[|exact ok]. cbn. intros;lia. }
    specialize (IHy3 extra). lia.
  - specialize (IHy e n ok). destruct (grade e y);cbn [delay];lia.
Qed.

Corollary linear y : grade [] y<=weight y.
Proof. pose proof (@bounded y [] 0 (Forall_nil _)). lia. Qed.

Print Assumptions shifted.
Print Assumptions weaken.
Print Assumptions insert.
Print Assumptions substitute.
Print Assumptions contract.
Print Assumptions clear.
Print Assumptions settled.
Print Assumptions least.
Print Assumptions bounded.
Print Assumptions linear.
