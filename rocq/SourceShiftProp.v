(** Proposition fast readers commute with annotated free-variable shifting.
    Stored type queries retain the same environment; wrappers and projection
    gates are read in exactly their original order. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity MajorPreparation PropRead
  SourceFrame SourceShift SourceShiftFrames.
Import ListNotations.
Unset Implicit Arguments.
Module SourceShiftProp.
Import BlockInstallation BlockPositivity SourceFrame SourceShift PropRead.
Lemma residual:forall p o,residualPW(option_map(shift p)o)=residualPW o.
Proof. intros p[[]|];cbn[option_map shift residualPW];try reflexivity;destruct(p<=?n);reflexivity. Qed.
Lemma lam_projection:forall e p k,lamProj k(shift p e)=lamProj k e.
Proof. induction e;intros;cbn[shift lamProj];try reflexivity;[destruct(p<=?n);reflexivity|apply IHe2]. Qed.
Lemma num_args:forall e p,numArgs(shift p e)=numArgs e.
Proof. induction e;intro p;cbn[shift numArgs];try congruence;destruct(p<=?n);reflexivity. Qed.
Lemma binder:forall k e p,binderDom k(shift p e)=option_map(shift p)(binderDom k e).
Proof.
  induction k;intros e p;destruct e;cbn[shift binderDom option_map];try reflexivity;try apply IHk;destruct(p<=?n);reflexivity.
Qed.
Theorem unwrap:forall fuel env e p,unwrapIdDefs env fuel(shift p e)=shift p(unwrapIdDefs env fuel e).
Proof.
  induction fuel;intros env e p;[reflexivity|].
  cbn[unwrapIdDefs];rewrite SourceShift.head;destruct(getAppFn e);cbn[shift];try reflexivity.
  - destruct(p<=?n);reflexivity.
  - destruct(Env_find env n)as[ci|];[destruct ci|];try reflexivity.
    destruct(lamProj 0 value)as[[k j]|];[|reflexivity].
    rewrite SourceShift.args,length_map.
    destruct((k<=?length(getAppArgs e))&&(length(getAppArgs e)=?k));[|reflexivity].
    rewrite(map_nth(shift p)(getAppArgs e)e(k-1-j));apply IHfuel.
Qed.
Theorem peel:forall k env e p,peelPisW env k(shift p e)=option_map(shift p)(peelPisW env k e).
Proof.
  induction k;intros env e p;[cbn[peelPisW];rewrite unwrap;reflexivity|].
  assert(tail:forall e,
    (match unwrapIdDefs env 4(shift p e)with EForall _ b=>peelPisW env k b|_=>None end)=
    option_map(shift p)(match unwrapIdDefs env 4 e with EForall _ b=>peelPisW env k b|_=>None end)).
  { intro x;rewrite unwrap;destruct(unwrapIdDefs env 4 x);cbn[shift option_map];try reflexivity;
      [destruct(p<=?n);reflexivity|apply IHk]. }
  pose proof(tail e)as ht;destruct e;cbn[shift peelPisW];try apply IHk;try exact ht.
  cbn[shift]in ht;destruct(p<=?n);exact ht.
Qed.
Lemma residual_peel:forall env n T p,residualPW(peelPisW env n(shift p T))=residualPW(peelPisW env n T).
Proof. intros;rewrite peel,residual;reflexivity. Qed.
Lemma head_type:forall env root d e n p,
  headTypePW env(shift p root)d(shift p e)n=headTypePW env root d e n.
Proof.
  intros;destruct e;cbn[shift headTypePW];try reflexivity.
  - destruct(n0<?d);[|reflexivity];rewrite binder;destruct(binderDom(d-1-n0)root);[apply residual_peel|reflexivity].
  - destruct(p<=?n0);cbn[headTypePW];[apply residual_peel|reflexivity].
Qed.
Theorem type_sort_go:forall T env root d p,
  typeSortPWGo env(shift p root)(shift p T)d=typeSortPWGo env root T d.
Proof.
  induction T;intros env root d p.
  - exact(head_type env root d(EBVar n)0 p).
  - pose proof(head_type env root d(EFVar n T)0 p)as h;cbn[shift]in *;destruct(p<=?n);exact h.
  - reflexivity.
  - reflexivity.
  - change(headTypePW env(shift p root)d(getAppFn(shift p(EApp T1 T2)))(numArgs(shift p(EApp T1 T2)))=
      headTypePW env root d(getAppFn(EApp T1 T2))(numArgs(EApp T1 T2))).
    rewrite SourceShift.head,num_args;apply head_type.
  - reflexivity.
  - apply IHT2.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.
Theorem type_sort:forall env T p,typeSortPW env(shift p T)=typeSortPW env T.
Proof. intros;apply type_sort_go. Qed.
Theorem head_proof:forall env e p,headProofPW env(shift p e)=headProofPW env e.
Proof.
  intros;destruct e;cbn[shift headProofPW];try reflexivity.
  destruct(p<=?n);cbn[headProofPW];[apply type_sort|reflexivity].
Qed.
Theorem proof_reader:forall e env p,proofPW env(shift p e)=proofPW env e.
Proof.
  induction e;intros;try(solve[cbn[shift proofPW];first[apply IHe1|apply IHe2|apply IHe3]]).
  all:try(solve[cbn[shift proofPW];reflexivity]).
  - pose proof(head_proof env(EFVar n e)p)as h;cbn[shift proofPW];cbn[shift]in h;destruct(p<=?n);exact h.
Qed.
Theorem fast_queries:forall env e p,
  notProofFast env(shift p e)=notProofFast env e /\isProofFast env(shift p e)=isProofFast env e.
Proof. intros;unfold notProofFast,isProofFast;rewrite proof_reader;auto. Qed.
End SourceShiftProp.
Print Assumptions SourceShiftProp.peel.
Print Assumptions SourceShiftProp.fast_queries.
