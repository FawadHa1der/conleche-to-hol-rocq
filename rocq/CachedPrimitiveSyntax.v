(** Exact plain optimized substitution/abstraction descents from ExprOpsC,
    with source bound cutoffs. The state wrappers retain the input state.
    Pointer-keyed sharing is outside this structural value correspondence. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity SourceIdentitySpines
  CachedState CachedLevelSubstitution.
Unset Implicit Arguments.
Module CachedPrimitiveSyntax.
Import BlockInstallation BlockPositivity CachedState.
Fixpoint instantiate1P v e d:=if Nat.leb(bvarBound e)d then e else match e with
  |EBVar i=>if Nat.eqb i d then v else if d <? i then EBVar(i-1)else e
  |EApp a b=>EApp(instantiate1P v a d)(instantiate1P v b d)
  |ELam ty b=>ELam(instantiate1P v ty d)(instantiate1P v b(S d))
  |EForall ty b=>EForall(instantiate1P v ty d)(instantiate1P v b(S d))
  |ELet ty val b=>ELet(instantiate1P v ty d)(instantiate1P v val d)(instantiate1P v b(S d))
  |EProj n i e=>EProj n i(instantiate1P v e d)|_=>e end.
Theorem instantiate_correct:forall e v d,instantiate1P v e d=instantiate1 e v d.
Proof.
  induction e;intros v d;cbn[instantiate1P];destruct(Nat.leb(bvarBound _)d)eqn:hb.
  all:try(symmetry;apply SourceIdentitySpines.instantiate1_closed;apply Nat.leb_le;exact hb).
  all:cbn[instantiate1];try reflexivity;f_equal;auto.
Qed.
Lemma abstract_closed:forall e d k,fvarRange e<=d ->abstract1 e d k=e.
Proof.
  induction e;intros d k hf;cbn[fvarRange]in hf;cbn[abstract1];try reflexivity.
  - assert(h:(n=?d)=false)by(apply Nat.eqb_neq;lia);rewrite h;reflexivity.
  - f_equal;[apply IHe1|apply IHe2];lia.
  - f_equal;[apply IHe1|apply IHe2];lia.
  - f_equal;[apply IHe1|apply IHe2];lia.
  - f_equal;[apply IHe1|apply IHe2|apply IHe3];lia.
  - f_equal;apply IHe;lia.
Qed.
Fixpoint abstract1P d e k:=if Nat.leb(fvarRange e)d then e else match e with
  |EFVar i _=>if Nat.eqb i d then EBVar k else e
  |EApp a b=>EApp(abstract1P d a k)(abstract1P d b k)
  |ELam ty b=>ELam(abstract1P d ty k)(abstract1P d b(S k))
  |EForall ty b=>EForall(abstract1P d ty k)(abstract1P d b(S k))
  |ELet ty val b=>ELet(abstract1P d ty k)(abstract1P d val k)(abstract1P d b(S k))
  |EProj n i e=>EProj n i(abstract1P d e k)|_=>e end.
Theorem abstract_correct:forall e d k,abstract1P d e k=abstract1 e d k.
Proof.
  induction e;intros d k;cbn[abstract1P];destruct(Nat.leb(fvarRange _)d)eqn:hf.
  all:try(symmetry;apply abstract_closed;apply Nat.leb_le;exact hf).
  all:cbn[abstract1];try reflexivity;f_equal;auto.
Qed.
Fixpoint abstractRange d k e c:=match e with
  |EFVar i _=>if Nat.leb d i &&Nat.ltb i(d+k)then EBVar(c+(d+k-1-i))else e
  |EApp a b=>EApp(abstractRange d k a c)(abstractRange d k b c)
  |ELam ty b=>ELam(abstractRange d k ty c)(abstractRange d k b(S c))
  |EForall ty b=>EForall(abstractRange d k ty c)(abstractRange d k b(S c))
  |ELet ty val b=>ELet(abstractRange d k ty c)(abstractRange d k val c)(abstractRange d k b(S c))
  |EProj n i e=>EProj n i(abstractRange d k e c)|_=>e end.
Lemma range_closed:forall e d k c,fvarRange e<=d ->abstractRange d k e c=e.
Proof.
  induction e;intros d k c hf;cbn[fvarRange]in hf;cbn[abstractRange];try reflexivity.
  - assert(h:Nat.leb d n=false)by(apply Nat.leb_gt;lia);rewrite h;reflexivity.
  - f_equal;[apply IHe1|apply IHe2];lia.
  - f_equal;[apply IHe1|apply IHe2];lia.
  - f_equal;[apply IHe1|apply IHe2];lia.
  - f_equal;[apply IHe1|apply IHe2|apply IHe3];lia.
  - f_equal;apply IHe;lia.
Qed.
Fixpoint abstractRangeP d k e c:=if Nat.leb(fvarRange e)d then e else match e with
  |EFVar i _=>if Nat.leb d i &&Nat.ltb i(d+k)then EBVar(c+(d+k-1-i))else e
  |EApp a b=>EApp(abstractRangeP d k a c)(abstractRangeP d k b c)
  |ELam ty b=>ELam(abstractRangeP d k ty c)(abstractRangeP d k b(S c))
  |EForall ty b=>EForall(abstractRangeP d k ty c)(abstractRangeP d k b(S c))
  |ELet ty val b=>ELet(abstractRangeP d k ty c)(abstractRangeP d k val c)(abstractRangeP d k b(S c))
  |EProj n i e=>EProj n i(abstractRangeP d k e c)|_=>e end.
Theorem range_correct:forall e d k c,abstractRangeP d k e c=abstractRange d k e c.
Proof.
  induction e;intros d k c;cbn[abstractRangeP];destruct(Nat.leb(fvarRange _)d)eqn:hf.
  all:try(symmetry;apply range_closed;apply Nat.leb_le;exact hf).
  all:cbn[abstractRange];try reflexivity;f_equal;auto.
Qed.
Definition inst1M e v d:=retC(instantiate1P v e d).
Definition abstract1M e d:=retC(abstract1P d e 0).
Definition abstractRangeM e d k:=retC(abstractRangeP d k e 0).
Definition mkAppNM e args:=retC(mkAppN e args).
Definition instLevelParamsM ks us e:=retC(CachedLevelSubstitution.instLevelParamsP ks us e).
Theorem inst1_wrapper:forall e v d s,inst1M e v d s=ret(instantiate1 e v d,s).
Proof. intros;unfold inst1M;rewrite instantiate_correct;reflexivity. Qed.
Theorem abstract1_wrapper:forall e d s,abstract1M e d s=ret(abstract1 e d 0,s).
Proof. intros;unfold abstract1M;rewrite abstract_correct;reflexivity. Qed.
Theorem level_wrapper:forall ks us e s,instLevelParamsM ks us e s=ret(instantiateLevels ks us e,s).
Proof. intros;unfold instLevelParamsM;rewrite CachedLevelSubstitution.substitution_correct;reflexivity. Qed.
End CachedPrimitiveSyntax.
Print Assumptions CachedPrimitiveSyntax.instantiate_correct.
Print Assumptions CachedPrimitiveSyntax.range_correct.
