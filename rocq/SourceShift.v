(** Source Shift.lean's annotated free-variable weakening operation. It
    shifts an annotation only when its enclosing variable is shifted. These
    syntax laws are the basis of depth-independent memo-key correctness. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity MajorPreparation SourceFrame CoreLiterals.
Import ListNotations.
Unset Implicit Arguments.
Module SourceShift.
Import BlockInstallation BlockPositivity SourceFrame CoreLiterals.
Definition index p i:=if p<=?i then S i else i.
Fixpoint shift p e:=match e with
  |EFVar i ty=>if p<=?i then EFVar(S i)(shift p ty)else EFVar i ty
  |EApp f a=>EApp(shift p f)(shift p a)
  |ELam A B=>ELam(shift p A)(shift p B)
  |EForall A B=>EForall(shift p A)(shift p B)
  |ELet A v B=>ELet(shift p A)(shift p v)(shift p B)
  |EProj n i e=>EProj n i(shift p e)|_=>e end.
Fixpoint unshift p e:=match e with
  |EFVar i ty=>if p<?i then EFVar(Nat.pred i)(unshift p ty)else EFVar i ty
  |EApp f a=>EApp(unshift p f)(unshift p a)
  |ELam A B=>ELam(unshift p A)(unshift p B)
  |EForall A B=>EForall(unshift p A)(unshift p B)
  |ELet A v B=>ELet(unshift p A)(unshift p v)(unshift p B)
  |EProj n i e=>EProj n i(unshift p e)|_=>e end.
Lemma inverse:forall e p,unshift p(shift p e)=e.
Proof.
  induction e;intro p;cbn[shift unshift];try congruence.
  destruct(p<=?n)eqn:hp;cbn[unshift].
  - apply Nat.leb_le in hp;assert(h:(p<?S n)=true)by(apply Nat.ltb_lt;lia);rewrite h,IHe;reflexivity.
  - apply Nat.leb_gt in hp;assert(h:(p<?n)=false)by(apply Nat.ltb_ge;lia);rewrite h;reflexivity.
Qed.
Theorem injective:forall p a b,shift p a=shift p b ->a=b.
Proof. intros;rewrite <-(inverse a p),<-(inverse b p);congruence. Qed.
Lemma equality:forall p a b,eqExpr(shift p a)(shift p b)=eqExpr a b.
Proof.
  intros;unfold eqExpr;destruct(SyntaxEquality.expr_eq_dec(shift p a)(shift p b));
    destruct(SyntaxEquality.expr_eq_dec a b);try reflexivity;[exfalso;apply n;apply(injective p);assumption|subst;contradiction].
Qed.
Lemma has_fvar:forall e p,hasFvar(shift p e)=hasFvar e.
Proof. induction e;intro p;cbn[shift hasFvar];try congruence;destruct(p<=?n);reflexivity. Qed.
Lemma bound:forall e p,bvarBound(shift p e)=bvarBound e.
Proof. induction e;intro p;cbn[shift bvarBound];try congruence;destruct(p<=?n);reflexivity. Qed.
Lemma self:forall e p,fvarRange e<=p ->shift p e=e.
Proof.
  induction e;intros p h;cbn[fvarRange]in h;cbn[shift];try reflexivity.
  - assert(hp:(p<=?n)=false)by(apply Nat.leb_gt;lia);rewrite hp;reflexivity.
  - rewrite IHe1,IHe2 by lia;reflexivity.
  - rewrite IHe1,IHe2 by lia;reflexivity.
  - rewrite IHe1,IHe2 by lia;reflexivity.
  - rewrite IHe1,IHe2,IHe3 by lia;reflexivity.
  - rewrite IHe by exact h;reflexivity.
Qed.
Lemma scoped_self:forall d e, WScoped d e ->shift d e=e.
Proof. intros;apply self;apply wscoped_range;assumption. Qed.
Lemma closed_self:forall e p,hasFvar e=false ->shift p e=e.
Proof.
  induction e;intros p h;cbn[hasFvar]in h;cbn[shift];try reflexivity;try discriminate.
  all:repeat rewrite orb_false_iff in h;decompose[and]h;rewrite ?IHe,?IHe1,?IHe2,?IHe3 by assumption;reflexivity.
Qed.
Theorem instantiate:forall e p v k,shift p(instantiate1 e v k)=instantiate1(shift p e)(shift p v)k.
Proof.
  induction e;intros p v k;cbn[instantiate1 shift];try congruence.
  - destruct(n=?k);[reflexivity|destruct(k<?n);reflexivity].
  - destruct(p<=?n);reflexivity.
Qed.
Theorem abstraction:forall e p d k,p<=d ->shift p(abstract1 e d k)=abstract1(shift p e)(S d)k.
Proof.
  induction e;intros p d k hpd;cbn[abstract1 shift];try(rewrite ?IHe,?IHe1,?IHe2,?IHe3 by exact hpd;reflexivity).
  destruct(n=?d)eqn:he.
  - apply Nat.eqb_eq in he;subst n;assert(hp:(p<=?d)=true)by(apply Nat.leb_le;exact hpd).
    rewrite hp;cbn[abstract1];rewrite Nat.eqb_refl;reflexivity.
  - apply Nat.eqb_neq in he;destruct(p<=?n)eqn:hp;cbn[abstract1].
    + assert(hn:(S n=?S d)=false)by(apply Nat.eqb_neq;lia);rewrite hn;cbn[shift];rewrite hp;reflexivity.
    + assert(hnp:n<p)by(apply Nat.leb_gt;exact hp);assert(hn:(n=?S d)=false)by(apply Nat.eqb_neq;lia);rewrite hn;cbn[shift];rewrite hp;reflexivity.
Qed.
Theorem levels:forall e p ks us,shift p(instantiateLevels ks us e)=instantiateLevels ks us(shift p e).
Proof. induction e;intros;cbn[shift instantiateLevels];try congruence;destruct(p<=?n);cbn[instantiateLevels];try congruence. Qed.
Theorem scoped:forall e p d,p<=d ->MajorPreparation.wscopedB(S d)(shift p e)=MajorPreparation.wscopedB d e.
Proof.
  induction e;intros p d hpd;cbn[shift MajorPreparation.wscopedB];try(rewrite ?IHe,?IHe1,?IHe2,?IHe3 by exact hpd;reflexivity).
  destruct(p<=?n)eqn:hp;cbn[MajorPreparation.wscopedB].
  - apply Nat.leb_le in hp;rewrite IHe by exact hp;reflexivity.
  - apply Nat.leb_gt in hp;assert(h1:(n<?S d)=true)by(apply Nat.ltb_lt;lia).
    assert(h2:(n<?d)=true)by(apply Nat.ltb_lt;lia);rewrite h1,h2;reflexivity.
Qed.
Lemma head:forall e p,getAppFn(shift p e)=shift p(getAppFn e).
Proof. induction e;intro p;cbn[shift getAppFn];try congruence;destruct(p<=?n);reflexivity. Qed.
Lemma args:forall e p,getAppArgs(shift p e)=map(shift p)(getAppArgs e).
Proof.
  induction e;intro p;cbn[shift getAppArgs];try reflexivity.
  - destruct(p<=?n);reflexivity.
  - rewrite IHe1,map_app;reflexivity.
Qed.
Lemma apps:forall args p f,shift p(mkAppN f args)=mkAppN(shift p f)(map(shift p)args).
Proof. intros xs;induction xs as[|a xs ih];intros p f;cbn[mkAppN map];[reflexivity|rewrite ih;reflexivity]. Qed.
End SourceShift.
Print Assumptions SourceShift.abstraction.
Print Assumptions SourceShift.scoped.
Print Assumptions SourceShift.injective.
