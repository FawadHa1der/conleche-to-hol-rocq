(** Declared raw syntax is insensitive to dropping undeclared universe
    names. These equations concern syntax readings, not arbitrary named
    values, and are used only after the corresponding source guards. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockInstall BlockHoleFacts
  OpenSyntaxFacts SourceLevelSupport HoleMono.
Import ListNotations.
Unset Implicit Arguments.
Module StoredDeclaredRestriction.
Import BlockInstallation.
Fixpoint sortTail(e:Expr):Level:=match e with EForall _ e=>sortTail e|ESort s=>s|_=>LZero end.
Lemma telescope:forall fs s,sortTail(InductiveBlocks.mkPis fs(ESort s))=s.
Proof. induction fs;intros;cbn[InductiveBlocks.mkPis sortTail];[reflexivity|apply IHfs]. Qed.
Lemma telescope_defined:forall fs tail ks,allLevelParamsDefined ks(InductiveBlocks.mkPis fs tail)=true->
  Forall(fun e=>allLevelParamsDefined ks e=true)fs /\allLevelParamsDefined ks tail=true.
Proof.
  induction fs;intros tail ks declared;[auto|].
  cbn[InductiveBlocks.mkPis allLevelParamsDefined]in declared;apply andb_true_iff in declared as[head rest].
  destruct(IHfs _ _ rest)as[all last];split;[constructor;assumption|exact last].
Qed.
Lemma stripped:forall n e fields tail,InductiveBlocks.stripPis n e=Some(fields,tail)->forall ks,
  allLevelParamsDefined ks e=true->Forall(fun e=>allLevelParamsDefined ks e=true)fields /\allLevelParamsDefined ks tail=true.
Proof.
  intros n e fields tail strip ks declared;destruct(InductiveBlocks.stripPis_rebuild _ _ _ _ strip)as[count shape].
  rewrite <-shape in declared;exact(telescope_defined _ _ _ declared).
Qed.
Lemma level:forall ks s,Level_allParamsDefined ks s=true->forall psi,
  Level_eval(Level_substFn psi ks(map LParam ks))s=Level_eval psi s.
Proof.
  intros ks s declared psi;rewrite <-Level_eval_subst.
  rewrite <-(OpenSyntaxFacts.levelSubst_defined s ks(map LParam ks)ltac:(rewrite length_map;reflexivity)declared).
  rewrite BlockHoleFacts.levelSubst_identity;reflexivity.
Qed.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env).
Hypothesis congruent:forall n phi psi,(forall k,phi k=psi k)->cval n phi=cval n psi.
Lemma value:forall ks e,allLevelParamsDefined ks e=true->forall psi rho,
  interp cval env(Level_substFn psi ks(map LParam ks))rho e=interp cval env psi rho e.
Proof.
  intros ks e declared psi rho;rewrite <-(interp_instL cval congruent env psi ks(map LParam ks)e rho),
    SourceLevelSupport.identity by exact declared;reflexivity.
Qed.
Theorem spine:forall ks fs,Forall(fun e=>allLevelParamsDefined ks e=true)fs->forall psi rho xs,
  HoleMonotonicity.SpineFit cval env(Level_substFn psi ks(map LParam ks))rho fs xs<->
  HoleMonotonicity.SpineFit cval env psi rho fs xs.
Proof.
  intros ks fs all;induction all as[|e fs declared all ih];intros psi rho[|x xs];try reflexivity.
  cbn[HoleMonotonicity.SpineFit];rewrite(value ks e declared),ih;reflexivity.
Qed.
End Reading.
End StoredDeclaredRestriction.
Print Assumptions StoredDeclaredRestriction.spine.
