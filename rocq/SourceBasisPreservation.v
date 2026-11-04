(** Syntactic preservation for the source basis fold, including absent
    packages: later ordinary declarations may not occupy their names. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax Denotes Semantics EnvExtend SourceScopes
  SourceBasisEnvironment SourceBasisStage SourceBasisFacts SourceOrdinaryShape.
Import ListNotations.
Unset Implicit Arguments.
Module SourceBasisPreservation.
Module BS:=SourceBasisStage.
Module BF:=SourceBasisFacts.
Module BE:=SourceBasisEnvironment.
Lemma installed_keeps : forall ds env,BS.Fresh env ds ->forall c ci,
  Env_find env c=Some ci ->Env_find(BS.installed env ds)c=Some ci.
Proof.
  induction ds as[|x ds ih];intros env hf c ci h;[exact h|].
  destruct hf as[hx ht];apply(ih _ ht c ci).
  exact(proj2(@Env_find_prepend_other env x ci c hx h)).
Qed.
Lemma installed_contents : forall ds env,BS.Fresh env ds ->forall ci,
  In ci ds ->Env_find(BS.installed env ds)(ci_name ci)=Some ci.
Proof.
  induction ds as[|x ds ih];intros env hf ci hi;[contradiction|].
  destruct hf as[hx ht];destruct hi as[<-|hi].
  - apply(installed_keeps ds _ ht);apply Env_find_prepend_same.
  - exact(ih _ ht ci hi).
Qed.
Lemma installed_outside : forall ds env c,
  (forall ci,In ci ds ->ci_name ci<>c) ->Env_find(BS.installed env ds)c=Env_find env c.
Proof.
  induction ds as[|x ds ih];intros env c hn;[reflexivity|].
  cbn[BS.installed];rewrite ih by(intros ci hi;apply hn;right;exact hi).
  unfold BS.B.addConstant,Env_find;cbn[env_consts find_const].
  assert(he:Name_eqb(ci_name x)c=false)by(apply Name_eqb_neq;apply hn;left;reflexivity).
  rewrite he;reflexivity.
Qed.
Lemma installed_inv : forall ds env c ci,Env_find(BS.installed env ds)c=Some ci ->
  In ci ds \/Env_find env c=Some ci.
Proof.
  induction ds as[|x ds ih];intros env c ci h;[right;exact h|].
  destruct(ih _ c ci h)as[hi|hf];[left;right;exact hi|].
  destruct(Env_find_prepend_inv env x ci c hf)as[[he ->]|[hne hold]];
    [left;left;reflexivity|right;exact hold].
Qed.
Lemma installed_tables : forall ds env,env_tables(BS.installed env ds)=env_tables env.
Proof. induction ds;intros env;[reflexivity|exact(IHds(BS.B.addConstant a env))]. Qed.
Lemma package_outside : forall k j env,k<>j ->forall ci,In ci(BS.declarations j) ->
  Env_find(BS.installed env(BS.declarations k))(ci_name ci)=Env_find env(ci_name ci).
Proof.
  intros k j env hn ci hi;apply installed_outside;intros x hx he.
  exact(hn(BF.disjoint k j x ci hx hi he)).
Qed.
Theorem whole : forall env kind, BF.Whole env ->BS.Fresh env(BS.declarations kind) ->
  BF.Whole(BS.installed env(BS.declarations kind)).
Proof.
  intros env kind hw hf j.
  assert(hdec:{kind=j}+{kind<>j})by(decide equality).
  destruct hdec as[->|hn].
  - left;intros ci hi;apply installed_contents;assumption.
  - destruct(hw j)as[hl|ha];[left|right];intros ci hi;
      rewrite(package_outside kind j env hn ci hi);[apply hl|apply ha];exact hi.
Qed.
Theorem scoped : forall env kind,SourceScopes.Scoped env ->
  SourceScopes.Scoped(BS.installed env(BS.declarations kind)).
Proof.
  intros env kind hs c ci hf;destruct(installed_inv _ env c ci hf)as[hi|ho];
    [exact(BF.declarations_scoped kind ci hi)|exact(hs c ci ho)].
Qed.
Theorem shape : forall env kind,SourceOrdinaryShape.OnlyBasisData env ->
  SourceOrdinaryShape.OnlyBasisData(BS.installed env(BS.declarations kind)).
Proof.
  intros env kind hs c ci hf hd;destruct(installed_inv _ env c ci hf)as[hi|ho].
  - destruct(@Env_find_In _ c ci hf)as[_ <-];exact(BF.declarations_basis kind ci hi).
  - exact(hs c ci ho hd).
Qed.
Lemma ordinary_lookup : forall env ci,Name_mem(ci_name ci)reservedBasisNames=false ->
  forall kind x,In x(BS.declarations kind) ->Env_find(BS.B.addConstant ci env)(ci_name x)=Env_find env(ci_name x).
Proof.
  intros env ci hn kind x hi;unfold BS.B.addConstant,Env_find;cbn[env_consts find_const].
  assert(he:Name_eqb(ci_name ci)(ci_name x)=false).
  { apply Name_eqb_neq;intro he;rewrite he,(BF.declarations_reserved kind x hi)in hn;discriminate. }
  rewrite he;reflexivity.
Qed.
Theorem ordinary_whole : forall env ci,BF.Whole env ->Name_mem(ci_name ci)reservedBasisNames=false ->
  BF.Whole(BS.B.addConstant ci env).
Proof.
  intros env ci hw hn kind;destruct(hw kind)as[hl|ha];[left|right];intros x hi;
    rewrite(ordinary_lookup env ci hn kind x hi);[apply hl|apply ha];exact hi.
Qed.
Theorem ordinary_dependency : forall env ci,Name_mem(ci_name ci)reservedBasisNames=false ->
  (BF.Loaded env BasisQuot ->BF.Loaded env BasisEq) ->
  BF.Loaded(BS.B.addConstant ci env)BasisQuot ->BF.Loaded(BS.B.addConstant ci env)BasisEq.
Proof.
  intros env ci hn hd hq x hi;rewrite(ordinary_lookup env ci hn BasisEq x hi).
  apply hd;[|exact hi];intros y hy.
  rewrite <-(ordinary_lookup env ci hn BasisQuot y hy);apply hq;exact hy.
Qed.
Theorem basis_dependency : forall env kind,BF.Whole env ->BS.prerequisite env kind=true ->
  BS.Fresh env(BS.declarations kind) ->(BF.Loaded env BasisQuot ->BF.Loaded env BasisEq) ->
  BF.Loaded(BS.installed env(BS.declarations kind))BasisQuot ->
  BF.Loaded(BS.installed env(BS.declarations kind))BasisEq.
Proof.
  intros env kind hw hp hf hd hq.
  assert(heq:BF.Loaded env BasisEq).
  { assert(hdec:{kind=BasisQuot}+{kind<>BasisQuot})by(decide equality).
    destruct hdec as[->|hn].
    - eapply(BF.present env hw BasisEq BS.B.eqRaw);[left;reflexivity|].
      exists BS.B.eqRaw;apply BS.quot_prerequisite;exact hp.
    - apply hd;intros ci hi;rewrite <-(package_outside kind BasisQuot env hn ci hi);apply hq;exact hi. }
  intros ci hi;apply(installed_keeps _ env hf);apply heq;exact hi.
Qed.
End SourceBasisPreservation.
Print Assumptions SourceBasisPreservation.whole.
