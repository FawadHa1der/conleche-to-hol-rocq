(** Constructor insertion preserves the existing basis packages,
    recursor classification, native capabilities and declaration scopes.
    The freshness/reserved-name guards are read from actual constructor
    checks. Newly installed constructors need no basis-only restriction. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import SetTheory Syntax Denotes Semantics EnvExtend BlockParts BlockInstall
  AcceptedReadSupport InductiveStageScopes SourceScopes SourceBasisFacts SourceBasisPreservation SourceBasisEnvironment
  BasisRecursorDispatch CoreNative EnvironmentGrowth.
Import ListNotations.
Unset Implicit Arguments.
Module ConstructorBasisFacts.
Import BlockInstallation.
Module B:=InductiveBlocks.
Module BF:=SourceBasisFacts.
Module BP:=SourceBasisPreservation.
Module BE:=SourceBasisEnvironment.
Definition NotConstructor ci:=match ci with CICtor _ _ _=>False|_=>True end.
Definition Unreserved(cs:list(ConstantVal*nat)):=Forall(fun ca=>Name_mem(cv_name(fst ca))reservedBasisNames=false)cs.
Lemma group_back:forall cs np env name ci,NotConstructor ci->
  Env_find(B.consSumCtors np cs env)name=Some ci->Env_find env name=Some ci.
Proof.
  induction cs as[|[cv nf]cs ih];intros np env name ci hn hf;[exact hf|].
  cbn[B.consSumCtors]in hf;apply(ih np _ name ci hn)in hf.
  destruct(Env_find_prepend_inv env(CICtor cv np nf)ci name hf)as[[he hc]|[he hc]];[subst ci;contradiction|exact hc].
Qed.
Lemma block_back:forall css np env name ci,NotConstructor ci->
  Env_find(B.consBlockCtors np css env)name=Some ci->Env_find env name=Some ci.
Proof.
  induction css as[|cs css ih];intros np env name ci hn hf;[exact hf|].
  cbn[B.consBlockCtors]in hf;apply(ih np _ name ci hn)in hf;exact(group_back cs np env name ci hn hf).
Qed.
Lemma group_reserved:forall cs np env,Unreserved cs->forall name,Name_mem name reservedBasisNames=true->
  Env_find(B.consSumCtors np cs env)name=Env_find env name.
Proof.
  induction cs as[|[cv nf]cs ih];intros np env hu name hn;[reflexivity|].
  inversion hu as[|ca rest hh ht];subst;cbn[B.consSumCtors];rewrite ih by assumption.
  change((if Name_eqb(cv_name cv)name then Some(CICtor cv np nf)else Env_find env name)=Env_find env name).
  destruct(Name_eqb(cv_name cv)name)eqn:he;[apply Name_eqb_eq in he;subst name;cbn[fst]in hh;congruence|reflexivity].
Qed.
Lemma block_reserved:forall css np env,Unreserved(concat css)->forall name,Name_mem name reservedBasisNames=true->
  Env_find(B.consBlockCtors np css env)name=Env_find env name.
Proof.
  induction css as[|cs css ih];intros np env hu name hn;[reflexivity|].
  cbn[concat]in hu;apply Forall_app in hu as[hc ht];cbn[B.consBlockCtors];rewrite ih by assumption.
  exact(group_reserved cs np env hc name hn).
Qed.
Lemma group_whole:forall cs np env,Unreserved cs->BF.Whole env->BF.Whole(B.consSumCtors np cs env).
Proof.
  induction cs as[|[cv nf]cs ih];intros np env hu hw;[exact hw|].
  inversion hu as[|ca rest hh ht];subst;cbn[B.consSumCtors];apply ih;[exact ht|apply BP.ordinary_whole;assumption].
Qed.
Lemma block_whole:forall css np env,Unreserved(concat css)->BF.Whole env->BF.Whole(B.consBlockCtors np css env).
Proof.
  induction css as[|cs css ih];intros np env hu hw;[exact hw|].
  cbn[concat]in hu;apply Forall_app in hu as[hc ht];cbn[B.consBlockCtors];apply ih;[exact ht|apply group_whole;assumption].
Qed.
Lemma group_dependency:forall cs np env,Unreserved cs->
  (BF.Loaded env BasisQuot->BF.Loaded env BasisEq)->
  BF.Loaded(B.consSumCtors np cs env)BasisQuot->BF.Loaded(B.consSumCtors np cs env)BasisEq.
Proof.
  induction cs as[|[cv nf]cs ih];intros np env hu hd;[exact hd|].
  inversion hu as[|ca rest hh ht];subst;cbn[B.consSumCtors];apply ih;[exact ht|apply BP.ordinary_dependency;assumption].
Qed.
Lemma block_dependency:forall css np env,Unreserved(concat css)->
  (BF.Loaded env BasisQuot->BF.Loaded env BasisEq)->
  BF.Loaded(B.consBlockCtors np css env)BasisQuot->BF.Loaded(B.consBlockCtors np css env)BasisEq.
Proof.
  induction css as[|cs css ih];intros np env hu hd;[exact hd|].
  cbn[concat]in hu;apply Forall_app in hu as[hc ht];cbn[B.consBlockCtors];apply ih;[exact ht|apply group_dependency;assumption].
Qed.
Section Checked.
Variables(ops:CheckerOps)(env0 env:Env)(p:B.BlockShape)(members:list(B.MemberShape*ConstantVal))
  (css:list(list(ConstantVal*nat)))(sortss:list(list(list Level)))(np:nat).
Hypothesis accepted:checkBlockCtors ops env0 env p members=ret(css,sortss).
Let out:=B.consBlockCtors np css env.
Lemma unreserved:Unreserved(concat css).
Proof.
  apply Forall_forall;intros[cv nf]hc;cbn[fst].
  exact(proj1(proj2(checkConstantVal_inv ops env cv(AcceptedReadSupport.block_checked _ _ _ _ _ _ _ accepted cv nf hc)))).
Qed.
Theorem scopes:SourceScopes.Scoped env->SourceScopes.Scoped out.
Proof.
  intro hs;apply InductiveStageScopes.constructors_cons;[exact hs|eapply InductiveStageScopes.checked_constructors;exact accepted].
Qed.
Theorem whole:BF.Whole env->BF.Whole out.
Proof. apply block_whole;exact unreserved. Qed.
Theorem dependency:(BF.Loaded env BasisQuot->BF.Loaded env BasisEq)->BF.Loaded out BasisQuot->BF.Loaded out BasisEq.
Proof. apply block_dependency;exact unreserved. Qed.
Theorem recursors:BasisRecursorDispatch.Recursors env->BasisRecursorDispatch.Recursors out.
Proof. intros hs c cv mi rp rs hf;apply(hs c cv mi rp rs);eapply block_back;[exact I|exact hf]. Qed.
Theorem native:forall c,CoreNative.natOpStored out c=true->CoreNative.natOpStored env c=true.
Proof.
  intros c hs;unfold CoreNative.natOpStored in *;destruct(Env_find out c)as[ci|]eqn:hf;[destruct ci|];try discriminate.
  pose proof(block_back css np env c(CIDefn val value hint)I hf)as hb;rewrite hb;reflexivity.
Qed.
Section Values.
Context{V:Type}{ST:SetTheory V}.
Variables(cval cval':Name->(Name->nat)->V).
Hypothesis growth:EnvironmentGrowth.Grows env cval out cval'.
Theorem agreement:forall basis:Name->(Name->nat)->V,
  (forall c ci,Env_find env c=Some ci->Env_find BE.env c=Some ci->forall phi,cval c phi=basis c phi)->
  forall c ci,Env_find out c=Some ci->Env_find BE.env c=Some ci->forall phi,cval' c phi=basis c phi.
Proof.
  intros basis old c ci hf hb phi;unfold out in hf;rewrite(block_reserved css np env unreserved c(BE.all_reserved c ci hb))in hf.
  transitivity(cval c phi);[exact(proj2(EnvironmentGrowth.grows_find_value growth c hf)phi)|exact(old c ci hf hb phi)].
Qed.
End Values.
End Checked.
End ConstructorBasisFacts.
Print Assumptions ConstructorBasisFacts.agreement.
Print Assumptions ConstructorBasisFacts.scopes.
