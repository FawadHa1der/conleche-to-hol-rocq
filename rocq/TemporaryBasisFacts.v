(** Installed basis packages and existing recursors survive temporary
    former installation. Only the new CIInd entries are added; no new
    constructor, definition, recursor or projection table is fabricated. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import SetTheory Syntax Denotes Semantics EnvExtend BlockParts BlockInstall FormerCheckFacts
  FormerLookupFacts TemporarySyntaxScopes UnitTypeInvariant BasisRecursorDispatch CoreNative CoreReduction CoreCertificates
  SourceBasisEnvironment SourceBasisFacts SourceBasisPreservation SourceOrdinaryShape EnvironmentGrowth.
Import ListNotations.
Unset Implicit Arguments.
Module TemporaryBasisFacts.
Import BlockInstallation CoreReduction.
Module B:=InductiveBlocks.
Module BF:=SourceBasisFacts.
Module BP:=SourceBasisPreservation.
Module BE:=SourceBasisEnvironment.
Definition ReservedConstructors env:=forall c cv np nf,Env_find env c=Some(CICtor cv np nf)->Name_mem c reservedBasisNames=true.
Lemma basis_constructors:forall env,SourceOrdinaryShape.OnlyBasisData env->ReservedConstructors env.
Proof. intros env hs c cv np nf hf;exact(BE.all_reserved c _(hs c _ hf eq_refl)). Qed.
Lemma nonformer_back:forall cvs p isRec start env name ci,UnitTypeInvariant.NotFormer ci->
  Env_find(B.consBlockInds p isRec cvs start env)name=Some ci->Env_find env name=Some ci.
Proof.
  induction cvs as[|a cvs ih];intros p isRec start env name ci hn hr;[exact hr|].
  cbn[B.consBlockInds]in hr;apply(ih p isRec(S start)_ name ci hn)in hr.
  destruct(Env_find_prepend_inv env(CIInd a(B.blockCapsAt p start isRec))ci name hr)as[[he hc]|[he hc]];[subst ci;contradiction|exact hc].
Qed.
Lemma whole_cons:forall cvs p isRec start env,Forall(fun cv=>Name_mem(cv_name cv)reservedBasisNames=false)cvs->
  BF.Whole env->BF.Whole(B.consBlockInds p isRec cvs start env).
Proof.
  induction cvs as[|a cvs ih];intros p isRec start env hn hw;[exact hw|].
  inversion hn;subst;cbn[B.consBlockInds];apply ih;[assumption|apply BP.ordinary_whole;assumption].
Qed.
Lemma dependency_cons:forall cvs p isRec start env,Forall(fun cv=>Name_mem(cv_name cv)reservedBasisNames=false)cvs->
  (BF.Loaded env BasisQuot->BF.Loaded env BasisEq)->
  BF.Loaded(B.consBlockInds p isRec cvs start env)BasisQuot->BF.Loaded(B.consBlockInds p isRec cvs start env)BasisEq.
Proof.
  induction cvs as[|a cvs ih];intros p isRec start env hn hd;[exact hd|].
  inversion hn;subst;cbn[B.consBlockInds];apply ih;[assumption|apply BP.ordinary_dependency;assumption].
Qed.
Section Stage.
Variables(ops:CheckerOps)(env0 env1:Env)(rawp p:B.BlockShape)(isRec:bool)(cvs:list ConstantVal).
Hypothesis accepted:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Local Definition output:=TemporarySyntaxScopes.output ops env0 env1 rawp p isRec cvs accepted.
Theorem unreserved:Forall(fun cv=>Name_mem(cv_name cv)reservedBasisNames=false)cvs.
Proof.
  apply Forall_forall;intros cv hc;apply In_nth_error in hc as[m hm].
  destruct(proj2(proj2(proj2(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ accepted)))m cv hm)as[ms[hms[ht rest]]].
  pose proof(proj1(proj2(proj2(checkBlockTele_shape _ _ _ _ _ _ ht))))as hc.
  exact(proj1(proj2(checkConstantVal_inv _ _ _ hc))).
Qed.
Theorem reserved_back:forall name,Name_mem name reservedBasisNames=true->Env_find env1 name=Env_find env0 name.
Proof.
  intros name hr;rewrite output;apply FormerLookupFacts.other;intro hi;apply in_map_iff in hi as[cv[he hi]];subst name.
  pose proof(proj1(Forall_forall _ _)unreserved cv hi)as hn;congruence.
Qed.
Theorem whole:BF.Whole env0->BF.Whole env1.
Proof. intro hs;rewrite output;apply whole_cons;[exact unreserved|exact hs]. Qed.
Theorem dependency:(BF.Loaded env0 BasisQuot->BF.Loaded env0 BasisEq)->BF.Loaded env1 BasisQuot->BF.Loaded env1 BasisEq.
Proof. intro hs;rewrite output;apply dependency_cons;[exact unreserved|exact hs]. Qed.
Theorem recursors:BasisRecursorDispatch.Recursors env0->BasisRecursorDispatch.Recursors env1.
Proof. intros hs c cv mi rp rs hf;apply(hs c cv mi rp rs);rewrite output in hf;eapply nonformer_back;[exact I|exact hf]. Qed.
Theorem constructors:ReservedConstructors env0->ReservedConstructors env1.
Proof. intros hs c cv np nf hf;apply(hs c cv np nf);rewrite output in hf;eapply nonformer_back;[exact I|exact hf]. Qed.
Theorem native:forall c,CoreNative.natOpStored env1 c=true->CoreNative.natOpStored env0 c=true.
Proof.
  intros c hs;unfold CoreNative.natOpStored in *;destruct(Env_find env1 c)as[ci|]eqn:hc;[destruct ci|];try discriminate.
  rewrite output in hc;pose proof(nonformer_back cvs p isRec 0 env0 c(CIDefn val value hint)I hc)as hb;rewrite hb;reflexivity.
Qed.
Section Values.
Context{V:Type}{ST:SetTheory V}.
Variables(cval0 cval1:Name->(Name->nat)->V).
Hypothesis growth:EnvironmentGrowth.Grows env0 cval0 env1 cval1.
Theorem agreement:forall basis:Name->(Name->nat)->V,
  (forall c ci,Env_find env0 c=Some ci->Env_find BE.env c=Some ci->forall phi,cval0 c phi=basis c phi)->
  forall c ci,Env_find env1 c=Some ci->Env_find BE.env c=Some ci->forall phi,cval1 c phi=basis c phi.
Proof.
  intros basis hs c ci hf hb phi;rewrite(reserved_back c(BE.all_reserved c ci hb))in hf.
  transitivity(cval0 c phi);[exact(proj2(EnvironmentGrowth.grows_find_value growth c hf)phi)|exact(hs c ci hf hb phi)].
Qed.
End Values.
End Stage.
Theorem no_eta_with:forall env,ReservedConstructors env->forall r d a b wtb,
  CoreCertificates.structEtaCertWith r env d a b wtb=ret false.
Proof.
  intros env hs r d a b wtb;unfold CoreCertificates.structEtaCertWith.
  destruct(getAppFn a)as[j|j ty|u|cn us|f x|A x|A x|A x y|lit|sn idx sub];try reflexivity.
  destruct(Env_find env cn)as[ci|]eqn:hfind;[|reflexivity];destruct ci as[cv|cv value hint|cv|cv caps|cvc np nf|cv mi rp rules];try reflexivity.
  destruct(length(getAppArgs a)=?np+nf);[|reflexivity].
  destruct(getAppFn wtb)as[j|j ty|u|T ust|f x|A x|A x|A x y|lit|sn idx sub];try reflexivity.
  destruct(Env_find env T)as[ci|]eqn:hT;[|reflexivity];destruct ci as[cv|cv value hint|cv|cv caps|cv np' nf'|cv mi rp rules];try reflexivity.
  rewrite(hs cn cvc np nf hfind);cbn[negb];repeat rewrite andb_false_r;reflexivity.
Qed.
Theorem no_eta:forall env,ReservedConstructors env->forall r d a b,CoreCertificates.structEtaCert r env d a b=ret true->False.
Proof.
  intros env hs r d a b h;unfold CoreCertificates.structEtaCert in h;destruct(CoreCertificates.etaCtorShape env a);[|discriminate].
  apply bind_ok in h as[t[ht h]];apply bind_ok in h as[wt[hwt h]];rewrite(no_eta_with env hs)in h;discriminate.
Qed.
End TemporaryBasisFacts.
Print Assumptions TemporaryBasisFacts.recursors.
Print Assumptions TemporaryBasisFacts.no_eta.
