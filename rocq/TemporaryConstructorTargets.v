(** Ordinary constructor lookups in the temporary former environment are
    old lookups. Their raw stored type support makes their return target old
    as well. The exact structure-eta certificate rejects every new former,
    because its designated constructor is absent at this stage. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity FormerCheckFacts FormerLookupFacts
  AcceptedNameContext TemporaryConstructorAbsence IotaExecution CoreReduction CoreCertificates.
Import ListNotations.
Unset Implicit Arguments.
Module TemporaryConstructorTargets.
Import BlockInstallation BlockPositivity.
Lemma constructor_back:forall cvs p r start env n cv np nf,
  Env_find(InductiveBlocks.consBlockInds p r cvs start env)n=Some(CICtor cv np nf)->Env_find env n=Some(CICtor cv np nf).
Proof.
  induction cvs as[|a cvs ih];intros p r start env n cv np nf hr;[exact hr|].
  cbn[InductiveBlocks.consBlockInds]in hr;apply ih in hr.
  change((if Name_eqb(cv_name a)n then Some(CIInd a(InductiveBlocks.blockCapsAt p start r))else Env_find env n)=Some(CICtor cv np nf))in hr.
  destruct(Name_eqb(cv_name a)n);[discriminate|exact hr].
Qed.
Lemma pi_result:forall e env,constsResolve env e=true->constsResolve env(IotaExecution.piResult e)=true.
Proof. induction e;intros env he;try exact he;apply andb_true_iff in he as[ha hb];apply IHe2;exact hb. Qed.
Lemma head:forall e env,constsResolve env e=true->constsResolve env(getAppFn e)=true.
Proof. induction e;intros env he;try exact he;apply andb_true_iff in he as[ha hb];apply IHe1;exact ha. Qed.
Section Accepted.
Variables(ops:CheckerOps)(env0 env1:Env)(rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)
  (ctx:NestCtx)(holes:list Expr)(ctors:list(list(ConstantVal*nat)))(sorts:list(list(list Level))).
Hypothesis accepted:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis unique:NoDup(ctxNames ctx).
Hypothesis groups:checkBlockCtors ops env1 env1 p(combine(InductiveBlocks.bs_members p)cvs)=ret(ctors,sorts).
Hypothesis old_types:forall name ci,Env_find env0 name=Some ci->constsResolve env0(cv_type(toConstantVal ci))=true.
Theorem target_old:forall name cv np nf T us,Env_find env1 name=Some(CICtor cv np nf)->
  getAppFn(IotaExecution.piResult(cv_type cv))=EConst T us->resolved env0 T=true.
Proof.
  intros name cv np nf T us hc ht;rewrite(AcceptedNameContext.output _ _ _ _ _ _ _ accepted)in hc.
  apply constructor_back in hc;pose proof(head _ env0(pi_result _ env0(old_types _ _ hc)))as hr.
  cbn[toConstantVal]in hr;rewrite ht in hr;exact hr.
Qed.
Theorem target_not_new:forall name cv np nf T us,Env_find env1 name=Some(CICtor cv np nf)->
  getAppFn(IotaExecution.piResult(cv_type cv))=EConst T us->~In T(ctxNames ctx).
Proof.
  intros name cv np nf T us hc ht hin;pose proof(target_old _ _ _ _ _ _ hc ht)as hr.
  rewrite <-(AcceptedNameContext.names _ _ _ _ _ _ _ _ _ accepted context_run)in hin.
  apply in_map_iff in hin as[c[he hi]];subst T.
  pose proof(proj1(checkConstantVal_inv _ _ _(AcceptedNameContext.stored _ _ _ _ _ _ _ accepted c hi)))as hn.
  unfold resolved in hr;rewrite hn in hr;discriminate.
Qed.
Theorem eta_with_new:forall m cv,nth_error cvs m=Some cv->forall r d a b wtb us,
  getAppFn wtb=EConst(cv_name cv)us->CoreCertificates.structEtaCertWith r env1 d a b wtb=ret false.
Proof.
  intros m cv hm r d a b wtb us ht;unfold CoreCertificates.structEtaCertWith.
  destruct(getAppFn a)as[j|j ty|u|c ls|f x|A x|A x|A x y|lit|sn idx sub];try reflexivity.
  destruct(Env_find env1 c)as[ci|]eqn:hc;[|reflexivity].
  destruct ci as[cv'|cv' value hint|cv'|cv' caps|cvc np nf|cv' mi rp rules];try reflexivity.
  destruct(length(getAppArgs a)=?np+nf);[|reflexivity].
  rewrite ht.
  pose proof(FormerLookupFacts.lookup cvs p isRec 0 env0
    ltac:(rewrite(AcceptedNameContext.names _ _ _ _ _ _ _ _ _ accepted context_run);exact unique)m cv hm)as hf.
  rewrite <-(AcceptedNameContext.output _ _ _ _ _ _ _ accepted)in hf;replace(0+m)with m in hf by lia;rewrite hf.
  match goal with|-context[if ?guard then _ else _]=>destruct guard eqn:hguard end;[|reflexivity].
  repeat rewrite andb_true_iff in hguard.
  assert(heta:caps_eta(InductiveBlocks.blockCapsAt p m isRec)=true)by tauto.
  assert(he:Name_eqb(caps_etaCtor(InductiveBlocks.blockCapsAt p m isRec))c=true)by tauto.
  apply Name_eqb_eq in he;subst c.
  pose proof(TemporaryConstructorAbsence.eta_absent _ _ _ _ _ _ _ _ _ accepted groups m
    ltac:(apply nth_error_Some;rewrite hm;discriminate)heta)as hn;rewrite hn in hc;discriminate.
Qed.
End Accepted.
End TemporaryConstructorTargets.
Print Assumptions TemporaryConstructorTargets.target_not_new.
Print Assumptions TemporaryConstructorTargets.eta_with_new.
