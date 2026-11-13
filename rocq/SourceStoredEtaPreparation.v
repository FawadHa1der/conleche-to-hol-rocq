(** Major preparation for any generated own or auxiliary entry. Actual
    stored eta flags recover their original lookups; the persistent
    installed builder supplies projected constructor slots and value. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockRecursor
  CoreReduction CoreKnot MajorPreparation IotaExecution SourceClaims SourceMajorEtaPreparation
  StoredEtaLinks StoredEtaSignature SourceEtaBuilder.
Unset Implicit Arguments.
Module SourceStoredEtaPreparation.
Import BlockInstallation BlockRecursors CoreReduction CoreKnot.
Section Preparation.
Context{V:Type}{ST:SetTheory V}.
Variables(find:Name->option ConstantInfo)(env:Env)(model:EnvModel env).
Hypothesis retained:forall n ci,find n=Some ci->Env_find env n=Some ci.
Hypothesis builders:SourceEtaBuilder.Holds env(em_cval model).
Variables(cv:ConstantVal)(rp:nat)(major:TargetMajor)(rhss:list Expr)
  (phi:Name->nat)(coreMode:CheckMode)(limit:nat).
Hypothesis io:forall fuel d e ty,fuel<=limit->inferIO(pureKnot coreMode fuel)env d e=ret ty->SourceClaims.IO env model phi d e ty.
Hypothesis normal:forall fuel d e nf,fuel<=limit->whnf(pureKnot coreMode fuel)env d e=ret nf->SourceClaims.Red env model phi d e nf.
Theorem prepared:forall fuel mode d recName a b,fuel<=limit->verifiedChecks mode=true->
  MajorPreparation.prepareMajor mode(majorCalls(pureKnot coreMode fuel))env d recName
    (tgtStoredRules find cv rp major rhss)a=ret b->SourceClaims.Red env model phi d a b.
Proof.
  apply(SourceMajorEtaPreparation.prepared env model phi coreMode limit(tgtStoredRules find cv rp major rhss)io normal).
  intros rule ctor np nf T levels former caps inside eta found head family.
  destruct(StoredEtaLinks.checked _ _ _ _ _ _ inside eta)
    as[ctor0[np0[nf0[T0[levels0[former0[caps0[found0[head0[family0[flag name]]]]]]]]]]].
  pose proof(retained _ _ found0)as ctorKeep;rewrite found in ctorKeep;inversion ctorKeep;subst ctor0 np0 nf0.
  rewrite head in head0;inversion head0;subst T0 levels0.
  pose proof(retained _ _ family0)as formerKeep;rewrite family in formerKeep;inversion formerKeep;subst former0 caps0.
  destruct(StoredEtaSignature.compatible _ _ _ _ _ _ inside eta _ _ _ _ _ _ _ found0 head family0)
    as[etaFlag[etaName sameLevels]].
  split;[exact sameLevels|split;[exact etaName|]].
  destruct(builders T former caps family etaFlag)as[actual[np1[nf1[lookup[common build]]]]].
  rewrite etaName,found in lookup;inversion lookup;subst actual np1 nf1.
  exact(build phi).
Qed.
End Preparation.
End SourceStoredEtaPreparation.
Print Assumptions SourceStoredEtaPreparation.prepared.
