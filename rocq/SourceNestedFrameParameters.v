(** The actual frame-head inference gives parameter satisfaction at every
    satisfying source frame. Common universe names come from the stored
    mutual group, rather than an assumed valuation-congruence law. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BlockPositivity OpenTyping SourceFrame SourceClaims SourceVariableBindings
  CoreReduction CoreKnot HoleMono StoredLfpDatum StoredFormerSignature StoredFormerSyntax
  StoredContainerGroup SourceNestedParameters NestedSubstitutionReading LevelCompare.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNestedFrameParameters.
Import BlockInstallation OpenTyping CoreReduction CoreKnot.
Section Parameters.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(mode:CheckMode)(ctx:BlockPositivity.NestCtx)(datum:StoredLfpDatum.Data V).
Local Abbreviation cval:=(em_cval model).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Hypothesis infer_calls:forall fuel d e T,infer(pureKnot mode fuel)env d e=ret T->SourceClaims.Full env model phi d e T.
Hypothesis defeq_calls:forall fuel d a b,defeq(pureKnot mode fuel)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis eager_calls:forall fuel d a b,defeqE(pureKnot mode fuel)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Theorem checked:forall vars us ds grp lps fuel out,
  StoredContainerGroup.Facts ctx datum(length vars)us ds grp->
  (forall m,m<StoredLfpDatum.members datum->exists cv caps,
    Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps)/\cv_lparams cv=lps)->
  (forall psi,length(StoredLfpDatum.params datum psi)=length ds)->
  Forall(SourceFrame.Frame(length vars))ds->Forall(SourceVariableBindings.Known vars)ds->
  opInfer(opsAt mode fuel)env(length vars)(mkAppN(EConst(fst(hd(NAnon,ESort LZero)grp))us)ds)=ret out->
  forall rho,Sat cval env phi(SourceVariableBindings.ContextOf vars)rho->
  StoredLfpDatum.ParameterSat C M H datum(UniverseCompare.substFn phi lps us)
    (HoleMonotonicity.consList(NestedSubstitutionReading.readValues cval env phi(length vars)rho ds)rho)/\
  Forall(fun a=>WellDenoted cval env phi rho(readAt(length vars)a))ds.
Proof.
  intros vars us ds grp lps fuel out group common count frames known run rho sat.
  destruct grp as[|[head ty]rest];[exfalso;exact(StoredContainerGroup.nonempty _ _ _ _ _ _ group eq_refl)|].
  destruct(StoredContainerGroup.members _ _ _ _ _ _ group(head,ty)(or_introl eq_refl))as[m[bound name]].
  cbn[fst]in name;cbn[hd fst]in run.
  destruct(common m bound)as[cv[caps[found levels]]];rewrite name in run.
  destruct(SourceNestedParameters.checked C M H env model phi mode vars rho
    (fun f=>infer_calls f(length vars))(fun f=>defeq_calls f(length vars))(fun f=>eager_calls f(length vars))
    datum clause signature syntax m cv caps us ds fuel out bound found
    ltac:(intros psi;symmetry;exact(count psi))sat frames known run)as[arity[fitted denoted]].
  rewrite levels in fitted;exact(conj fitted denoted).
Qed.
End Parameters.
End SourceNestedFrameParameters.
Print Assumptions SourceNestedFrameParameters.checked.
