(** Exact canonical package syntax keeps raw name support when loaded into
    an environment already containing arbitrary installed declarations. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax Semantics EnvExtend BlockInstall BasisSyntax
  SourceBasisStage SourceBasisFacts SourceBasisPreservation SourceResolveSyntax SourceResolveStored
  SourceInstalledResolution SourceTablePresence ResolvedReading.
Import ListNotations.
Unset Implicit Arguments.
Module SourceBasisResolution.
Import BlockInstallation.
Module BS:=SourceBasisStage.
Module B:=BasisSyntax.
Module BF:=SourceBasisFacts.
Module BP:=SourceBasisPreservation.
Module RS:=SourceResolveStored.
Module R:=SourceInstalledResolution.
Lemma loaded_names:forall env kind,BF.Loaded env kind->forall n,
  In n(map ci_name(BS.declarations kind))->resolved env n=true.
Proof.
  intros env kind loaded n hin;apply in_map_iff in hin as[ci[<- hi]].
  unfold resolved;rewrite(loaded ci hi);reflexivity.
Qed.
Lemma info:forall env kind,BF.Loaded env kind->
  (kind=BasisQuot->resolved env eqName=true)->Forall(RS.Info env)(BS.declarations kind).
Proof.
  intros env kind loaded dependency;pose proof(loaded_names env kind loaded)as names.
  apply Forall_forall;intros ci hin;destruct kind;cbn[BS.declarations B.natBasis]in names,hin;
    repeat(destruct hin as[<-|hin];[|]);try contradiction.
  all: unfold RS.Info;split;[|split;[intros value impossible;discriminate|]].
  all: try exact I.
  all: try (apply Forall_forall;intros rule hin;cbn in hin;
    repeat(destruct hin as[<-|hin];[|]);try contradiction).
  all: unfold SourceResolveSyntax.R.
  all: cbv [B.eqRaw B.eqReflRaw B.eqRecStored B.eqRecRaw B.eqRecMotive B.eqRecMinor
    B.natRaw B.natZeroRaw B.natSuccRaw B.natRecRaw B.natRecMotive B.natRecSucc B.natT
    B.emptyRaw B.emptyRecRaw B.falseRaw B.falseRecRaw B.zeroRecRaw
    B.quotRaw B.quotMkRaw B.quotLiftStored B.quotIndStored B.quotLiftRaw B.quotIndRaw B.quotSoundRaw
    B.quotRel B.quotLiftF B.quotLiftH B.quotIndMotive B.quotIndMk B.pinRecParams B.pinRuleParams
    B.rule B.prop B.type1 B.ap2 B.ap3 B.ap4 toConstantVal cv_type rr_rhs constsResolve];
    repeat rewrite andb_true_iff;repeat split;try reflexivity;
    solve[apply names;vm_compute;tauto|apply dependency;reflexivity].
Qed.
Lemma silent:forall kind cv mi rp rules,In(CIRec cv mi rp rules)(BS.declarations kind)->
  Forall(fun rule=>rr_eta rule=false)rules.
Proof.
  intros kind cv mi rp rules hin;destruct kind;cbn[BS.declarations B.natBasis]in hin;
    repeat(destruct hin as[hin|hin];[try discriminate;inversion hin;subst;clear hin|]);try contradiction;
    repeat constructor.
Qed.
Lemma constants:forall ds env,env_consts(BS.installed env ds)=rev ds++env_consts env.
Proof.
  induction ds as[|ci ds ih];intros env;[reflexivity|].
  cbn[BS.installed];rewrite ih;cbn[rev B.addConstant env_consts];rewrite <-app_assoc;reflexivity.
Qed.
Lemma tables:forall ds env,BS.Fresh env ds->SourceTablePresence.Holds env->
  SourceTablePresence.Holds(BS.installed env ds) /\
  forall n i,Env_findProj(BS.installed env ds)n i=Env_findProj env n i.
Proof.
  induction ds as[|ci ds ih];intros env fresh presence;[split;[exact presence|reflexivity]|].
  destruct fresh as[hci hds].
  destruct(ih(B.addConstant ci env)hds(SourceTablePresence.cons env ci presence hci))as[hp hlookup].
  split;[exact hp|intros n i;rewrite hlookup;exact(SourceTablePresence.projections_cons env ci presence hci n i)].
Qed.
Theorem install:forall env kind next,BS.check env kind=ret next->SourceTablePresence.Holds env->R.Holds env->R.Holds next.
Proof.
  intros env kind next hr hp old;destruct(BS.run env kind next hr)as[pre[fresh ->]].
  set(next:=BS.installed env(BS.declarations kind)).
  assert(lookup:ResolvedReading.LookupExt env next)by(intros n ci hf;exact(BP.installed_keeps _ env fresh n ci hf)).
  assert(names:RS.Names env next)by(intros n hn;exact(ResolvedReading.resolved_extend env next lookup n hn)).
  apply(R.extend env next lookup old).
  - unfold RS.Stored;unfold next;rewrite constants;apply Forall_app;split.
    + apply Forall_rev;apply info.
      * intros ci hin;exact(BP.installed_contents _ env fresh ci hin).
      * intro hk;subst kind;change(resolved next eqName=true);unfold resolved;rewrite(lookup _ _(BS.quot_prerequisite env pre));reflexivity.
    + eapply Forall_impl;[|exact(R.stored env old)];intros ci hi;exact(RS.info_names env next names ci hi).
  - intros n cv mi rp rules hf;destruct(BP.installed_inv _ env n _ hf)as[hi|hold].
    + right;exact(silent kind cv mi rp rules hi).
    + left;exact hold.
  - intros n i entry hf;unfold next in hf;rewrite(proj2(tables _ env fresh hp)n i)in hf;exact hf.
Qed.
End SourceBasisResolution.
Print Assumptions SourceBasisResolution.info.
Print Assumptions SourceBasisResolution.install.
