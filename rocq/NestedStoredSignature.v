(** The actual checked former telescope supplies the typed signature of
    the recorded block datum. It is transported to the identical final
    model; no signature or nested-container semantic kit is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot FormerCheckFacts FormerLookupFacts
  AcceptedMotiveRange AcceptedHoleContext AcceptedBlockMetadata NestedConstructorConstruction NestedStageReadings
  NestedStoredDatum StoredIndexedDatum StoredLfpDatum StoredFormerSignature StoredContainerLeaf
  NestedPassFacts SourceInstalledInvariant SourceServices SourceModelExtension.
Import ListNotations.
Unset Implicit Arguments.
Module NestedStoredSignature.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Signature.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel:nat)(decl:list ConstantInfo)
  (rawp:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Variable result:NestedConstructorConstruction.Result C M H env old mode fuel decl rawp q out.
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl rawp q out result).
Local Abbreviation holes:=(NestedConstructorConstruction.holes C M H env old mode fuel decl rawp q out result).
Local Abbreviation first:=(NestedConstructorConstruction.first C M H env old mode fuel decl rawp q out result).
Local Abbreviation final:=(NestedConstructorConstruction.middle C M H env old mode fuel decl rawp q out result).
Local Abbreviation env2:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Local Abbreviation cval:=(em_cval first).
Local Abbreviation env1:=(passEnv q).
Local Abbreviation p:=(passShape q).
Local Abbreviation cvs:=(passFormers q).
Local Abbreviation isRec:=(InductiveBlocks.blockRawRec rawp).
Local Abbreviation ids:=(fun m=>FormerCheckFacts.indices(ctxNumParams ctx)(nth m cvs InductiveBlocks.defaultCV)).
Local Abbreviation datum:=(NestedStoredDatum.datum C M H env old mode fuel decl rawp q out result).
Local Definition facts:=NestedConstructorConstruction.source C M H env old mode fuel decl rawp q out result.
Local Definition block_run:=NestedPassFacts.formers _ _ _ _ _ _ _ facts.
Local Definition context_run:=NestedPassFacts.context _ _ _ _ _ _ _ facts.
Local Definition growth:=NestedConstructorConstruction.first_growth C M H env old mode fuel decl rawp q out result.
Hypothesis installed:SourceInstalledInvariant.Holds C M H env old.
Hypothesis verified:verifiedChecks mode=true.
Local Definition calls psi:=SourceInstalledInvariant.core C M H env old installed psi fuel mode verified.
Local Definition types psi cv hc rho:=SourceServices.checked_type env old(CoreKnot.pureKnot mode fuel)calls cv hc psi rho.
Lemma unique:NoDup(ctxNames ctx).
Proof. apply NestedStageReadings.names_unique. Qed.
Lemma index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Proof. intros m cv member;cbn beta;rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV member);reflexivity. Qed.
Lemma member_lookup:forall m,m<StoredLfpDatum.members datum->
  Env_find env1(StoredLfpDatum.member datum m)=Some(CIInd(nth m cvs InductiveBlocks.defaultCV)(InductiveBlocks.blockCapsAt p m isRec)).
Proof.
  intros m hm;change(m<length(ctxNames ctx))in hm.
  pose proof(NestedStageReadings.names C M H env old mode fuel decl rawp q out result)as names.
  assert(hcv:nth_error cvs m=Some(nth m cvs InductiveBlocks.defaultCV)).
  { apply nth_error_nth';rewrite <-names,length_map in hm;exact hm. }
  assert(hname:StoredLfpDatum.member datum m=cv_name(nth m cvs InductiveBlocks.defaultCV)).
  { change(nth m(ctxNames ctx)NAnon=cv_name(nth m cvs InductiveBlocks.defaultCV)).
    apply nth_error_nth;rewrite <-names,nth_error_map,hcv;reflexivity. }
  rewrite hname;eapply AcceptedBlockMetadata.former_lookup with(ops:=ops)(env0:=env)(rawp:=rawp)(cvs:=cvs)(ctx:=ctx)(holes:=holes);
    first[exact block_run|exact context_run|exact unique|exact hcv].
Qed.
Theorem first_signature:StoredFormerSignature.Holds C M H datum cval.
Proof.
  apply(StoredFormerSignature.from_model C M H env1 first datum);intros m hm.
  exists(nth m cvs InductiveBlocks.defaultCV),(InductiveBlocks.blockCapsAt p m isRec);split;[exact(member_lookup m hm)|].
  intros psi rho.
  pose proof(NestedStageReadings.names C M H env old mode fuel decl rawp q out result)as names.
  assert(hcv:nth_error cvs m=Some(nth m cvs InductiveBlocks.defaultCV)).
  { apply nth_error_nth';change(m<length(ctxNames ctx))in hm;rewrite <-names,length_map in hm;exact hm. }
  destruct(AcceptedHoleContext.member_facts C M H env env1 old first psi ops rawp p isRec cvs ctx holes ids
    block_run context_run growth(types psi)index_fields m _ hcv)as[hfree[hbound[strip[sort[len typed]]]]].
  destruct(InductiveBlocks.stripPis_rebuild _ _ _ _ strip)as[arity rebuild].
  exists(ESort(FormerCheckFacts.sort(nth m cvs InductiveBlocks.defaultCV))).
  change(WellDenoted cval env1 psi rho(InductiveBlocks.mkPis
    (FormerCheckFacts.parameters(ctxNumParams ctx)(nth m cvs InductiveBlocks.defaultCV)++ids m)
    (ESort(FormerCheckFacts.sort(nth m cvs InductiveBlocks.defaultCV)))) /\
    interp cval env1 psi rho(cv_type(nth m cvs InductiveBlocks.defaultCV))=
    interp cval env1 psi rho(InductiveBlocks.mkPis
    (FormerCheckFacts.parameters(ctxNumParams ctx)(nth m cvs InductiveBlocks.defaultCV)++ids m)
    (ESort(FormerCheckFacts.sort(nth m cvs InductiveBlocks.defaultCV))))).
  rewrite StoredContainerLeaf.mkPis_append,rebuild;split;[exact(proj1(typed rho))|reflexivity].
Qed.
Theorem installed_signature:StoredFormerSignature.Holds C M H datum(em_cval final).
Proof.
  apply(StoredFormerSignature.extension C M H env1 cval env2(em_cval final)datum
    (SourceModelExtension.grows _ _ _ _(NestedConstructorConstruction.middle_growth C M H env old mode fuel decl rawp q out result)));[|exact first_signature].
  intros m hm;eexists;exact(member_lookup m hm).
Qed.
End Signature.
End NestedStoredSignature.
Print Assumptions NestedStoredSignature.installed_signature.
