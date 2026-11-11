(** Every retained constructor is read at the full satisfied source
    parameter/member context, including arbitrary inhabitants of each
    member-hole type. This is derived from the actual checked crest. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockTail CoreKnot FormerCheckFacts
  GeneralBlockConstruction GeneralBlockReadings GeneralStoredDatum
  SourceFlatPassWitness SourceInstalledInvariant SourceServices SourceClaims
  SourceVariableBindings SourceOpenBindings AcceptedCrestGrading AcceptedCrestContext
  ParameterContextBridge SourceFramedReading SourceFieldAccessibility FlatTeleAcc NormalTeleAcc
  FlatBlockAccess RecordedConstructorChecks ConstructorStageConditions.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralStoredCtorContext.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section ContextReading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Variable result:GeneralBlockConstruction.Result C M H env old ops raw q out.
Local Abbreviation ctx:=(GeneralBlockConstruction.context C M H env old ops raw q out result).
Local Abbreviation holes:=(GeneralBlockConstruction.holes C M H env old ops raw q out result).
Local Abbreviation first:=(GeneralBlockConstruction.first C M H env old ops raw q out result).
Local Abbreviation env1:=(passEnv q).
Local Abbreviation cv:=(em_cval first).
Local Abbreviation cvs:=(passFormers q).
Local Abbreviation p:=(passShape q).
Local Abbreviation data:=(fun m=>nth m(GeneralBlockConstruction.data C M H env old ops raw q out result)[]).
Local Abbreviation ids:=(fun m=>FormerCheckFacts.indices(ctxNumParams ctx)(nth m cvs InductiveBlocks.defaultCV)).
Local Definition facts:=GeneralBlockConstruction.source C M H env old ops raw q out result.
Local Definition block_run:=SourceFlatPassWitness.formers _ _ _ _ _ _ _ _ facts.
Local Definition context_run:=SourceFlatPassWitness.context _ _ _ _ _ _ _ _ facts.
Local Definition growth:=GeneralBlockConstruction.first_growth C M H env old ops raw q out result.
Local Definition alignment:=SourceFlatPassWitness.alignment _ _ _ _ _ _ _ _ facts.
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some raw.
Hypothesis installed:SourceInstalledInvariant.Holds C M H env old.
Hypothesis verified:verifiedChecks mode=true.
Hypothesis accepted:checkBlock ops env decl raw=ret out.
Local Definition calls psi:=SourceInstalledInvariant.core C M H env old installed psi fuel mode verified.
Local Definition types psi ctor hc rho:=SourceServices.checked_type env old(CoreKnot.pureKnot mode fuel)calls ctor hc psi rho.
Lemma unique:NoDup(ctxNames ctx).
Proof. eapply GeneralBlockReadings.names_unique with(decl:=decl);eassumption. Qed.
Lemma index_fields:forall m ctor,nth_error cvs m=Some ctor->ids m=FormerCheckFacts.indices(ctxNumParams ctx)ctor.
Proof. intros m ctor member;cbn beta;rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV member);reflexivity. Qed.
Theorem bindings:SourceOpenBindings.Bound(ctxParams ctx++holes).
Proof.
  eapply AcceptedCrestGrading.bindings with(env0:=env)(model0:=old)(model1:=first)(phi:=fun _=>0)
    (rawp:=raw)(isRec:=InductiveBlocks.blockRawRec raw)(ids:=ids).
  all:first[eassumption|exact block_run|exact context_run|exact unique|exact growth|exact(types(fun _=>0))|exact index_fields].
Qed.
Theorem framed:forall psi m d,In d(data m)->
  ParameterContextBridge.FramedType cv env1 psi(SourceVariableBindings.ContextOf(ctxParams ctx++holes))
    (hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Proof.
  intros psi m d inside.
  destruct(RecordedConstructorChecks.datum _ _ _ _ _ _ _ alignment m d inside)
    as[cs[os[j[ctor[nf[recorded[row[output[item[entry matched]]]]]]]]]].
  destruct(ConstructorStageConditions.checked env1 ops cvs ctx ids(passCtors q)(fun m=>nth m(passSorts q)[])
    (InductiveBlocks.bs_isProp p)(InductiveBlocks.bs_large p)
    (GeneralBlockReadings.ctor_runs C M H env old mode fuel raw q out result)
    (GeneralBlockReadings.levels C M H env old mode fuel sourceNp decl raw q out result shape)
    m cs j ctor nf row item)as[checked levels].
  eapply AcceptedCrestContext.framed with(env0:=env)(model0:=old)(ops:=ops)(rawp:=raw)(p:=p)
    (isRec:=InductiveBlocks.blockRawRec raw)(cvs:=cvs)(ids:=ids)(ctor:=ctor)(nf:=nf)(recorded:=recorded)
    (g:=BlockRecursors.mkClassGen(ctxNumParams ctx)[][][][][]LZero[]).
  all:first[eassumption|exact block_run|exact context_run|exact unique|exact growth|exact(types psi)|exact index_fields|
    exact(GeneralBlockConstruction.infer_first C M H env old ops raw q out result psi)|
    exact(GeneralBlockConstruction.sort_first C M H env old ops raw q out result psi)|reflexivity].
Qed.
Theorem domains:forall psi m d,m<length(ctxNames ctx)->In d(data m)->
  NormalTelescopeAccessibility.FieldsEqOn C M H cv env1 psi
    (fun rho rho'=>Sat cv env1 psi(SourceVariableBindings.ContextOf(ctxParams ctx++holes))rho /\
      Sat cv env1 psi(SourceVariableBindings.ContextOf(ctxParams ctx++holes))rho')
    (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(FlatBlockAccessibility.datumInputs d))
    (FlatBlockAccessibility.normalFields ctx d).
Proof.
  intros psi m d bound inside.
  eapply SourceFieldAccessibility.field_equal.
  - exact(GeneralBlockConstruction.normal_first C M H env old ops raw q out result psi).
  - exact(proj1(GeneralBlockReadings.checked C M H env old mode fuel raw q out result m bound d inside)).
  - apply(SourceFramedReading.of_context env1 first psi(SourceVariableBindings.ContextOf(ctxParams ctx++holes))).
    + exact(framed psi m d inside).
    + intros rho rho' sat;exact sat.
Qed.
End ContextReading.
End GeneralStoredCtorContext.
Print Assumptions GeneralStoredCtorContext.domains.
