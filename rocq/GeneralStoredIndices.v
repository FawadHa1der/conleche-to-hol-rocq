(** Actual checked index sorts and former telescopes discharge every
    stored index-grading clause at the reconstructed parameter context. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot SourceClaims
  FormerCheckFacts AcceptedMotiveRange AcceptedIndexBounds AcceptedParameterIndexBounds AcceptedHoleContext
  GeneralBlockConstruction GeneralBlockReadings GeneralStoredParameters GeneralStoredDatum
  SourceFlatPassWitness SourceInstalledInvariant SourceInstalledResolution SourceServices
  SourceRawTelescope StoredFieldsTyping StoredLfpDatum TupleTower HoleMono.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralStoredIndices.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Module D:=StoredLfpDatum.
Section Indices.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (rawp:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Variable result:GeneralBlockConstruction.Result C M H env old ops rawp q out.
Local Abbreviation ctx:=(GeneralBlockConstruction.context C M H env old ops rawp q out result).
Local Abbreviation holes:=(GeneralBlockConstruction.holes C M H env old ops rawp q out result).
Local Abbreviation first:=(GeneralBlockConstruction.first C M H env old ops rawp q out result).
Local Abbreviation rows:=(GeneralBlockConstruction.index_rows C M H env old ops rawp q out result).
Local Abbreviation cval:=(em_cval first).
Local Abbreviation env1:=(passEnv q).
Local Abbreviation p:=(passShape q).
Local Abbreviation cvs:=(passFormers q).
Local Abbreviation isRec:=(InductiveBlocks.blockRawRec rawp).
Local Abbreviation ids:=(fun m=>FormerCheckFacts.indices(ctxNumParams ctx)(nth m cvs InductiveBlocks.defaultCV)).
Local Abbreviation datum:=(GeneralStoredDatum.datum C M H env old mode fuel rawp q out result).
Local Definition facts:=GeneralBlockConstruction.source C M H env old ops rawp q out result.
Local Definition block_run:=SourceFlatPassWitness.formers _ _ _ _ _ _ _ _ facts.
Local Definition context_run:=SourceFlatPassWitness.context _ _ _ _ _ _ _ _ facts.
Local Definition growth:=GeneralBlockConstruction.first_growth C M H env old ops rawp q out result.
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some rawp.
Hypothesis installed:SourceInstalledInvariant.Holds C M H env old.
Hypothesis verified:verifiedChecks mode=true.
Hypothesis accepted:checkBlock ops env decl rawp=ret out.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
Local Definition calls psi:=SourceInstalledInvariant.core C M H env old installed psi fuel mode verified.
Local Definition types psi cv hc rho:=SourceServices.checked_type env old(CoreKnot.pureKnot mode fuel)calls cv hc psi rho.
Lemma unique:NoDup(ctxNames ctx).
Proof. eapply GeneralBlockReadings.names_unique with(decl:=decl);eassumption. Qed.
Lemma index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Proof. intros m cv member;cbn beta;rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV member);reflexivity. Qed.
Theorem bounded:forall psi rho,D.ParameterSat C M H datum psi rho->forall m,m<D.width datum->
  TupleTowers.BoundS C M(D.indexLevel datum m psi)
    (TupleTowers.teleOfFields C M H cval env1 psi rho(ids m)).
Proof.
  intros psi rho sat m hm.
  destruct(GeneralStoredParameters.reconstruct C M H env old mode fuel rawp q out result installed verified psi rho sat)
    as[values[base[len[agree fits]]]].
  pose proof(TupleExt _ _ agree)as equal;rewrite <-equal.
  change(TupleTowers.BoundS C M(Level_eval psi(AcceptedParameterIndexBounds.level ctx rows m))
    (TupleTowers.teleOfFields C M H cval env1 psi(HoleMonotonicity.consList values base)(ids m))).
  eapply AcceptedParameterIndexBounds.bounded with(phi:=psi)(ids:=ids)(base:=base)(values:=values)(m:=m)(env0:=env)(model0:=old)(model1:=first)(ops:=ops)
    (rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)(ctx:=ctx)(holes:=holes)(rows:=rows).
  all:try first[eassumption|exact block_run|exact context_run|exact unique|exact growth|exact(types psi)|exact index_fields|
    exact(GeneralBlockConstruction.infer_first C M H env old ops rawp q out result)|
    exact(GeneralBlockConstruction.sort_first C M H env old ops rawp q out result)|
    exact(GeneralBlockConstruction.indices C M H env old ops rawp q out result)].
  eapply GeneralBlockReadings.metadata with(sourceNp:=sourceNp)(decl:=decl);eassumption.
Qed.
Theorem graded:forall psi rho,D.ParameterSat C M H datum psi rho->forall m,m<D.width datum->D.IndexOk C M H datum psi rho m.
Proof.
  intros psi rho sat m hm;pose proof(bounded psi rho sat m hm)as bound;split;[|exact bound].
  apply(StoredFieldsTyping.graded C M H datum);[|exact bound].
  destruct(GeneralStoredParameters.reconstruct C M H env old mode fuel rawp q out result installed verified psi rho sat)
    as[values[base[len[agree fits]]]].
  pose proof(GeneralBlockReadings.names C M H env old mode fuel rawp q out result)as names.
  assert(member:nth_error cvs m=Some(nth m cvs InductiveBlocks.defaultCV)).
  { apply nth_error_nth';change(m<length(ctxNames ctx))in hm;rewrite <-names,length_map in hm;exact hm. }
  destruct(AcceptedHoleContext.member_facts C M H env env1 old first psi ops rawp p isRec cvs ctx holes ids
    block_run context_run growth(types psi)index_fields m _ member)as[hfree[hbound[strip[sort[len' typed]]]]].
  pose proof(TupleExt _ _ agree)as equal;rewrite <-equal.
  apply(SourceRawTelescope.good cval env1 psi(ids m)(ESort(FormerCheckFacts.sort(nth m cvs InductiveBlocks.defaultCV)))).
  pose proof(proj1(typed base))as type.
  destruct(InductiveBlocks.stripPis_rebuild _ _ _ _ strip)as[arity rebuild];rewrite <-rebuild in type.
  exact(SourceRawTelescope.tail cval env1 psi _ _ base values type(fits m _ member)).
Qed.
End Indices.
End GeneralStoredIndices.
Print Assumptions GeneralStoredIndices.graded.
