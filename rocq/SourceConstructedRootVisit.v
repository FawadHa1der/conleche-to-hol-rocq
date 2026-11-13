(** A fitted constructor of the actual own datum selects the retained
    root telescope. Its crest is typed in the former model and its fields
    fit in the later constructor model, exactly the two stages used by
    generated-call evaluation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics Tuple
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot SourceKnot HoleMono HoleFrame FlatTeleAcc
  NestedConstructorConstruction NestedPassFacts NestedStoredDatum NestedStoredFields NestedStoredFieldReading
  NestedRootData NestedPosDeriv SourceNestedBlockAccessibility StoredLfpDatum SourceInstalledInvariant
  SourceFramedReading SourceModelExtension SourceVisitedFieldExtension.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedRootVisit.
Import BlockInstallation BlockPositivity UniformBlockInstall NestedPositivity.
Section Constructed.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (raw:InductiveBlocks.BlockShape)(q:BlockPass)(final:Env)
  (result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q final).
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some raw.
Hypothesis installed:SourceInstalledInvariant.Holds C M H env old.
Hypothesis verified:verifiedChecks mode=true.
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl raw q final result).
Local Abbreviation holes:=(NestedConstructorConstruction.holes C M H env old mode fuel decl raw q final result).
Local Abbreviation first:=(NestedConstructorConstruction.first C M H env old mode fuel decl raw q final result).
Local Abbreviation middle:=(NestedConstructorConstruction.middle C M H env old mode fuel decl raw q final result).
Local Abbreviation envC:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Local Abbreviation own:=(NestedStoredDatum.datum C M H env old mode fuel decl raw q final result).
Local Abbreviation data:=(NestedConstructorConstruction.data C M H env old mode fuel decl raw q final result).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Theorem checked:forall phi params Y t m j fs,
  StoredLfpDatum.ParameterSat C M H own phi params->
  Tuples.InTupleSpace C M(StoredLfpDatum.level own phi)(StoredLfpDatum.width own)
    (StoredLfpDatum.indices C M H own phi params)Y->
  m<StoredLfpDatum.members own->StoredLfpDatum.Fits C M H own phi params Y t m j fs->
  exists d visits,
    nth_error(nth m data[])j=Some d /\
    NestedRootData.Checked ops(passEnv q)ctx holes d /\
    PosD ops(passEnv q)ctx(tele[](hiAt ctx 0)(NestedRootData.arity d)0
      (NestedRootData.crest d)(NestedRootData.kinds d)(NestedRootData.fields d)(NestedRootData.result d))visits /\
    In(NestedRootData.record ctx d)(passTable q) /\
    SourceFramedReading.At(passEnv q)first phi(StoredLfpDatum.frame C M H own phi params Y)(hiAt ctx 0)(NestedRootData.crest d) /\
    HoleMonotonicity.SpineFit(em_cval middle)envC phi(StoredLfpDatum.frame C M H own phi params Y)
      (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d))fs.
Proof.
  intros phi params Y t m j fs parameterSat typed member fit.
  destruct fit as[constructor[fieldFit results]].
  change(j<length(SourceNestedBlockAccessibility.fields ctx(fun m=>nth m data[])m))in constructor.
  unfold SourceNestedBlockAccessibility.fields in constructor;rewrite length_map in constructor.
  set(d:=nth j(nth m data[])NestedRootData.default).
  assert(selected:nth_error(nth m data[])j=Some d)by(apply nth_error_nth';exact constructor).
  assert(inside:In d(nth m data[]))by(exact(nth_error_In _ _ selected)).
  pose proof(NestedStoredFieldReading.checked C M H env old mode fuel sourceNp decl raw q final result shape m member d inside)as checked.
  pose proof checked as allChecked.
  destruct checked as[unique[crestRun[ty[sv[visits[infer[sort[walk rest]]]]]]]].
  assert(crest:SourceFramedReading.At(passEnv q)first phi(StoredLfpDatum.frame C M H own phi params Y)(hiAt ctx 0)(NestedRootData.crest d)).
  { rewrite(NestedStoredFields.frame C M H env old mode fuel decl raw q final result TupleExt).
    exact(NestedStoredFields.reading C M H env old mode fuel sourceNp decl raw q final result shape installed verified TupleExt
      phi params parameterSat Y typed m d inside). }
  assert(field:StoredLfpDatum.fields own phi m j=FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d)).
  { change(nth j(map(fun d=>FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d))(nth m data[]))[]=
      FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d)).
    apply nth_error_nth;rewrite nth_error_map,selected;reflexivity. }
  rewrite field in fieldFit.
  exists d,visits;split;[exact selected|split;[exact allChecked|split;[exact walk|split]]].
  - pose proof(NestedPassFacts.recorded _ _ _ _ _ _ _
      (NestedConstructorConstruction.source C M H env old mode fuel decl raw q final result))as recorded.
    destruct(nth_error data m)as[row|]eqn:rowAt.
    + rewrite(nth_error_nth _ _ [] rowAt)in inside.
      exact(proj1(Forall_forall _ _)(proj1(Forall_forall _ _)recorded row(nth_error_In _ _ rowAt))d inside).
    + apply nth_error_None in rowAt;rewrite nth_overflow in inside by exact rowAt;contradiction.
  - split;[exact crest|].
    apply(proj1(SourceVisitedFieldExtension.fit C M H(passEnv q)first envC(em_cval middle)phi ops ctx
      (SourceModelExtension.grows _ _ _ _(NestedConstructorConstruction.middle_growth C M H env old mode fuel decl raw q final result))
      (SourceKnot.whnf_sound(passEnv q)first phi(CoreKnot.pureKnot mode fuel)
        (NestedConstructorConstruction.first_calls C M H env old mode fuel decl raw q final result phi mode fuel verified))
      _ _ _ _ _ _ _ _ walk _ crest fs));exact fieldFit.
Qed.
End Constructed.
End SourceConstructedRootVisit.
Print Assumptions SourceConstructedRootVisit.checked.
