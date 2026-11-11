(** The concrete block result and its recursor assignments share one final
    model. This companion records the generated checks, finite slot witnesses
    and pre-table model instead of losing them behind a growth existential.
    It asserts no runtime rule law; those must be proved from these values. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail
  FlatBlockAccess FlatRecordedData FormerCheckFacts AcceptedIndexBounds FlatTeleAcc
  RecursiveMinor GeneratedSlotModel GeneratedSlotList CtorDataExtraction FrozenBlockRecursor BlockPrefixPositions
  GeneralBlockConstruction SourceRecursorWitness EnvironmentGrowth SourceModelExtension.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralBlockRecursorConstruction.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall.
Section Witness.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(ops:CheckerOps)(rawp:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env)
  (result:GeneralBlockConstruction.Result C M H env old ops rawp q out).
Local Abbreviation ctx:=(GeneralBlockConstruction.context C M H env old ops rawp q out result).
Local Abbreviation holes:=(GeneralBlockConstruction.holes C M H env old ops rawp q out result).
Local Abbreviation dss:=(GeneralBlockConstruction.data C M H env old ops rawp q out result).
Local Abbreviation rows:=(GeneralBlockConstruction.index_rows C M H env old ops rawp q out result).
Local Abbreviation first:=(GeneralBlockConstruction.first C M H env old ops rawp q out result).
Local Abbreviation middle:=(GeneralBlockConstruction.middle C M H env old ops rawp q out result).
Local Abbreviation final:=(GeneralBlockConstruction.final C M H env old ops rawp q out result).
Local Abbreviation env1:=(passEnv q).
Local Abbreviation p:=(passShape q).
Local Abbreviation ctors:=(passCtors q).
Local Abbreviation cvs:=(passFormers q).
Local Abbreviation env2:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)ctors env1).
Local Abbreviation ids:=(fun m=>FormerCheckFacts.indices(ctxNumParams ctx)(nth m cvs InductiveBlocks.defaultCV)).
Local Abbreviation isorts:=(AcceptedIndexBounds.level ctx rows).
Definition info i(entry:ConstantVal*(TargetMajor*list Expr)):=
  CIRec(fst entry)(InductiveBlocks.majorIdxAt p i)(InductiveBlocks.rulePrefixAt p i)
    (tgtStoredRules(Env_find env2)(fst entry)(InductiveBlocks.rulePrefixAt p i)(fst(snd entry))(snd(snd entry))).
Definition value(g:ClassGen)(pre:list Expr)(sss:list(list(list RecursiveMinor.Slot)))i phi:=
  FrozenBlockRecursor.value C M H(em_cval first)(em_cval middle)env1 env2 phi ctx
    (Level_eval phi(ctxSort ctx))(fun m=>Level_eval phi(isorts m))ids(fun m=>nth m dss[])(fun _=>P.empty C M)
    (FlatTelescopeAccessibility.readFields 0 pre)(Level_eval phi(genElim g))
    (BlockPrefixPositions.motivePos g)(BlockPrefixPositions.minorPos g ctors)(fun m j=>nth j(nth m sss[])[])
    (InductiveBlocks.recTgtAt p i).
Record Witness(decl:list ConstantInfo):Type:={
  entries:list(ConstantVal*(TargetMajor*list Expr));
  generator:ClassGen;
  prefix:list Expr;
  signatures:list ConstantVal;
  slot_rows:list(list(list RecursiveMinor.Slot));
  generated:genRecCheck ops env2 p(blockNestedBit p(passKinds q))(ctxParams ctx)
    (FlatRecordedData.block ctx ctors dss)(passReading q)(passClasses q)cvs decl=ret entries;
  facts:SourceRecursorWitness.Facts ops env2 p(blockNestedBit p(passKinds q))(ctxParams ctx)
    (FlatRecordedData.block ctx ctors dss)(passReading q)(passClasses q)cvs decl entries generator prefix signatures;
  slot_matches:forall m j d,m<length(ctxNames ctx)->nth_error(nth m dss[])j=Some d->forall c cs cv nf recorded x,
    nth_error ctors m=Some cs->nth_error cs j=Some(cv,nf)->majorMember(nth c(genClasses generator)defaultMajor)=Some m->
    ConstructorDataExtraction.DatumMatches ops env1 ctx holes(cv,nf)recorded d->
    classCtorOf ops env2 p(map cv_type cvs)(passReading q)(genClasses generator)c(cv,nf)=ret x->
    Forall2(GeneratedSlotModel.Matches ctx ids d(genClasses generator))(GeneratedSlotList.rows x)(nth j(nth m slot_rows[])[]);
  recursor_model:EnvModel(consBlockRecsT(Env_find env2)p 0 entries env2);
  recursor_growth:EnvironmentGrowth.Grows env2(em_cval middle)
    (consBlockRecsT(Env_find env2)p 0 entries env2)(em_cval recursor_model);
  assigned:forall i entry,nth_error entries i=Some entry->
    Env_find(consBlockRecsT(Env_find env2)p 0 entries env2)(cv_name(fst entry))=Some(info i entry) /\
    forall phi,em_cval recursor_model(cv_name(fst entry))phi=value generator prefix slot_rows i phi;
  final_values:em_cval final=em_cval recursor_model;
  final_extension:SourceModelExtension.Holds(consBlockRecsT(Env_find env2)p 0 entries env2)
    (em_cval recursor_model)out(em_cval final)
}.
End Witness.
End GeneralBlockRecursorConstruction.
