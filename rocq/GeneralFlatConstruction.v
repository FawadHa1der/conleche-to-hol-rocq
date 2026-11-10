(** The complete actual block pass, generated recursor stage and checked
    projection-table tail construct a model for flat blocks whose
    recursor classes are own members. All retained data, source readings,
    generated prefixes and target bounds are extracted from accepted runs.
    All accepted elimination regimes, including indexed singleton cases,
    are covered. The explicit flat/own-class restrictions below are not a
    theorem for unrestricted nested container models.
    The incoming model may contain arbitrary previously installed data;
    the semantic and raw-resolution invariants remain visible.
    This constructs values, not yet the persistent laws for the new block.
    The foundation metatheory is explicit. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail
  HoleAcc FlatRecordedData SourceInstalledInvariant SourceResolveStored SourceResolveMajor SourceResolveSyntax SourceInstalledResolution SourceFlatPassWitness
  SourcePassClassWitness SourceRecursorWitness SourceOwnTargets GeneralGeneratedRecursorStage
  SourceTableModel CoreKnot EnvironmentGrowth GeneralBlockConstruction SourceModelExtension GeneralRecursorStage.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralFlatConstruction.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall.
Module B:=InductiveBlocks.
Module W:=SourceFlatPassWitness.
Module G:=GeneralGeneratedRecursorStage.
Section Model.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)
  (decl:list ConstantInfo)(rawp:B.BlockShape)(q:BlockPass)(out:Env).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Hypothesis shape:B.blockShape sourceNp decl=Some rawp.
Hypothesis old:SourceInstalledInvariant.Holds C M H env model.
Hypothesis resolution:SourceInstalledResolution.Holds env.
Local Definition stored:=SourceInstalledResolution.stored env resolution.
Local Definition heads:=SourceInstalledResolution.heads env resolution.
Local Definition projections:=SourceInstalledResolution.projections env resolution.
Hypothesis verified:verifiedChecks mode=true.
Hypothesis accepted:checkBlock ops env decl rawp=ret out.
Hypothesis pass:checkBlockPass ops env rawp(B.blockRawRec rawp)=ret q.
Hypothesis flat:nestKindsFlat(passKinds q)=true.
Hypothesis own:SourceOwnTargets.Own(passClasses q).
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)
  (TreeMeta:P.Meta(Accessibility.BT V)).
Theorem constructed:exists built:GeneralBlockConstruction.Result C M H env model ops rawp q out,True.
Proof.
  destruct(checkBlock_run _ _ _ _ _ accepted)as[hctors[hnames[q'[hpass htail]]]].
  rewrite pass in hpass;inversion hpass;subst q'.
  destruct(SourcePassClassWitness.extract _ _ _ _ pass flat)as[ctx[holes[outs[ds hf]]]].
  pose proof(SourcePassClassWitness.root _ _ _ _ _ _ _ _ hf)as hroot.
  pose proof(SourcePassClassWitness.parameters _ _ _ _ _ _ _ _ hf)as hparams.
  pose proof(SourcePassClassWitness.classes _ _ _ _ _ _ _ _ hf)as hclasses.
  pose proof(SourcePassClassWitness.own_table _ _ _ _ _ _ _ _ hf own)as htable.
  pose proof(W.np _ _ _ _ _ _ _ _ hroot)as hnp.
  pose proof(W.names_unique _ _ _ _ _ _ _ _ hroot hnames)as hnames'.
  pose proof(W.constructors_unique _ _ _ _ _ _ _ _ hroot hctors)as hctors'.
  destruct(checkBlockTail_run _ _ _ _ htail)as[indexRows[recs[hindex[hgen htables]]]].
  pose proof(SourceOwnTargets.generated ops(passEnv q)_ (passShape q)(passParams q)(passCtors q)
    (passReading q)(passClasses q)(blockNestedBit(passShape q)(passKinds q))(passTable q)(passFormers q)decl recs
    ltac:(rewrite hparams;exact hclasses)own hgen)as htargets.
  rewrite hparams,htable in hgen;rewrite <-hnp in hgen,htables.
  pose proof hroot as hrootFull.
  destruct hroot as[hformer hgroups hctx halign habs].
  set(first:=G.model1 C M H env(passEnv q)model mode fuel rawp(passShape q)(passFormers q)ctx holes indexRows ds
    hformer hctx hnames' old verified).
  set(middle:=G.model2 C M H env(passEnv q)model mode fuel rawp(passShape q)(passFormers q)ctx holes indexRows(passCtors q)outs ds(passSorts q)sourceNp decl
    shape hformer hctx hnames' hctors' old verified halign hgroups habs stored heads projections OccChoice TupleExt TreeMeta).
  assert(hmodels:exists next:EnvModel(consBlockRecsT(Env_find(B.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)))
    (passShape q)0 recs(B.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q))),
    EnvironmentGrowth.Grows(B.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q))(em_cval middle)
      (consBlockRecsT(Env_find(B.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)))
        (passShape q)0 recs(B.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)))(em_cval next)).
  { eapply G.growing_from_constructors with(env1:=passEnv q)(rawp:=rawp)(cvs:=passFormers q)(holes:=holes)(indexRows:=indexRows)
      (outs:=outs)(dss:=ds)(sortss:=passSorts q)(sourceNp:=sourceNp)(sourceDecl:=decl)
      (rd:=passReading q)(initial:=passClasses q)(nested:=blockNestedBit(passShape q)(passKinds q))(block:=decl);
      first[eassumption|exact stored|exact heads|exact projections]. }
  destruct hmodels as[next hg].
  unshelve eexists.
  - refine{|GeneralBlockConstruction.context:=ctx;GeneralBlockConstruction.holes:=holes;
    GeneralBlockConstruction.outputs:=outs;GeneralBlockConstruction.data:=ds;GeneralBlockConstruction.index_rows:=indexRows;
    GeneralBlockConstruction.source:=hrootFull;GeneralBlockConstruction.indices:=hindex;
    GeneralBlockConstruction.first:=first;GeneralBlockConstruction.middle:=middle;
    GeneralBlockConstruction.final:=SourceTableModel.checked _ _ _ _ htables next|}.
    + apply G.growth01.
    + apply G.growth12.
    + eapply SourceModelExtension.trans;[exact(SourceModelExtension.grows _ _ _ _ hg)|].
      apply SourceModelExtension.tables.
      * exact(checkBlockTables_constants _ _ _ _ htables).
      * exact(SourceTableModel.batch_projections _ _ _ _ htables).
    + apply G.former_values.
    + apply G.constructor_values.
    + exact(GeneralRecursorStage.infer_current C M H env(passEnv q)model mode fuel rawp(passShape q)(passFormers q)ctx holes indexRows(passCtors q)outs ds(passSorts q)sourceNp decl
        shape hformer hctx hnames' old verified halign hgroups).
    + exact(GeneralRecursorStage.sort_current C M H env(passEnv q)model mode fuel rawp(passShape q)(passFormers q)ctx holes indexRows(passCtors q)outs ds(passSorts q)sourceNp decl
        shape hformer hctx hnames' old verified halign hgroups).
    + exact(GeneralRecursorStage.whnf_current C M H env(passEnv q)model mode fuel rawp(passShape q)(passFormers q)ctx holes indexRows(passCtors q)outs ds(passSorts q)sourceNp decl
        shape hformer hctx hnames' old verified halign hgroups).
    + exact(GeneralRecursorStage.defeq_current C M H env(passEnv q)model mode fuel rawp(passShape q)(passFormers q)ctx holes indexRows(passCtors q)outs ds(passSorts q)sourceNp decl
        shape hformer hctx hnames' old verified halign hgroups).
  - exact I.
Qed.
End Model.
End GeneralFlatConstruction.
Print Assumptions GeneralFlatConstruction.constructed.
