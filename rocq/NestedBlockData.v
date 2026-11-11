(** The actual unrestricted nested constructor construction supplies all
    seven static data laws in the same final recursor/table model. The final
    model is an explicit extension of the constructed middle model; no
    projection, eta, unit or constructor-field law is a caller premise. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot HoleAcc
  NestedConstructorConstruction SourceModelExtension SourceSignedFoundation
  SourceStoredFoundation SourceFoundation SourceInstalledInvariant SourceDataInvariant
  NestedBlockTables NestedBlockProjection NestedBlockFields NestedBlockEtaTargets
  NestedBlockEta NestedBlockUnits.
Unset Implicit Arguments.
Module NestedBlockData.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Data.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env)
  (result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q out).
Variable final:EnvModel out.
Hypothesis final_growth:SourceModelExtension.Holds
  (InductiveBlocks.consBlockCtors
    (ctxNumParams(NestedConstructorConstruction.context C M H env old mode fuel decl raw q out result))
    (passCtors q)(passEnv q))
  (em_cval(NestedConstructorConstruction.middle C M H env old mode fuel decl raw q out result))out(em_cval final).
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some raw.
Variable prior:SourceSignedFoundation.State C M H env old.
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Local Definition installed_old:=SourceFoundation.semantic C M H env old
  (SourceStoredFoundation.foundation C M H env old(SourceSignedFoundation.stored C M H env old prior)).
Local Definition data_old:=SourceInstalledInvariant.data C M H env old installed_old.
Theorem installed:SourceDataInvariant.Holds out(em_cval final).
Proof.
  pose proof(NestedConstructorConstruction.tail C M H env old mode fuel decl raw q out result)as tail.
  constructor.
  - exact(NestedBlockTables.presence C M H env old mode fuel decl raw q out result final final_growth
      (SourceDataInvariant.table_presence _ _ data_old)decl tail).
  - exact(NestedBlockTables.constructors C M H env old mode fuel decl raw q out result final final_growth
      (SourceDataInvariant.table_presence _ _ data_old)(SourceDataInvariant.projection_constructors _ _ data_old)decl tail).
  - eapply NestedBlockProjection.installed with(sourceNp:=sourceNp)(decl:=decl)(result:=result)(block:=decl);eassumption.
  - exact(NestedBlockFields.installed C M H env old mode fuel decl raw q out result final final_growth
      (SourceDataInvariant.projection_fields _ _ data_old)(SourceDataInvariant.projection_constructors _ _ data_old)
      (SourceDataInvariant.table_presence _ _ data_old)decl tail).
  - eapply NestedBlockEtaTargets.installed with(C:=C)(M:=M)(H:=H)(env:=env)(old:=old)(mode:=mode)(fuel:=fuel)
      (rawp:=raw)(q:=q)(result:=result)(decl:=decl)(block:=decl);try eassumption;exact installed_old.
  - eapply NestedBlockEta.installed with(sourceNp:=sourceNp)(decl:=decl)(result:=result)(block:=decl);eassumption.
  - eapply NestedBlockUnits.installed with(sourceNp:=sourceNp)(decl:=decl)(result:=result)(block:=decl);try eassumption;exact installed_old.
Qed.
End Data.
End NestedBlockData.
Print Assumptions NestedBlockData.installed.
