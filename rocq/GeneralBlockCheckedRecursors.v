(** The bare generated-RHS checker service is attached to the same
    concrete recursor model and assignments. It is established during
    construction before the new iota contracts are installed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall
  BlockParts BlockPositivity BlockRecursor BlockRecCheck BlockTail GeneralBlockConstruction GeneralBlockRecursorConstruction
  SourceRecursorWitness BareRecursorModel SourceClaims.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralBlockCheckedRecursors.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall.
Section Checked.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(ops:CheckerOps)(rawp:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env)
  (result:GeneralBlockConstruction.Result C M H env old ops rawp q out)(decl:list ConstantInfo)
  (witness:GeneralBlockRecursorConstruction.Witness C M H env old ops rawp q out result decl).
Local Abbreviation ctx:=(GeneralBlockConstruction.context C M H env old ops rawp q out result).
Local Abbreviation env2:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Local Abbreviation p:=(passShape q).
Local Abbreviation entries:=(GeneralBlockRecursorConstruction.entries C M H env old ops rawp q out result decl witness).
Local Abbreviation g:=(GeneralBlockRecursorConstruction.generator C M H env old ops rawp q out result decl witness).
Local Abbreviation gens:=(GeneralBlockRecursorConstruction.signatures C M H env old ops rawp q out result decl witness).
Local Abbreviation rd:=(passReading q).
Local Abbreviation recmodel:=(GeneralBlockRecursorConstruction.recursor_model C M H env old ops rawp q out result decl witness).
Local Abbreviation envR:=(classFeR p(genClasses g)gens(readClasses rd)env2).
Definition model:EnvModel envR:=BareRecursorModel.installed ops env2 envR g(classRecOf(readClasses rd)gens)
  gens(readClasses rd)entries p
  (SourceRecursorWitness.rules _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (GeneralBlockRecursorConstruction.facts C M H env old ops rawp q out result decl witness))recmodel.
Definition Holds:Prop:=forall phi e ty,opInfer ops envR 0 e=ret ty->SourceClaims.Full envR model phi 0 e ty.
End Checked.
End GeneralBlockCheckedRecursors.
