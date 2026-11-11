(** The actual stored family of an accepted full nested constructor stage.
    Its operator uses all retained PosD fields and results in the frozen
    first model. Width and member count coincide by construction. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot FormerCheckFacts AcceptedIndexBounds
  AcceptedMotiveRange NestedConstructorConstruction NestedStoredParameters SourceNestedBlockAccessibility
  StoredIndexedDatum StoredLfpDatum.
Import ListNotations.
Unset Implicit Arguments.
Module NestedStoredDatum.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Datum.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel:nat)(decl:list ConstantInfo)
  (rawp:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Variable result:NestedConstructorConstruction.Result C M H env old mode fuel decl rawp q out.
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl rawp q out result).
Local Abbreviation first:=(NestedConstructorConstruction.first C M H env old mode fuel decl rawp q out result).
Local Abbreviation rows:=(NestedConstructorConstruction.index_rows C M H env old mode fuel decl rawp q out result).
Local Abbreviation data:=(fun m=>nth m(NestedConstructorConstruction.data C M H env old mode fuel decl rawp q out result)[]).
Definition datum:StoredLfpDatum.Data V:=StoredIndexedDatum.datum C M H(passEnv q)(em_cval first)(ctxNames ctx)
  (fun psi=>Level_eval psi(ctxSort ctx))(fun m psi=>Level_eval psi(AcceptedIndexBounds.level ctx rows m))
  (NestedStoredParameters.common C M H env old mode fuel decl rawp q out result)
  (AcceptedMotiveRange.parameters(passFormers q)ctx)
  (fun m=>FormerCheckFacts.indices(ctxNumParams ctx)(nth m(passFormers q)InductiveBlocks.defaultCV))
  (SourceNestedBlockAccessibility.fields ctx data)(SourceNestedBlockAccessibility.results ctx data)
  (fun m j=>cv_name(fst(nth j(nth m(passCtors q)[])(InductiveBlocks.defaultCV,0)))).
Theorem width:StoredLfpDatum.width datum=StoredLfpDatum.members datum.
Proof. reflexivity. Qed.
Theorem members:StoredLfpDatum.members datum=length(ctxNames ctx).
Proof. reflexivity. Qed.
Theorem parameters:forall psi,length(StoredLfpDatum.params datum psi)=ctxNumParams ctx.
Proof. intros;apply NestedStoredParameters.length_common. Qed.
End Datum.
End NestedStoredDatum.
Print Assumptions NestedStoredDatum.parameters.
