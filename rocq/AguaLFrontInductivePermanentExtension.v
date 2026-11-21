(** Installation may append shared parameter words while changing only its
    owned destination inside the earlier permanent prefix. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontParamPutRoom AguaLFrontParamPutFrame AguaLFrontParamArrayFrame
 AguaLFrontInductivePermanentOwnership.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontParamPutRoom AguaLFrontParamPutFrame AguaLFrontParamArrayFrame
 AguaLFrontInductivePermanentOwnership.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductivePermanentExtension.
Record PermanentExtension m final q size:Prop:={
 permanent_extended_owned:PermanentOwned final q size;
 permanent_extended_growth:U(readWord m(tier0 68)(W 0))<=U(readWord final(tier0 68)(W 0));
 permanent_extended_frame:WordStoreFrame[68]%nat m final;
 permanent_extended_prefix:forall index,0<U index<=U(readWord m(tier0 68)(W 0))->
 (U index<U q\/U q+U size<=U index)->readWord final(tier0 68)index=readWord m(tier0 68)index
}.
Theorem permanent_parameter_frame m final:
 ParamWriteFrame m final->ParamArrayFrame m final->WordStoreFrame[68]%nat m final.
Proof.
 intros Written Arrays;constructor.
 - intros a Other;apply Arrays;intro Same;subst a;apply Other;left;reflexivity.
 - exact(AguaLFrontDeclMemoryFrame.AguaLFrontDeclMemoryFrame.decl_sizes _ _(param_decl_frame _ _ Written)).
 - exact(param_bytes _ _ Written).
 - exact(param_globals _ _ Written).
Qed.
End AguaLFrontInductivePermanentExtension.
