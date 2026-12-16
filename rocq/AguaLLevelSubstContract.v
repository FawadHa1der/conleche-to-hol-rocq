(** The local single-substitution induction invariant uses the original
    source substitution and derives name-handle comparison from complete
    stores with scratch views closed. Growth retains each argument. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax LevelCompare X64Words AguaL AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaNameLevelInvariant AguaLFrontNameMeaning
 AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth.
Import ListNotations X64Words AguaL AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaNameLevelInvariant AguaLFrontNameMeaning
 AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLLevelSubstContract.
Definition sourceSubst name replacement value:=UniverseCompare.subst[name][replacement]value.
Definition LevelSubstContract p fuel names levels:=forall s input parameter replacement value name result returned final,
 NameLevelState names levels(heap s)->nameScratchOpen names=false->
 RuntimeLevelRead levels(heap s)input value->FrontNameMeaning(heap s)parameter name->RuntimeLevelRead levels(heap s)replacement result->
 invoke p(exec p fuel)"lv_subst"[input;parameter;replacement]s=Ok(returned,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,returned=[handle]/\RuntimeLevelRead levels(heap final)handle(sourceSubst name result value).
Theorem runtime_growth_name_invariant names levels original current handle name:
 NameLevelInvariant names levels original->RuntimeLevelGrowth original current->FrontNameMeaning original handle name->FrontNameMeaning current handle name.
Proof.
 intros State Growth Meaning;pose proof(runtime_growth_shared_invariant _ _ _ _ State Growth)as After.
 eapply front_name_meaning_extend;[exact(invariant_names _ _ _ State)|exact(invariant_names _ _ _ After)|exact(fun _ _ H=>H)|exact Meaning].
Qed.

(** The constructed-state interface for existing callers. *)
Theorem runtime_growth_name names levels original current handle name:
 NameLevelState names levels original->RuntimeLevelGrowth original current->FrontNameMeaning original handle name->FrontNameMeaning current handle name.
Proof.
 intros State.
 exact (runtime_growth_name_invariant names levels original current handle name
   (constructed_state_invariant _ _ _ State)).
Qed.
End AguaLLevelSubstContract.
Print Assumptions
  AguaLLevelSubstContract.runtime_growth_name
  AguaLLevelSubstContract.runtime_growth_name_invariant.
