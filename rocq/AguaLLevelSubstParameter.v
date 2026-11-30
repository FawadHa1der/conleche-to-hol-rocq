(** Actual parameter-handle equality selects exactly the source single
    substitution branch. Canonical comparison follows from full stores. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax LevelCompare X64Words AguaL AguaLArenaNameGraph AguaLArenaNameLevelState AguaLFrontNameMeaning AguaLFrontPersistentNameEquality
 AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLLevelSubstCode AguaLLevelSubstContract.
Import ListNotations X64Words AguaL AguaLArenaNameGraph AguaLArenaNameLevelState AguaLFrontNameMeaning AguaLFrontPersistentNameEquality
 AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLLevelSubstCode AguaLLevelSubstContract.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelSubstParameter.
Local Opaque invoke exec.
Theorem level_subst_parameter p k names levels s name target replacement signal final:
 NameLevelState names levels(heap s)->nameScratchOpen names=false->
 RuntimeLevelRead levels(heap s)(locals s 0)(Syntax.LParam name)->FrontNameMeaning(heap s)(locals s 4)name->
 FrontNameMeaning(heap s)(locals s 1)target->RuntimeLevelRead levels(heap s)(locals s 2)replacement->
 step p k levelSubstParameter s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,signal=Returned[handle]/\RuntimeLevelRead levels(heap final)handle(sourceSubst target replacement(Syntax.LParam name)).
Proof.
 intros State Closed Input ParamMeaning Target Replacement Run.
 assert(Comparison:eqb(locals s 4)(locals s 1)=Syntax.Name_eqb target name).
 { unfold eqb at 1;rewrite Z.eqb_sym;change(eqb(locals s 1)(locals s 4)=Syntax.Name_eqb target name).
   exact(comparison names(heap s)(locals s 1)(locals s 4)target name(state_names _ _ _ State)Closed Target ParamMeaning). }
 unfold levelSubstParameter in Run;cbn[step evalC evalCmp evalE evalArgs bind]in Run;rewrite Comparison in Run.
 cbn[sourceSubst UniverseCompare.subst UniverseCompare.substGo].
 destruct(Syntax.Name_eqb target name);cbn[bind]in Run.
 all:injection Run as Signal Final;subst signal final;split;[apply runtime_growth_refl|].
 - exists(locals s 2);auto.
 - exists(locals s 0);auto.
Qed.
End AguaLLevelSubstParameter.
Print Assumptions AguaLLevelSubstParameter.level_subst_parameter.
