(** The induction contract for original lv_simp, with physical growth and
    source semantics; the complete routine discharges it by execution fuel. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaNameLevelState AguaLArenaNameLevelInvariant AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth.
Import ListNotations X64Words AguaL AguaLArenaNameLevelState AguaLArenaNameLevelInvariant AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLLevelSimplifyContract.
Definition LevelSimplifyWith (valid : mem -> Prop) p fuel levels:=forall s input value returned final,
 valid (heap s)->RuntimeLevelRead levels(heap s)input value->
 invoke p(exec p fuel)"lv_simp"[input]s=Ok(returned,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,returned=[handle]/\RuntimeLevelRead levels(heap final)handle(Syntax.Level_simplify value).
Definition LevelSimplifyContract p fuel names levels :=
 LevelSimplifyWith (NameLevelState names levels) p fuel levels.
Definition LevelSimplifyContract_invariant p fuel names levels :=
 LevelSimplifyWith (NameLevelInvariant names levels) p fuel levels.
Definition binarySource(isMax:bool)a b:=if isMax then Syntax.LMax a b else Syntax.LIMax a b.
Definition binaryTag(isMax:bool):Z:=if isMax then 2%Z else 3%Z.
End AguaLLevelSimplifyContract.
