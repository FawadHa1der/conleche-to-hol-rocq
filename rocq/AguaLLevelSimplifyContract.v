(** The induction contract for original lv_simp, with physical growth and
    source semantics; the complete routine discharges it by execution fuel. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaNameLevelState AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth.
Import ListNotations X64Words AguaL AguaLArenaNameLevelState AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLLevelSimplifyContract.
Definition LevelSimplifyContract p fuel names levels:=forall s input value returned final,
 NameLevelState names levels(heap s)->RuntimeLevelRead levels(heap s)input value->
 invoke p(exec p fuel)"lv_simp"[input]s=Ok(returned,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,returned=[handle]/\RuntimeLevelRead levels(heap final)handle(Syntax.Level_simplify value).
Definition binarySource(isMax:bool)a b:=if isMax then Syntax.LMax a b else Syntax.LIMax a b.
Definition binaryTag(isMax:bool):Z:=if isMax then 2%Z else 3%Z.
End AguaLLevelSimplifyContract.
