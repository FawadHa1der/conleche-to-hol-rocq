(** Intermediate induction interface for the actual comparison-to-zero
    calls. The complete lv_leq theorem must discharge this interface by
    strict execution-fuel induction; it is not an endpoint assumption. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaNameGraph AguaLArenaNameLevelState AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLLevelZeroSemantics.
Import ListNotations X64Words AguaL AguaLArenaNameGraph AguaLArenaNameLevelState AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLLevelZeroSemantics.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelLeqZeroContract.
Definition LevelZeroReply returned value:=exists reply,returned=[reply]/\(reply=W 2->LevelZero value).
Definition LevelLeqZeroContract p fuel names levels:=forall s budget input zero value returned final,
 NameLevelState names levels(heap s)->nameScratchOpen names=false->RuntimeLevelRead levels(heap s)input value->RuntimeLevelRead levels(heap s)zero Syntax.LZero->
 invoke p(exec p fuel)"lv_leq"[budget;input;zero;W 4294967296]s=Ok(returned,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\LevelZeroReply returned value.
Definition LevelLeqZeroBelow p bound names levels:=forall fuel,(fuel<bound)%nat->LevelLeqZeroContract p fuel names levels.
Lemma level_leq_zero_below_weaken p bound smaller names levels:
 (smaller<=bound)%nat->LevelLeqZeroBelow p bound names levels->LevelLeqZeroBelow p smaller names levels.
Proof. intros Bound Below fuel Less;apply Below;exact(Nat.lt_le_trans _ _ _ Less Bound). Qed.
End AguaLLevelLeqZeroContract.
