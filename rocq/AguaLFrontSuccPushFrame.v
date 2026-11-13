(** Real successor metadata/record append plus optional exact-word growth
    preserves both complete frontend ID tables. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaLevelColumnPushInvoke AguaLArenaLevelColumnCallFrame
  AguaLArenaWordInternCode AguaLFrontAllTableFrame.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaLevelColumnPushInvoke AguaLArenaLevelColumnCallFrame
  AguaLArenaWordInternCode AguaLFrontAllTableFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSuccPushFrame.
Local Opaque U W.
Theorem front_succ_push_call_frame p name fuel table state tier d r final :
  U tier<2 -> TierLayout (constructorSchema CSucc) (heap state) tier ->
  keyedProbe 7 (heap state) tier (fnvWord (locals state 0)) (locals state 0)=[W 0;W 0;locals state 5;d] ->
  lookup p name=Some (completeLevelColumnPush (constructorSchema CSucc) 55 table) ->
  step p (exec p fuel) (wordPushCall name tier) state=Ok(r,final) ->
  r=Normal /\ FrontTablesFrame (heap state) (heap final).
Proof.
  intros Tier Layout Probe Lookup;cbn [wordPushCall step evalArgs evalE bind].
  destruct (invoke p (exec p fuel) name [tier;locals state 0;locals state 5] state)
    as [[values mid]|error] eqn:Call;cbn [bind];[|discriminate].
  destruct (level_column_call_frame p name fuel (constructorSchema CSucc) 55 table state tier
    (locals state 0) (locals state 5) d values mid (constructor_schema_wf CSucc) eq_refl
    ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Tier Layout Probe Lookup Call) as [Bound Frame].
  intro Run;injection Run as Signal Output;subst r final;split;[reflexivity|].
  eapply front_tables_trans;[apply front_tables_append;exact Tier|].
  apply front_tables_array_words;apply Frame;discriminate.
Qed.
Print Assumptions front_succ_push_call_frame.
End AguaLFrontSuccPushFrame.
