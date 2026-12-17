(** Every real iteration of rci_lvls_to stores the level returned by
    rom_level. The result is independent of any previously decoded environment. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaLProtectedArray
  AguaLPendingRomVector AguaLPendingDeclSafe AguaLPendingTempListAfterRomRead
  AguaLPendingRuleStartFill.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLArenaPromotionList AguaLProtectedArray AguaLPendingRuleStartFill.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleStartRom.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U add sub X64Words.eqb ld64 bound set64 exec invoke run.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap] in H.

Lemma stable k src m vs t :
  run P k "rom_level" [src] m = Ok (vs,t) ->
  words t (tier0 136) = words m (tier0 136).
Proof.
  intro Run.
  exact (call_array_preserved 136 AguaLPendingDeclSafe.stable P k "rom_level" [src]
    (State m (localsInit [])) vs (State t (localsInit []))
    (array_program_closed _ _ _ (proj1 AguaLPendingDeclSafe.pool_safe))
    eq_refl (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run) (tier0 136) eq_refl).
Qed.
Theorem levels fuel src d n m vs t :
  run P fuel "rci_lvls_to" [src;d;n] m = Ok (vs,t) ->
  Preserve m t /\ Filled t d n.
Proof.
  revert src d n m vs t.
  induction fuel as [|k IH]; intros src d n m vs t Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingRomVector.levels_code
      (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & _ & Final); [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaLPendingRomVector.vector body] in Body.
  reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty; reduce_body Body.
  - injection Body as Signal StateEq. subst last.
    apply (f_equal heap) in Final. cbn [heap] in Final. subst t.
    exact (empty _ _ _ Empty).
  - rewrite invoke_from_run in Body. cbn [heap] in Body.
    destruct (run P k "rom_level" [src] m)
      as [[rs after]|err] eqn:Read; reduce_body Body; [|discriminate].
    destruct (bound d (words after (tier0 136))) eqn:Slot; reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
    set (middle := set64 after (tier0 136) d (hd (W 0) rs)) in *.
    destruct (run P k "rci_lvls_to"
      [hd (W 0) (tl rs);add d (W 1);sub n (W 1)] middle)
      as [[out next]|err] eqn:Tail; reduce_body Body; [|discriminate].
    injection Body as Signal StateEq. subst last.
    apply (f_equal heap) in Final. cbn [heap setHeap setLoc] in Final. subst t.
    pose proof (AguaLPendingTempListAfterRomRead.level _ _ _ _ _
      (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Read)) as Small.
    destruct (IH _ _ _ _ _ _ Tail) as [Preserved Written].
    destruct (prepend after next d n _ Empty Slot Small Preserved Written) as [Keep Fill].
    exact (conj (chain _ _ _ (frame _ _ (stable _ _ _ _ _ Read)) Keep) Fill).
Qed.
End AguaLPendingRuleStartRom.
