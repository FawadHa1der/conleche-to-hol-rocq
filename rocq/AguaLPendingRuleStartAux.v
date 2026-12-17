(** The first output pair in the tagged reply of aux_rule_fire is
    the original view_ls pair. All recursion through abstract_prefix_list
    allocates at the IW frontier and preserves this exact earlier slice. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLAbiLayout AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingIwPrefix AguaLPendingIwWrites AguaLPendingTempListScratchIwVector
  AguaLPendingTempListScratchIwCopy AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingRuleStartLists AguaLPendingRuleStartView
  AguaCheckerSourcePart000 AguaCheckerSourcePart001.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLAbiLayout AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingIwPrefix AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleStartAux.
Local Notation P := AguaCheckerSourceProgram.

Lemma list_code : lookup P "abstract_prefix_list" = Some AguaCheckerSourceFn0014.
Proof. reflexivity. Qed.
Lemma code : lookup P "aux_rule_fire" = Some AguaCheckerSourceFn0050.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U add sub X64Words.eqb ld64 bound set64 exec invoke run.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap] in H.

Local Opaque abiFuelM.
Lemma grow k depth src n m vs t :
  run P k "abstract_prefix_list" [depth;src;n] m = Ok (vs,t) -> Grows m t.
Proof.
  revert src n m vs t.
  induction k as [|k IH]; intros src n m vs t Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ list_code (from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & _ & Final); [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0014 body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty; reduce_body Body.
  - injection Body as Signal Last. subst last.
    apply (f_equal heap) in Final. cbn [heap] in Final. subst t. exact (refl m).
  - destruct (ld64 m (tier0 200) src) as [h|err];reduce_body Body;[|discriminate].
    rewrite invoke_from_run in Body. cbn [heap] in Body.
    destruct (run P k "abstract_prefix" [depth;W 0;h] m)
      as [[hs mid]|err] eqn:Head;reduce_body Body;[|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run P k "abstract_prefix_list" [depth;add src (W 1);sub n (W 1)] mid)
      as [[ts next]|err] eqn:Tail;reduce_body Body;[|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run P k "sl_cons" [hd (W 0) hs;hd (W 0) ts;hd (W 0) (tl ts)] next)
      as [[zs out]|err] eqn:Cons;reduce_body Body;[|discriminate].
    injection Body as Signal Last. subst last.
    apply (f_equal heap) in Final. cbn [heap setHeap setLoc] in Final. subst t.
    exact (chain _ _ _ (quiet_run "abstract_prefix" _ _ _ _ _ eq_refl Head)
      (chain _ _ _ (IH _ _ _ _ _ Tail) (AguaLPendingIwWrites.cons _ _ _ _ _ _ _ Cons))).
Qed.
Definition Qualified input pins k row depth m :=
  site abiFuelM (loaded input pins) "aux_rule_fire" k (body AguaCheckerSourceFn0050)
    (State m (localsInit [row;depth])).
Theorem vector input pins k row depth m vs t :
  Qualified input pins k row depth m ->
  run P k "aux_rule_fire" [row;depth] m = Ok (vs,t) ->
  AguaLPendingTempListScratchIwCopy.Span t (hd (W 0) (tl vs)) (hd (W 0) (tl (tl vs))).
Proof.
  intros Path Run.
  pose proof (AguaLPendingRuleStartLists.lists input pins _ _ _ Path) as Lists.
  destruct (@invoke_body _ _ _ _ _ _ _ _ code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct k as [|k]; [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0050 body] in Body. reduce_body Body.
  destruct (ld64 m (tier0 200) (add row (W 1))) as [h|err];reduce_body Body;[|discriminate].
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run P k "view_ls" [h] m)
    as [[os mid]|err] eqn:View;reduce_body Body;[|discriminate].
  destruct (ld64 mid (tier0 200) (add row (W 2))) as [src|err];reduce_body Body;[|discriminate].
  destruct (ld64 mid (tier0 200) (add row (W 3))) as [n|err];reduce_body Body;[|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run P k "abstract_prefix_list" [depth;src;n] mid)
    as [[ts out]|err] eqn:PrefixRun;reduce_body Body;[|discriminate].
  injection Body as Signal Last. subst sig last.
  apply (f_equal heap) in Final. cbn [heap setLoc] in Final. subst t.
  rewrite Result. cbn [retVal hd tl].
  pose proof (AguaLPendingRuleStartView.view _ _ _ _ _ View Lists) as Words.
  pose proof (grow _ _ _ _ _ _ _ PrefixRun) as Keeps.
  apply AguaLPendingTempListScratchIwCopy.span.
  intros j Index.
  destruct (AguaLPendingTempListScratchIwVector.move _ _ _ _ _ Keeps Words j Index)
    as [Room Width]. exact (conj (Z.lt_le_trans _ _ _ Room (proj1 Keeps)) Width).
Qed.
End AguaLPendingRuleStartAux.
