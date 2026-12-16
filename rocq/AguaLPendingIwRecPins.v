(** Frame the complete pin check. At the one flattening call we
    use the member rows of the forwarded shape and the exact prefix
    produced by the preceding guards, without any array-size premise. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLPendingIwGuard AguaLPendingBlockPins AguaLPendingIwMembers
  AguaLPendingIwPrelude AguaCheckerSourcePart051.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLPendingIwPrefix AguaLPendingIwMembers AguaLPendingIwGuard.
Module AguaLPendingIwRecPins.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Lemma split_guard fuel shape nf nr src n m values t :
  run AguaCheckerSourceProgram fuel "target_rec_pins_split" [shape;nf;nr;src;n] m = Ok (values,t) ->
  U shape + 9 <= top m -> Present m shape -> Grows m t.
Proof.
  intros Run Bound Rows.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingBlockPins.target_rec_pins_split_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Heap).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1638 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "block_split" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "block_split" zzArgs zzHeap) as [[fields data]|err] eqn:SplitCall;
        reduce_body Body; [|discriminate]
  end.
  pose proof (run_grows _ _ _ _ _ _ SplitCall eq_refl) as Grow.
  destruct (X64Words.eqb (hd (W 0) fields) (W 0)) eqn:Found; reduce_body Body.
  { injection Body as Signal Last. subst last.
    apply (f_equal heap) in Heap. cbn [heap setLoc setHeap] in Heap. subst t. exact Grow. }
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [nf0|err] eqn:Former;
      reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb nf0 nf) eqn:FormerEq; reduce_body Body.
  2: { injection Body as Signal Last. subst last.
    apply (f_equal heap) in Heap. cbn [heap setLoc setHeap] in Heap. subst t. exact Grow. }
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [nr0|err] eqn:Recursor;
      reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb nr0 nr) eqn:RecEq; reduce_body Body.
  2: { injection Body as Signal Last. subst last.
    apply (f_equal heap) in Heap. cbn [heap setLoc setHeap] in Heap. subst t. exact Grow. }
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [ptr|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [nc|err] eqn:Constructor;
      reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "block_shape_all_ctors" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "block_shape_all_ctors" zzArgs zzHeap) as [[ctors endC]|err] eqn:All;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "ptr_list_names" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "ptr_list_names" zzArgs zzHeap) as [[lefts mlefts]|err] eqn:Left;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "ptr_list_names" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "ptr_list_names" zzArgs zzHeap) as [[rights mrights]|err] eqn:Right;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "sl_eq" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "sl_eq" zzArgs zzHeap) as [[answer manswer]|err] eqn:CompareCall;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst last.
  apply (f_equal heap) in Heap. cbn [heap setLoc setHeap] in Heap. subst t.
  exact (chain _ _ _ Grow
    (chain _ _ _ (AguaLPendingIwPrelude.flatten _ _ _ _ _ All (present_keep _ _ _ Bound Grow Rows))
      (chain _ _ _ (names _ _ _ _ _ _ Left)
        (chain _ _ _ (names _ _ _ _ _ _ Right) (run_grows _ _ _ _ _ _ CompareCall eq_refl))))).
Qed.

Theorem guard fuel shape src n m values t :
  run AguaCheckerSourceProgram fuel "target_rec_pins" [shape;src;n] m = Ok (values,t) ->
  U shape + 9 <= top m -> Present m shape -> Grows m t.
Proof.
  intros Run Bound PresentShape.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingBlockPins.target_rec_pins_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1636 body] in Body. reduce_body Body.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [recs|err] eqn:Recs;
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [nr|err] eqn:Recursor;
      reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "block_rec_lps_ok" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "block_rec_lps_ok" zzArgs zzHeap) as [[lps first]|err] eqn:Lps;
        reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb (hd (W 0) lps) (W 0)); reduce_body Body; [discriminate|].
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "block_rec_names_unreserved" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "block_rec_names_unreserved" zzArgs zzHeap) as [[names second]|err] eqn:Names;
        reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb (hd (W 0) names) (W 0)); reduce_body Body; [discriminate|].
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [nf|err] eqn:Former;
      reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "block_rec_split_own_aux" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "block_rec_split_own_aux" zzArgs zzHeap) as [[aux third]|err] eqn:Aux;
        reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [rows|err] eqn:Rows;
      reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "block_rec_name_set_ok" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "block_rec_name_set_ok" zzArgs zzHeap) as [[named fourth]|err] eqn:Named;
        reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb (hd (W 0) named) (W 0)); reduce_body Body; [discriminate|].
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "target_rec_pins_names" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "target_rec_pins_names" zzArgs zzHeap) as [[pins fifth]|err] eqn:Pins;
        reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb (hd (W 0) pins) (W 0)); reduce_body Body; [discriminate|].
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "target_rec_pins_split" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "target_rec_pins_split" zzArgs zzHeap) as [[verdict sixth]|err] eqn:Width;
        reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb (hd (W 0) verdict) (W 0)) eqn:Good; reduce_body Body; [discriminate|].
  injection Body as Signal Last. subst last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t.
  assert (Prefix : Grows m fifth).
  { exact (chain _ _ _ (run_grows _ _ _ _ _ _ Lps eq_refl)
      (chain _ _ _ (run_grows _ _ _ _ _ _ Names eq_refl)
        (chain _ _ _ (run_grows _ _ _ _ _ _ Aux eq_refl)
          (chain _ _ _ (run_grows _ _ _ _ _ _ Named eq_refl)
                       (run_grows _ _ _ _ _ _ Pins eq_refl))))). }
  exact (chain _ _ _ Prefix (split_guard _ _ _ _ _ _ _ _ _ Width
    (Z.le_trans _ _ _ Bound (proj1 Prefix)) (present_keep _ _ _ Bound Prefix PresentShape))).
Qed.

End AguaLPendingIwRecPins.
Print Assumptions AguaLPendingIwRecPins.split_guard
  AguaLPendingIwRecPins.guard.
