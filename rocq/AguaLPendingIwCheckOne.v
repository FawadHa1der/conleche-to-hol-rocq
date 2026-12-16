(** The group's first pair stores the width read from its member. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLPendingIwDrivers AguaLPendingIwList
  AguaLPendingBlockPairing AguaLFrontIdGet AguaCheckerSourcePart005.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLPendingIwPrefix AguaLPendingIwDrivers AguaLPendingIwList
  AguaLPendingBlockPairing AguaLFrontIdGet.
Module AguaLPendingIwCheckOne.

Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Lemma check_block_ctors_one_code :
  lookup AguaCheckerSourceProgram "check_block_ctors_one" = Some AguaCheckerSourceFn0189.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.

Theorem one fuel v v0 shape lps nl member former m values t :
  run AguaCheckerSourceProgram fuel "check_block_ctors_one"
    [v;v0;shape;lps;nl;member;former] m = Ok (values,t) ->
  Grows m t /\ OldRow t (hd (W 0) values) (cell m (add member (W 3))).
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ check_block_ctors_one_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0189 body] in Body. reduce_body Body.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [src|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [ix|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [rows|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [width|err] eqn:Width; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [nm|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [np|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [sort|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [flag|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [elt|err]; reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "check_sum_ctors" ?ps ?heap0] =>
      destruct (run prog fk "check_sum_ctors" ps heap0) as [[r1 m1]|err] eqn:Call1;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "rec2" ?ps ?heap0] =>
      destruct (run prog fk "rec2" ps heap0) as [[r2 m2]|err] eqn:Call2;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "rec2" ?ps ?heap0] =>
      destruct (run prog fk "rec2" ps heap0) as [[r3 m3]|err] eqn:Call3;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst sig last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t. rewrite Result. cbn [retVal hd tl].
  pose proof (checked_call "check_sum_ctors" _ _ _ _ _ Call1 eq_refl) as First.
  pose proof (checked_group _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Call1) as Count.
  apply U_injective in Count.
  destruct (AguaLPendingIwList.rec2 _ _ _ _ _ _ Call2) as [Second Record].
  destruct (AguaLPendingIwList.rec2 _ _ _ _ _ _ Call3) as [Third _].
  split.
  - exact (chain _ _ _ First (chain _ _ _ Second Third)).
  - rewrite Count in Record. unfold cell. rewrite (front_id_ld64 _ _ _ _ Width).
    exact (keep_row _ _ _ _ Third Record).
Qed.

End AguaLPendingIwCheckOne.
Print Assumptions AguaLPendingIwCheckOne.one.
