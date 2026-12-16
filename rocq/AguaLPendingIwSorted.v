(** block_shape_with_sort allocates its own nine-word record. Its
    first store precedes the old count read. Its remaining seven stores
    follow the new count write. Distinguish these two uses of freshness. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLArenaWriteRecordValue AguaLFrontIdGet AguaLPendingIwDrivers AguaLPendingIwFixed
   AguaLPendingBlockLengths AguaCheckerSourcePart006 AguaCheckerSourcePart003.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLPendingIwPrefix AguaLArenaWriteRecordValue AguaLFrontIdGet AguaLPendingIwDrivers.
Module AguaLPendingIwSorted.

Lemma block_shape_with_sort_code :
  lookup AguaCheckerSourceProgram "block_shape_with_sort" = Some AguaCheckerSourceFn0118.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Definition Moved m p t q :=
  U q + 9 <= top t /\
  (U p + 9 <= top m -> cell t (add q (W 1)) = cell m (add p (W 1))) /\
  (U p + 9 <= top m -> cell t q = cell m p) /\
  Grows m t.

Lemma earlier m p u t q :
  Grows m u -> Moved u p t q -> Moved m p t q.
Proof.
  intros Grow (End & Equal & First & Rest).
  pose proof (proj1 Grow) as Le.
  split; [exact End|]. split.
  - intro Old. rewrite Equal by lia. apply (proj2 Grow).
    assert (Bound : top m < wordModulus) by (unfold top; exact (proj2 (U_range _))).
    rewrite offset by lia. lia.
  - split; [|exact (chain _ _ _ Grow Rest)].
    intro Old. rewrite First by lia. apply (proj2 Grow). lia.
Qed.

Lemma later m p u q t :
  Moved m p u q -> Grows u t -> Moved m p t q.
Proof.
  intros (Old & Equal & First & Grow) Rest. pose proof (proj1 Rest) as Le.
  split; [lia|]. split.
  - intro Start. rewrite <- (Equal Start). apply (proj2 Rest).
    assert (Bound : top u < wordModulus) by (unfold top; exact (proj2 (U_range _))).
    rewrite offset by lia. lia.
  - split; [|exact (chain _ _ _ Grow Rest)].
    intro Start. rewrite <- (First Start). apply (proj2 Rest). lia.
Qed.

Theorem copied fuel shape lev m vs t :
  run AguaCheckerSourceProgram fuel "block_shape_with_sort" [shape;lev] m = Ok (vs,t) ->
  Moved m shape t (hd (W 0) vs).
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ block_shape_with_sort_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0118 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "pin_word" ?ps ?heap0] =>
      destruct (run prog fk "pin_word" ps heap0) as [[pin first]|err] eqn:Pin;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "lvl_eq_c" ?ps ?heap0] =>
      destruct (run prog fk "lvl_eq_c" ps heap0) as [[answer second]|err] eqn:CompareCall;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "iw_alloc" ?ps ?heap0] =>
      destruct (run prog fk "iw_alloc" ps heap0) as [[ptr mid]|err] eqn:Alloc;
        reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [v0|err] eqn:Read0; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [bound ?address (words ?mem (tier0 200))] =>
      destruct (bound address (words mem (tier0 200))) eqn:Room0; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [v1|err] eqn:Read1; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [bound ?address (words ?mem (tier0 200))] =>
      destruct (bound address (words mem (tier0 200))) eqn:Room; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [v2|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [bound ?address (words ?mem (tier0 200))] =>
      destruct (bound address (words mem (tier0 200))); reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [v3|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [bound ?address (words ?mem (tier0 200))] =>
      destruct (bound address (words mem (tier0 200))); reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [v4|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [bound ?address (words ?mem (tier0 200))] =>
      destruct (bound address (words mem (tier0 200))); reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [v5|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [bound ?address (words ?mem (tier0 200))] =>
      destruct (bound address (words mem (tier0 200))); reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [bound ?address (words ?mem (tier0 200))] =>
      destruct (bound address (words mem (tier0 200))); reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [v7|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [bound ?address (words ?mem (tier0 200))] =>
      destruct (bound address (words mem (tier0 200))); reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [bound ?address (words ?mem (tier0 200))] =>
      destruct (bound address (words mem (tier0 200))); reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst sig last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t. rewrite Result. cbn [retVal hd tl].
  destruct (allocated _ _ _ _ _ Alloc) as (Grow & Base & Safe & Bump).
  assert (Nine : U (W 9) = 9) by (rewrite U_W; reflexivity).
  rewrite Nine in Safe,Bump.
  pose proof (chain _ _ _ (quiet_run "pin_word" _ _ _ _ _ eq_refl Pin)
    (chain _ _ _ (quiet_run "lvl_eq_c" _ _ _ _ _ eq_refl CompareCall) Grow)) as ToMid.
  assert (Fresh : top m <= U (hd (W 0) ptr)).
  { rewrite Base. pose proof (proj1 (quiet_run "pin_word" _ _ _ _ _ eq_refl Pin)).
    pose proof (proj1 (quiet_run "lvl_eq_c" _ _ _ _ _ eq_refl CompareCall)). lia. }
  pose proof (join _ _ _ _ ToMid (store _ _ _ v0 (proj1 ToMid) Fresh)) as Before.
  split; [rewrite !write_top; lia|].
  split.
  - intro Old.
    assert (Member : U (add shape (W 1)) < top m).
    { rewrite offset by lia. lia. }
    rewrite <- (proj2 Before _ Member). unfold cell.
    rewrite (front_id_ld64 _ _ _ _ Read1).
    do 7 (rewrite read_word_set64_index by (apply separate; lia)).
    apply read_word_here. exact Room.
  - split.
    + intro Old. rewrite <- (proj2 ToMid shape ltac:(lia)). unfold cell.
      rewrite (front_id_ld64 _ _ _ _ Read0).
      do 8 (rewrite read_word_set64_index by (apply distinct; lia)).
      apply read_word_here. exact Room0.
    + unfold Grows.
      do 8 (eapply AguaLPendingIwFixed.longer; [|rewrite offset by lia; lia]).
      exact Before.
Qed.

Theorem installed fuel v shape raw m vs t :
  run AguaCheckerSourceProgram fuel "check_block_inds" [v;shape;raw] m = Ok (vs,t) ->
  Moved m shape t (hd (W 0) (tl (tl (tl vs)))).
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingBlockLengths.check_block_inds_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0193 body] in Body. reduce_body Body.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [rows|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [n|err]; reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb n (W 0)); reduce_body Body; [discriminate|].
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [row|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [param|err]; reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "check_block_tele" ?ps ?heap0] =>
      destruct (run prog fk "check_block_tele" ps heap0) as [[r1 m1]|err] eqn:Call1;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "check_block_teles" ?ps ?heap0] =>
      destruct (run prog fk "check_block_teles" ps heap0) as [[r2 m2]|err] eqn:Call2;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "check_block_agree" ?ps ?heap0] =>
      destruct (run prog fk "check_block_agree" ps heap0) as [[r3 m3]|err] eqn:Call3;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "block_shape_with_sort" ?ps ?heap0] =>
      destruct (run prog fk "block_shape_with_sort" ps heap0) as [[r4 m4]|err] eqn:Call4;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "check_block_inds_cv_tas" ?ps ?heap0] =>
      destruct (run prog fk "check_block_inds_cv_tas" ps heap0) as [[r5 m5]|err] eqn:Call5;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "cons_block_inds" ?ps ?heap0] =>
      destruct (run prog fk "cons_block_inds" ps heap0) as [[r6 m6]|err] eqn:Call6;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst sig last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t. rewrite Result. cbn [retVal hd tl].
  pose proof (chain _ _ _ (checked_call "check_block_tele" _ _ _ _ _ Call1 eq_refl)
    (chain _ _ _ (checked_call "check_block_teles" _ _ _ _ _ Call2 eq_refl)
                 (checked_call "check_block_agree" _ _ _ _ _ Call3 eq_refl))) as Before.
  pose proof (chain _ _ _ (checked_call "check_block_inds_cv_tas" _ _ _ _ _ Call5 eq_refl)
    (checked_call "cons_block_inds" _ _ _ _ _ Call6 eq_refl)) as After.
  exact (later _ _ _ _ _ (earlier _ _ _ _ _ Before (copied _ _ _ _ _ _ Call4)) After).
Qed.

End AguaLPendingIwSorted.
Print Assumptions AguaLPendingIwSorted.earlier AguaLPendingIwSorted.later
   AguaLPendingIwSorted.copied AguaLPendingIwSorted.installed.
