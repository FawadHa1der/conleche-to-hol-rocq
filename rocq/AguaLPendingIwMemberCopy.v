(** Reconstruct the copied vector at its destination. The old vector
    and its width words lie below the original frontier. The new cells
    lie in the freshly allocated interval. No relationship between
    constructor lists or between the widths of different rows is needed. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLPendingIwMembers AguaLPendingIwWrites AguaLArenaWriteRecordValue
   AguaLFrontIdGet AguaCheckerSourcePart027 AguaCheckerSourcePart047
   AguaCheckerSourcePart003.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLPendingIwPrefix AguaLPendingIwMembers AguaLArenaWriteRecordValue AguaLFrontIdGet.
Module AguaLPendingIwMemberCopy.

Lemma block_shape_members_of_code :
  lookup AguaCheckerSourceProgram "block_shape_members_of" = Some AguaCheckerSourceFn0102.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Lemma move m src n widths :
  Old m src n widths ->
  forall fuel dest before vs t,
    run AguaCheckerSourceProgram fuel "iw_copy" [dest;src;n] before = Ok (vs,t) ->
    Grows m before -> top m <= U dest -> U dest + U n <= top before ->
    Grows m t /\ top t = top before /\ Old t dest n widths.
Proof.
  intro Rows. induction Rows as [src n Zero|src n widths Nonzero Here Row Tail IH];
    intros fuel dest before vs t Run Grow Start Room;
    destruct (@invoke_body _ _ _ _ _ _ _ _ iw_copy_code (from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & _ & Final);
    destruct fuel as [|k]; try (rewrite exec_zero in Body; discriminate).
  all: rewrite exec_unroll in Body; cbn [AguaCheckerSourceFn0866 body] in Body; reduce_body Body.
  - rewrite Zero in Body. reduce_body Body. injection Body as Signal Last. subst last.
    apply (f_equal heap) in Final. cbn [heap] in Final. subst t.
    split; [exact Grow|]. split; [reflexivity|apply Nil; exact Zero].
  - rewrite Nonzero in Body. reduce_body Body.
    destruct (ld64 before (tier0 200) src) as [value|err] eqn:Read;
      reduce_body Body; [|discriminate].
    destruct (bound dest (words before (tier0 200))) eqn:Inside;
      reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setHeap] in Body.
    destruct (run AguaCheckerSourceProgram k "iw_copy"
      [add dest (W 1);add src (W 1);sub n (W 1)] (set64 before (tier0 200) dest value))
      as [[out after]|err] eqn:Copy; reduce_body Body; [|discriminate].
    injection Body as Signal Last. subst last.
    apply (f_equal heap) in Final. cbn [heap setLoc] in Final. subst t.
    pose proof (AguaLPendingBasisWidth.pred _ Nonzero) as Dec.
    pose proof (U_range (sub n (W 1))). pose proof (top_bound before).
    assert (Inc : U (add dest (W 1)) = U dest + 1) by (apply offset; lia).
    pose proof (join _ _ _ _ Grow (store _ _ _ value (proj1 Grow) Start)) as Write.
    destruct (IH _ _ _ _ _ Copy Write ltac:(lia) ltac:(rewrite write_top; lia))
      as (Kept & End & Moved). rewrite write_top in End.
    split; [exact Kept|]. split; [exact End|].
    eapply (more_at m after dest n widths (cell m src)); [exact Kept|exact Nonzero|lia| |exact Row|exact Moved].
    rewrite (copy _ _ _ _ _ _ _ Copy ltac:(lia) dest ltac:(lia)).
    rewrite <- (proj2 Grow _ Here). unfold cell.
    rewrite (front_id_ld64 _ _ _ _ Read). apply read_word_here. exact Inside.
Qed.

Lemma prepend fuel row src n m vs t widths :
  run AguaCheckerSourceProgram fuel "sl_cons" [row;src;n] m = Ok (vs,t) ->
  U (add row (W 3)) < top m -> Old m src n widths ->
  Old t (hd (W 0) vs) (hd (W 0) (tl vs)) (cell m (add row (W 3)) :: widths).
Proof.
  intros Run Row Rows.
  destruct (@invoke_body _ _ _ _ _ _ _ _ sl_cons_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1509 body] in Body. reduce_body Body.
  destruct (X64Words.eqb (add n (W 1)) (W 0)) eqn:Guard; reduce_body Body; [discriminate|].
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "iw_alloc" ?ps ?heap0] =>
      destruct (run prog fk "iw_alloc" ps heap0) as [[ptr mid]|err] eqn:Alloc;
        reduce_body Body; [|discriminate]
  end.
  destruct (bound (hd (W 0) ptr) (words mid (tier0 200))) eqn:Inside;
    reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "iw_copy" ?ps ?heap0] =>
      destruct (run prog fk "iw_copy" ps heap0) as [[out after]|err] eqn:Copy;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst sig last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t. rewrite Result. cbn [retVal hd tl].
  destruct (allocated _ _ _ _ _ Alloc) as (Grow & Base & Safe & Bump).
  rewrite (AguaLPendingEnvPush.no_wrap _ Guard) in Safe,Bump.
  pose proof (U_range n).
  assert (Inc : U (add (hd (W 0) ptr) (W 1)) = top m + 1) by (rewrite offset by lia; lia).
  pose proof (join _ _ _ _ Grow
    (store _ _ (hd (W 0) ptr) row (proj1 Grow) ltac:(lia))) as Write.
  destruct (move _ _ _ _ Rows _ _ _ _ _ Copy Write ltac:(lia) ltac:(rewrite write_top; lia))
    as (Kept & End & Moved). rewrite write_top in End.
  assert (Dec : sub (add n (W 1)) (W 1) = n).
  { apply U_injective. rewrite (AguaLPendingBasisWidth.pred _ Guard),
      (AguaLPendingEnvPush.no_wrap _ Guard). lia. }
  eapply (more_at m after (hd (W 0) ptr) (add n (W 1)) widths row);
    [exact Kept|exact Guard|lia| |exact Row|].
  - rewrite (copy _ _ _ _ _ _ _ Copy ltac:(lia) (hd (W 0) ptr) ltac:(lia)).
    unfold cell. apply read_word_here. exact Inside.
  - rewrite Dec. exact Moved.
Qed.

Theorem created fuel a n b c m vs t :
  run AguaCheckerSourceProgram fuel "block_shape_members_of" [a;n;b;c] m = Ok (vs,t) ->
  exists widths, Old t (hd (W 0) vs) (hd (W 0) (tl vs)) widths.
Proof.
  revert a n b c m vs t.
  induction fuel as [|k IH]; intros a n b c m vs t Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ block_shape_members_of_code (from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & Result & Final); [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0102 body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)); reduce_body Body.
  { injection Body as Signal Last. subst sig. rewrite Result. exists []. apply Nil.
    apply X64Words.eqb_refl. }
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "block_shape_members_of" ?ps ?heap0] =>
      destruct (run prog fk "block_shape_members_of" ps heap0) as [[tail first]|err] eqn:Tail;
        reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [x0|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [x1|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [x2|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [x3|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [x4|err]; reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "rec4" ?ps ?heap0] =>
      destruct (run prog fk "rec4" ps heap0) as [[row second]|err] eqn:Make;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "sl_cons" ?ps ?heap0] =>
      destruct (run prog fk "sl_cons" ps heap0) as [[out after]|err] eqn:Cons;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst sig last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t. rewrite Result. cbn [retVal hd tl].
  destruct (IH _ _ _ _ _ _ _ Tail) as [widths OldTail].
  destruct (AguaLPendingIwWrites.record_frame _ 4 k _ _ _ _
    AguaLPendingIwWrites.record4 ltac:(lia) ltac:(unfold wordModulus; lia) Make)
    as (Grow & Base & Bump & Safe).
  change (top second = top first + 4) in Bump.
  assert (Here : U (add (hd (W 0) row) (W 3)) < top second) by (rewrite offset by lia; lia).
  exists (cell second (add (hd (W 0) row) (W 3)) :: widths).
  exact (prepend _ _ _ _ _ _ _ _ Cons Here (keep _ _ _ _ _ Grow OldTail)).
Qed.

End AguaLPendingIwMemberCopy.
Print Assumptions AguaLPendingIwMemberCopy.move AguaLPendingIwMemberCopy.prepend
   AguaLPendingIwMemberCopy.created.
