(** Read back the first two fields of the initial shape. Both come
    directly from block_shape_members_of. The sealing branches differ
    only in their later fields. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLPendingIwMembers AguaLPendingIwWrites AguaLArenaWriteRecordValue
   AguaCheckerSourcePart003.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLPendingIwPrefix AguaLPendingIwMembers AguaLArenaWriteRecordValue.
Module AguaLPendingIwPackedShape.

Lemma block_shape_pack_code :
  lookup AguaCheckerSourceProgram "block_shape_pack" = Some AguaCheckerSourceFn0107.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Theorem fields fuel ptr n a b c d e f g m vs t :
  run AguaCheckerSourceProgram fuel "block_shape_pack" [ptr;n;a;b;c;d;e;f;g] m = Ok (vs,t) ->
  cell t (hd (W 0) vs) = ptr /\ cell t (add (hd (W 0) vs) (W 1)) = n.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ block_shape_pack_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0107 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "iw_alloc" ?ps ?heap0] =>
      destruct (run prog fk "iw_alloc" ps heap0) as [[dest mid]|err] eqn:Alloc;
        reduce_body Body; [|discriminate]
  end.
  destruct (bound (hd (W 0) dest) (words mid (tier0 200))) eqn:First;
    reduce_body Body; [|discriminate].
  match type of Body with
  | context [bound ?idx ?xs] =>
      destruct (bound idx xs) eqn:Second; reduce_body Body; [|discriminate]
  end.
  do 7 match type of Body with
  | context [bound ?idx ?xs] =>
      destruct (bound idx xs); reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst sig last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t. rewrite Result. cbn [retVal hd tl].
  destruct (allocated _ _ _ _ _ Alloc) as (_ & Base & Safe & _).
  assert (Width : U (W 9) = 9) by (rewrite U_W; reflexivity).
  rewrite Width in Safe. unfold cell. split.
  - do 8 (rewrite read_word_set64_index by (apply distinct; lia)).
    apply read_word_here. exact First.
  - do 7 (rewrite read_word_set64_index by (apply separate; lia)).
    apply read_word_here. exact Second.
Qed.

Theorem pack fuel ptr n a b c d e f g m vs t widths :
  run AguaCheckerSourceProgram fuel "block_shape_pack" [ptr;n;a;b;c;d;e;f;g] m = Ok (vs,t) ->
  Old m ptr n widths ->
  U (hd (W 0) vs) + 9 <= top t /\ Present t (hd (W 0) vs).
Proof.
  intros Run Rows.
  destruct (AguaLPendingIwWrites.record_frame _ 9 fuel _ m vs t
    AguaLPendingIwWrites.record9 ltac:(lia) ltac:(unfold wordModulus; lia) Run)
    as (Grow & Base & Bump & _).
  change (top t = top m + 9) in Bump.
  destruct (fields _ _ _ _ _ _ _ _ _ _ _ _ _ Run) as [Head Count].
  split; [lia|]. exists widths. rewrite Head,Count. exact (keep _ _ _ _ _ Grow Rows).
Qed.

End AguaLPendingIwPackedShape.
Print Assumptions AguaLPendingIwPackedShape.fields AguaLPendingIwPackedShape.pack.
