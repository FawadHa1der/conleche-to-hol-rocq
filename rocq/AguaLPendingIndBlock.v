(** The induction block allocates one destination word per entry.
    Copying the referenced record can allocate additional words before
    the reserved entry is filled. The protected prefix stays fixed. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLEnvPromoteStores
  AguaLErecAllocMeaning AguaLEnvRec AguaLPendingDecode AguaLPendingIndRec
  AguaCheckerSourceProgram AguaCheckerSourcePart022.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaLEnvPromoteKeep
  AguaLErecAllocMeaning AguaLEnvRec AguaLPendingDecode AguaLPendingIndRec.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingIndBlock.

Lemma walk_code :
  lookup AguaCheckerSourceProgram "ind_copy_go" = Some AguaCheckerSourceFn0733.
Proof. reflexivity. Qed.
Lemma block_code :
  lookup AguaCheckerSourceProgram "ind_block_to_erec" = Some AguaCheckerSourceFn0729.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram W U add sub mul X64Words.eqb ld64 bound invoke run.

Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap] in H.

Theorem walk old fuel d src n s values t :
  Keep old (heap s) -> Room old d (U n) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "ind_copy_go" [d;src;n] s = Ok (values,t) ->
  Keep old (heap t).
Proof.
  revert d src n s values t.
  induction fuel as [|k IH]; intros d src n s values t Kept Space Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ walk_code Run)
      as (sig & last & Body & _ & Final); [discriminate|].
  subst t. cbn [heap]. rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn0733 body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty; reduce_body Body.
  - injection Body as Signal StateEq. subst sig last. exact Kept.
  - destruct (ld64 (heap s) (tier0 68) src) as [v|err]; reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. cbn [heap] in Body.
    destruct (run AguaCheckerSourceProgram k "ind_rec_copy" [v] (heap s))
      as [[rs after]|err] eqn:RecordRun; reduce_body Body; [|discriminate].
    pose proof (record_keep old k v (State (heap s) (localsInit [])) _ _
      Kept (from_run _ _ _ _ _ _ RecordRun)) as K.
    destruct (bound d (words after (tier0 136))); reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
    set (middle := set64 after (tier0 136) d (hd (W 0) rs)) in *.
    destruct (run AguaCheckerSourceProgram k "ind_copy_go"
      [add d (W 1);add src (W 1);sub n (W 1)] middle)
      as [[out next]|err] eqn:Tail; reduce_body Body; [|discriminate].
    injection Body as Signal StateEq. subst sig last.
    assert (Prefix : Keep old middle) by
      (exact (AguaLEnvPromoteKeep.write old after d (hd (W 0) rs) K (proj1 Space))).
    exact (IH (add d (W 1)) (add src (W 1)) (sub n (W 1)) (State middle (localsInit [])) _ _ Prefix
      (AguaLEnvPromoteStores.remaining old d n Space Empty) (from_run _ _ _ _ _ _ Tail)).
Qed.

Theorem block_keep old fuel i s values t :
  Keep old (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "ind_block_to_erec" [i] s = Ok (values,t) ->
  Keep old (heap t).
Proof.
  intros Kept Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ block_code Call)
    as (sig & last & Body & _ & Final).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn0729 body] in Body. reduce_body Body.
  destruct (ld64 (heap s) (tier0 67) (add (W 3) (mul (W 8) i))) as [off|err];
    reduce_body Body; [|discriminate].
  destruct (ld64 (heap s) (tier0 67) (add (W 4) (mul (W 8) i))) as [n|err];
    reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "erec_alloc" [n] (heap s))
    as [[bases m]|err] eqn:Alloc; reduce_body Body; [|discriminate].
  destruct (fresh _ _ _ _ _ _ Kept Alloc) as [Next [Space _]].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "ind_copy_go" [hd (W 0) bases;off;n] m)
    as [[vs after]|err] eqn:Copy; reduce_body Body; [|discriminate].
  injection Body as Signal StateEq. subst sig last t.
  exact (walk old k (hd (W 0) bases) off n (State m (localsInit [])) _ _ Next Space (from_run _ _ _ _ _ _ Copy)).
Qed.

Theorem extension fuel i s values t :
  PoolSmall (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "ind_block_to_erec" [i] s = Ok (values,t) ->
  ArrExt (erecP (heap s)) (erecP (heap t)).
Proof.
  intros Small Call.
  assert (Start : Keep (erecP (heap s)) (heap s)).
  { split; [exact Small|]. intros j w At. exact At. }
  exact (proj2 (block_keep _ _ _ _ _ _ Start Call)).
Qed.
End AguaLPendingIndBlock.
Print Assumptions AguaLPendingIndBlock.block_keep.
Print Assumptions AguaLPendingIndBlock.extension.
