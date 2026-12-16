(** The block and inductive wrappers copy one IW or LH word per step
    into a freshly allocated EREC interval. The LH wrapper also saves
    and restores control slot 192, distinct from EREC's slot 129. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLEnvPromoteKeep
  AguaLEnvPromoteStores AguaLEnvRecReadback AguaLPendingIndRec AguaLPendingRomCv
  AguaCheckerSourceProgram AguaCheckerSourcePart001 AguaCheckerSourcePart014
  AguaCheckerSourcePart028 AguaCheckerSourcePart031.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLEnvPromoteKeep.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingBlockCopy.

Definition copy_loop name source :=
  FunDecl 3 4
  (Seq (Ite (Compare AguaL.Eq (Var 2) (Const (W 0))) (Return [Const (W 0)]) Skip)
  (Seq (St64 136 (Var 0) (Ld64 source (Var 1)))
  (Seq (Call [3%nat] name [Binary BAdd (Var 0) (Const (W 1));
    Binary BAdd (Var 1) (Const (W 1));Binary BSub (Var 2) (Const (W 1))])
    (Return [Const (W 0)])))).

Definition wrapper loop :=
  FunDecl 2 4
  (Seq (Call [2%nat] "erec_alloc" [Var 1])
  (Seq (Call [3%nat] loop [Var 2;Var 0;Var 1]) (Return [Var 2;Var 1]))).

Lemma caps_loop_code : lookup AguaCheckerSourceProgram "block_caps_at_er_copy_go" =
  Some (copy_loop "block_caps_at_er_copy_go" 200).
Proof. change (lookup AguaCheckerSourceProgram "block_caps_at_er_copy_go" = Some AguaCheckerSourceFn0060).
  reflexivity. Qed.
Lemma iw_loop_code : lookup AguaCheckerSourceProgram "er_from_iw_go" =
  Some (copy_loop "er_from_iw_go" 200).
Proof. change (lookup AguaCheckerSourceProgram "er_from_iw_go" = Some AguaCheckerSourceFn0462).
  reflexivity. Qed.
Lemma lh_loop_code : lookup AguaCheckerSourceProgram "lh_er_copy" =
  Some (copy_loop "lh_er_copy" 192).
Proof. change (lookup AguaCheckerSourceProgram "lh_er_copy" = Some AguaCheckerSourceFn0910).
  reflexivity. Qed.
Lemma caps_code : lookup AguaCheckerSourceProgram "block_caps_at_er_copy" =
  Some (wrapper "block_caps_at_er_copy_go").
Proof. change (lookup AguaCheckerSourceProgram "block_caps_at_er_copy" = Some AguaCheckerSourceFn0059).
  reflexivity. Qed.
Lemma iw_code : lookup AguaCheckerSourceProgram "er_from_iw" =
  Some (wrapper "er_from_iw_go").
Proof. change (lookup AguaCheckerSourceProgram "er_from_iw" = Some AguaCheckerSourceFn0461).
  reflexivity. Qed.
Lemma zero_code : lookup AguaCheckerSourceProgram "lv_zero_caps" = Some AguaCheckerSourceFn0997.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram W U add sub X64Words.eqb ld64 bound invoke run.

Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap] in H.

Lemma copy name source old fuel d src n s values t :
  lookup AguaCheckerSourceProgram name = Some (copy_loop name source) ->
  Keep old (heap s) -> Room old d (U n) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    name [d;src;n] s = Ok (values,t) ->
  Keep old (heap t).
Proof.
  intro Lookup. revert d src n s values t.
  induction fuel as [|k IH]; intros d src n s values t Kept Space Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ Lookup Run)
      as (sig & last & Body & _ & Final); [discriminate|].
  subst t. cbn [heap]. rewrite exec_unroll in Body.
  cbn [copy_loop body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty; reduce_body Body.
  - injection Body as Signal StateEq. subst sig last. exact Kept.
  - destruct (ld64 (heap s) (tier0 source) src) as [v|err]; reduce_body Body; [|discriminate].
    destruct (bound d (words (heap s) (tier0 136))); reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setHeap] in Body.
    destruct (run AguaCheckerSourceProgram k name
      [add d (W 1);add src (W 1);sub n (W 1)] (set64 (heap s) (tier0 136) d v))
      as [[rs next]|err] eqn:Tail; reduce_body Body; [|discriminate].
    injection Body as Signal StateEq. subst sig last.
    pose proof (AguaLEnvPromoteKeep.write old _ _ v Kept (proj1 Space)) as Prefix.
    exact (IH (add d (W 1)) (add src (W 1)) (sub n (W 1))
      (State (set64 (heap s) (tier0 136) d v) (localsInit [])) _ _ Prefix
      (AguaLEnvPromoteStores.remaining old d n Space Empty) (from_run _ _ _ _ _ _ Tail)).
Qed.

Lemma copy_allocated name loop old fuel src n s values t :
  lookup AguaCheckerSourceProgram name = Some (wrapper loop) ->
  lookup AguaCheckerSourceProgram loop = Some (copy_loop loop 200) ->
  Keep old (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    name [src;n] s = Ok (values,t) ->
  Keep old (heap t).
Proof.
  intros Lookup Loop Kept Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ Lookup Run) as (sig & last & Body & _ & Final).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [wrapper body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "erec_alloc" [n] (heap s))
    as [[bases m1]|err] eqn:Alloc; reduce_body Body; [|discriminate].
  destruct (AguaLPendingIndRec.fresh old k n _ _ _ Kept Alloc) as [K1 [Space _]].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k loop [hd (W 0) bases;src;n] m1)
    as [[rs m2]|err] eqn:Walk; reduce_body Body; [|discriminate].
  injection Body as Signal StateEq. subst sig last t.
  exact (copy loop 200 old k (hd (W 0) bases) src n (State m1 (localsInit [])) _ _
    Loop K1 Space (from_run _ _ _ _ _ _ Walk)).
Qed.

Theorem caps old k src n s values t :
  Keep old (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "block_caps_at_er_copy" [src;n] s = Ok (values,t) ->
  Keep old (heap t).
Proof.
  exact (copy_allocated "block_caps_at_er_copy" "block_caps_at_er_copy_go"
    old k src n s values t caps_code caps_loop_code).
Qed.

Theorem iw old k src n s values t :
  Keep old (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "er_from_iw" [src;n] s = Ok (values,t) ->
  Keep old (heap t).
Proof.
  exact (copy_allocated "er_from_iw" "er_from_iw_go"
    old k src n s values t iw_code iw_loop_code).
Qed.

Lemma restore old m saved :
  Keep old m -> Keep old (set64 m (tier0 1) (W 192) saved).
Proof.
  intros [Small Ext]. split; [exact Small|].
  unfold AguaLEnvRecReadback.active.
  rewrite read_word_set64_index.
  - exact Ext.
  - intro Equal. apply (f_equal U) in Equal. rewrite !U_W in Equal. discriminate.
Qed.

Theorem zero old k src s values t :
  Keep old (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "lv_zero_caps" [src] s = Ok (values,t) ->
  Keep old (heap t).
Proof.
  intros Kept Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ zero_code Run) as (sig & last & Body & _ & Final).
  destruct k as [|fuel]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn0997 body] in Body. reduce_body Body.
  destruct (ld64 (heap s) (tier0 1) (W 192)) as [saved|err]; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram fuel "lv_zero" [src] (heap s))
    as [[rs m1]|err] eqn:Check; reduce_body Body; [|discriminate].
  pose proof (AguaLPendingRomCv.stable_run old "lv_zero" _ _ _ _ _ eq_refl Kept Check) as K1.
  destruct (X64Words.eqb (hd (W 0) rs) (W 0)); cbn [negb] in Body; reduce_body Body.
  - destruct (ld64 m1 (tier0 1) (W 192)) as [current|err]; reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram fuel "erec_alloc" [sub current saved] m1)
      as [[bases m2]|err] eqn:Alloc; reduce_body Body; [|discriminate].
    destruct (AguaLPendingIndRec.fresh old fuel _ _ _ _ K1 Alloc) as [K2 [Space _]].
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram fuel "lh_er_copy"
      [hd (W 0) bases;saved;sub current saved] m2)
      as [[out m3]|err] eqn:Walk; reduce_body Body; [|discriminate].
    pose proof (copy "lh_er_copy" 192 old fuel (hd (W 0) bases) saved (sub current saved)
      (State m2 (localsInit [])) _ _ lh_loop_code K2 Space (from_run _ _ _ _ _ _ Walk)) as K3.
    destruct (bound (W 192) (words m3 (tier0 1))); reduce_body Body; [|discriminate].
    injection Body as Signal StateEq. subst sig last t. exact (restore old m3 saved K3).
  - destruct (bound (W 192) (words m1 (tier0 1))); reduce_body Body; [|discriminate].
    injection Body as Signal StateEq. subst sig last t. exact (restore old m1 saved K1).
Qed.
End AguaLPendingBlockCopy.
Print Assumptions AguaLPendingBlockCopy.caps.
Print Assumptions AguaLPendingBlockCopy.iw.
Print Assumptions AguaLPendingBlockCopy.zero.
