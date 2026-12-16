(** The recursive list copy writes only high addresses at and after the
    original pool cursor. The list and ROM literal calls preserve every
    earlier read through publication and interning. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceState
  AguaLProtectedArray AguaLProtectedControlCell AguaLArenaMemory AguaLArenaWriteRecord
  AguaLArenaSchemaArrays AguaLArenaSlots AguaLArenaPool AguaLArenaPoolAddress
  AguaLArenaPromotionList AguaLFrontIdGet AguaLEnvPromoteCv AguaLPendingBasisWidth
  AguaLPendingScratchPool AguaCheckerSourceProgram AguaLPendingPoolLists AguaLArenaPoolPrefix AguaCheckerSourcePart045
  AguaCheckerSourcePart047 AguaCheckerSourcePart048.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceState
  AguaLProtectedArray AguaLProtectedControlCell AguaLArenaMemory AguaLArenaWriteRecord
  AguaLArenaSchemaArrays AguaLArenaSlots AguaLArenaPool AguaLArenaPoolAddress
  AguaLArenaPromotionList AguaLFrontIdGet AguaLPendingScratchPool AguaLArenaPoolPrefix.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerPoolPrefix.
Local Notation P := AguaCheckerSourceProgram.
Module L := AguaLPendingPoolLists.
Import AguaLPendingPoolLists.

Lemma store m base v : poolTier base = W 1 ->
  PoolPrefixAgree m (poolStore m base v) base.
Proof.
  intros High a Below.
  pose proof (f_equal U High) as Top. rewrite pool_tier_unsigned,one_unsigned in Top.
  pose proof (Z.div_mod (U a) 1099511627776 ltac:(lia)) as Here.
  pose proof (Z.div_mod (U base) 1099511627776 ltac:(lia)) as There.
  pose proof (Z.mod_pos_bound (U a) 1099511627776 ltac:(lia)) as X.
  pose proof (Z.mod_pos_bound (U base) 1099511627776 ltac:(lia)) as Y.
  pose proof (U_range a) as Positive.
  destruct (Z.eq_dec (U a / 1099511627776) 0) as [Low|Other].
  - assert (Tier : poolTier a = W 0)
      by (apply U_injective; rewrite pool_tier_unsigned,zero_unsigned; exact Low).
    unfold poolStore,poolRead. rewrite High,Tier. apply read_word_set64_other. discriminate.
  - assert (Tier : poolTier a = W 1)
      by (apply U_injective; rewrite pool_tier_unsigned,one_unsigned; lia).
    unfold poolStore,poolRead. rewrite High,Tier. apply read_word_set64_index.
    intro Same. apply (f_equal U) in Same. rewrite !pool_index_unsigned in Same. lia.
Qed.

Lemma publish m top v : PoolPrefixAgree m (set64 m (tier0 1) (W 0) v) top.
Proof.
  intros a Before. unfold poolRead. apply read_word_set64_other. discriminate.
Qed.

Local Opaque AguaCheckerSourceProgram.
Lemma read k f args m values t top :
  L.readers f = true -> run P k f args m = Ok (values,t) -> PoolPrefixAgree m t top.
Proof.
  intros Good Run a Before. pose proof (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run) as Call.
  pose proof (call_array_preserved 0 L.readers P k _ _ _ _ _
    (array_program_closed _ _ _ (proj1 L.checked)) Good Call
    (tierA 0 (poolTier a)) eq_refl) as Same.
  change (words t (tierA 0 (poolTier a)) = words m (tierA 0 (poolTier a))) in Same.
  unfold poolRead,readWord. now rewrite Same.
Qed.

Lemma single m a v :
  High m -> PoolPrefixAgree m (set64 (poolStore m (poolTop m) a) (tier0 1) (W 0) v) (poolTop m).
Proof.
  intro Hot. exact (pool_prefix_transitive _ _ _ _
    (store m (poolTop m) a (proj1 Hot)) (publish _ _ _)).
Qed.

Local Opaque exec invoke run ld64 add sub X64Words.eqb set64 len64 bound.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs bind heap locals localsInit nth
       setHeap setLocs setLoc Nat.eqb hd tl negb] in H.
Local Lemma plus x y : evalBin BAdd x y = add x y.
Proof. reflexivity. Qed.
Local Lemma minus x y : evalBin BSub x y = sub x y.
Proof. reflexivity. Qed.
Local Lemma shifted x : evalBin BShr x (W 40) = poolTier x.
Proof. reflexivity. Qed.
Local Lemma masked x : evalBin BAnd x (W 1099511627775) = poolIndex x.
Proof. reflexivity. Qed.
Local Opaque poolTier poolIndex.
Local Ltac expand H :=
  repeat rewrite plus in H; repeat rewrite minus in H;
  repeat rewrite shifted in H; repeat rewrite masked in H.
Lemma copy_prefix k src base n m vs t :
  poolTier base = W 1 -> U (poolIndex base) + U n < 1099511627776 ->
  run P k "spn_pool" [src;base;n] m = Ok (vs,t) ->
  PoolPrefixAgree m t base.
Proof.
  revert src base n m vs t. induction k as [|k IH]; intros src base n m vs t Tier Room Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ copy_code (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run))
      as (r & last & Body & _ & Last); [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn1532] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Zero; reduce_body Body.
  - injection Body as R End. subst last. injection Last as Eq. subst t. apply pool_prefix_reflexive.
  - expand Body.
    destruct (ld64 m (tier0 144) src) as [v|err]; reduce_body Body; [|discriminate]. expand Body.
    destruct (bound (poolIndex base) (words m (tierA 0 (poolTier base))));
      reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. reduce_body Body. expand Body.
    set (mid := set64 m (tierA 0 (poolTier base)) (poolIndex base) v) in *.
    lazymatch type of Body with
    | context [run ?prog ?fuel ?name ?args ?start] =>
      destruct (run prog fuel name args start) as [[rs out]|err] eqn:More;
        reduce_body Body; [|discriminate]
    end.
    change (run P k "spn_pool" [add src (W 1);add base (W 1);sub n (W 1)] mid =
      Ok (rs,out)) in More.
    injection Body as R End. subst last. injection Last as Eq. subst t.
    destruct (advance _ _ Zero Room) as [Next Fits].
    pose proof (IH _ _ _ _ _ _ (eq_trans Next Tier) Fits More) as Later.
    apply (pool_prefix_transitive m mid out base (store m base v Tier)).
    intros a Before. apply Later.
    assert (One : U (poolIndex base) + U (W 1) < 1099511627776).
    { pose proof (AguaLPendingBasisWidth.pred _ Zero). pose proof (U_range (sub n (W 1))).
      rewrite one_unsigned. lia. }
    rewrite (pool_slice_add_unsigned _ _ One),one_unsigned. lia.
Qed.

Local Ltac top m H :=
  destruct (ld64 m (tier0 1) (W 0)) as [base|err] eqn:Read; reduce_body H; [|discriminate];
  let At := fresh "At" in
  pose proof (front_id_ld64 _ _ _ _ Read) as At; change (poolTop m = base) in At;
  subst base; expand H.

Lemma many_prefix k src n m vs t : run P k "spn_ls" [src;n] m = Ok (vs,t) ->
  Upper m -> High m -> PoolPrefixAgree m t (poolTop m).
Proof.
  intros Run Small Hot.
  destruct (@invoke_body _ _ _ _ _ _ _ _ lists_code (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run))
    as (r & last & Body & _ & Last). destruct k as [|k]; [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn1531] in Body. reduce_body Body. top m Body.
  destruct (U (len64 m (tierA 0 (poolTier (poolTop m)))) <? U (poolIndex (poolTop m))) eqn:First;
    reduce_body Body; [discriminate|]. expand Body.
  destruct (U (sub (len64 m (tierA 0 (poolTier (poolTop m)))) (poolIndex (poolTop m))) <? U n)
    eqn:Second; reduce_body Body; [discriminate|].
  apply Z.ltb_ge in First. apply Z.ltb_ge in Second.
  pose proof (fit m (poolTop m) n Small (proj1 Hot) First Second) as Bound.
  assert (Room : U (poolIndex (poolTop m)) + U n < 1099511627776).
  { change (capacity m < 1099511627776) in Small. lia. }
  rewrite invoke_from_run in Body. reduce_body Body.
  destruct (run P k "spn_pool" [src;poolTop m;n] m) as [[ws mid]|err] eqn:Write;
    reduce_body Body; [|discriminate]. expand Body.
  pose proof (copy_prefix _ _ _ _ _ _ _ (proj1 Hot) Room Write) as Copy.
  destruct (bound (W 0) (words mid (tier0 1))); reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. reduce_body Body.
  set (m1 := set64 mid (tier0 1) (W 0) (add (poolTop m) n)) in *.
  destruct (run P k "intern_ls" [poolTop m;n] m1) as [[rs out]|err] eqn:Intern;
    reduce_body Body; [|discriminate].
  destruct (U (W 4294967296) <=? U (hd (W 0) rs)); reduce_body Body; [discriminate|].
  injection Body as R End. subst last. injection Last as Eq. subst t.
  apply (pool_prefix_transitive m mid out (poolTop m) Copy).
  exact (pool_prefix_transitive mid m1 out _ (publish _ _ _)
    (read _ "intern_ls" _ _ _ _ _ eq_refl Intern)).
Qed.
Lemma rom_prefix k a m vs t : run P k "rom_lit" [a] m = Ok (vs,t) ->
  Upper m -> High m -> PoolPrefixAgree m t (poolTop m).
Proof.
  intros Run Small Hot.
  destruct (@invoke_body _ _ _ _ _ _ _ _ rom_code (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run))
    as (r & last & Body & _ & Last). destruct k as [|k]; [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn1454] in Body. reduce_body Body. top m Body.
  destruct (U (len64 m (tierA 0 (poolTier (poolTop m)))) <=? U (poolIndex (poolTop m)));
    reduce_body Body; [discriminate|].
  destruct (X64Words.eqb a (W 0)); reduce_body Body.
  - rewrite invoke_from_run in Body. reduce_body Body.
    destruct (run P k "intern_lit" [poolTop m;W 0] m) as [[rs out]|err] eqn:Intern;
      reduce_body Body; [|discriminate].
    injection Body as R End. subst last. injection Last as Eq. subst t.
    exact (read _ "intern_lit" _ _ _ _ _ eq_refl Intern).
  - expand Body.
    destruct (bound (poolIndex (poolTop m)) (words m (tierA 0 (poolTier (poolTop m))))) eqn:Room;
      reduce_body Body; [|discriminate]. expand Body.
    set (mid := set64 m (tierA 0 (poolTier (poolTop m))) (poolIndex (poolTop m)) a) in *.
    destruct (bound (W 0) (words mid (tier0 1))); reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. reduce_body Body.
    set (m1 := set64 mid (tier0 1) (W 0) (add (poolTop m) (W 1))) in *.
    destruct (run P k "intern_lit" [poolTop m;W 1] m1) as [[rs out]|err] eqn:Intern;
      reduce_body Body; [|discriminate].
    injection Body as R End. subst last. injection Last as Eq. subst t.
    exact (pool_prefix_transitive m m1 out (poolTop m) (single m a _ Hot)
      (read _ "intern_lit" _ _ _ _ _ eq_refl Intern)).
Qed.
Lemma str_prefix k a m vs t : run P k "str_ls1" [a] m = Ok (vs,t) ->
  Upper m -> High m -> PoolPrefixAgree m t (poolTop m).
Proof.
  intros Run Small Hot.
  destruct (@invoke_body _ _ _ _ _ _ _ _ str_code (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run))
    as (r & last & Body & _ & Last). destruct k as [|k]; [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn1549] in Body. reduce_body Body. top m Body.
  rewrite (offset (poolTop m) (proj1 Hot)) in Body.
  destruct (U (len64 m (tierA 0 (poolTier (poolTop m)))) <=? U (poolIndex (poolTop m)));
    reduce_body Body; [discriminate|]. expand Body.
  try rewrite (offset (poolTop m) (proj1 Hot)) in Body.
  destruct (bound (poolIndex (poolTop m)) (words m (tierA 0 (poolTier (poolTop m))))) eqn:Room;
    reduce_body Body; [|discriminate]. expand Body.
  set (mid := set64 m (tierA 0 (poolTier (poolTop m))) (poolIndex (poolTop m)) a) in *.
  destruct (bound (W 0) (words mid (tier0 1))); reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. reduce_body Body.
  set (m1 := set64 mid (tier0 1) (W 0) (add (poolTop m) (W 1))) in *.
  destruct (run P k "intern_ls" [poolTop m;W 1] m1) as [[rs out]|err] eqn:Intern;
    reduce_body Body; [|discriminate].
  injection Body as R End. subst last. injection Last as Eq. subst t.
  exact (pool_prefix_transitive m m1 out (poolTop m) (single m a _ Hot)
    (read _ "intern_ls" _ _ _ _ _ eq_refl Intern)).
Qed.
End AguaLPendingWorkerPoolPrefix.
