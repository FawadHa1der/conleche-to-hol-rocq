(** A list copy, a one-word list or a literal reserves data at the
    old cursor, commits its exact endpoint, then interns. Handle the
    zero-literal fast path separately. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceState
  AguaLProtectedArray AguaLProtectedControlCell AguaLArenaMemory AguaLArenaWriteRecord
  AguaLArenaSchemaArrays AguaLArenaSlots AguaLArenaPool AguaLArenaPoolAddress
  AguaLArenaPromotionList AguaLFrontIdGet AguaLEnvPromoteCv AguaLPendingBasisWidth
  AguaLPendingScratchPool AguaCheckerSourceProgram AguaLPendingPoolLists AguaLArenaPoolPrefix AguaCheckerSourcePart045
  AguaCheckerSourcePart047 AguaCheckerSourcePart048 AguaLArenaSchemas AguaLPendingHighRows AguaLPendingHighFrame
  AguaLPendingHighIntern AguaLPendingWorkerPoolPayload AguaLPendingPoolSites.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceState
  AguaLProtectedArray AguaLProtectedControlCell AguaLArenaMemory AguaLArenaWriteRecord
  AguaLArenaSchemaArrays AguaLArenaSlots AguaLArenaPool AguaLArenaPoolAddress
  AguaLArenaPromotionList AguaLFrontIdGet AguaLPendingScratchPool AguaLArenaPoolPrefix.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingHighShort.
Local Notation P := AguaCheckerSourceProgram.
Module L := AguaLPendingPoolLists.
Import AguaLPendingPoolLists AguaLArenaSchemas AguaLPendingHighRows.

Module F := AguaLPendingHighFrame.
Module I := AguaLPendingHighIntern.
Module H := AguaLPendingWorkerPoolPayload.
Module Sites := AguaLPendingPoolSites.
Local Opaque AguaCheckerSourceProgram.

Lemma allocated c k n m mid vs t :
  Family c ->
  Rows m mid ->
  bound (W 0) (words mid (tier0 1)) = true ->
  U (poolIndex (poolTop m)) + U n < 1099511627776 ->
  run P k (I.J.intern c) [poolTop m;n]
    (set64 mid (tier0 1) (W 0) (add (poolTop m) n)) = Ok (vs,t) ->
  H.Bounded m -> H.Bounded t.
Proof.
  intros Kind Frame Slot Room Run Before.
  pose proof (F.cursor mid (add (poolTop m) n) Slot) as New.
  pose proof (pool_slice_add_unsigned _ _ Room) as Fits.
  refine (I.run_pair c k _ _ _ _ _ Kind Run _ _).
  - intros Nonempty. rewrite New,Fits. apply Z.le_refl.
  - refine (carry _ _ (F.chain _ _ _ Frame (F.publish _ _)) _ Before).
    rewrite New,Fits. pose proof (U_range n). lia.
Qed.

Local Lemma high_tier : tierA 0 (W 1) = Tiered 0 true.
Proof. reflexivity. Qed.
Local Lemma next_fits (i cap : Z) : i < cap -> cap < 1099511627776 ->
  i + U (W 1) < 1099511627776.
Proof. rewrite one_unsigned. lia. Qed.
Local Opaque W U.
Lemma single c k m a vs t :
  Family c -> Upper m -> High m ->
  bound (poolIndex (poolTop m)) (words m (tierA 0 (poolTier (poolTop m)))) = true ->
  bound (W 0) (words (poolStore m (poolTop m) a) (tier0 1)) = true ->
  run P k (I.J.intern c) [poolTop m;W 1]
    (set64 (poolStore m (poolTop m) a) (tier0 1) (W 0) (add (poolTop m) (W 1))) = Ok (vs,t) ->
  H.Bounded m -> H.Bounded t.
Proof.
  intros Kind Small Hot Room Slot Run.
  refine (allocated c k (W 1) m _ vs t Kind (F.pool m (poolTop m) a) Slot _ Run).
  rewrite (proj1 Hot),high_tier in Room. unfold bound in Room. apply Z.ltb_lt in Room.
  change (U (poolIndex (poolTop m)) < capacity m) in Room.
  exact (next_fits _ _ Room Small).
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
Local Ltac top m H :=
  destruct (ld64 m (tier0 1) (W 0)) as [base|err] eqn:Read; reduce_body H; [|discriminate];
  let At := fresh "At" in
  pose proof (front_id_ld64 _ _ _ _ Read) as At; change (poolTop m = base) in At;
  subst base; expand H.

Lemma many k src n m vs t : run P k "spn_ls" [src;n] m = Ok (vs,t) ->
  Upper m -> High m -> H.Bounded m -> H.Bounded t.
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
  pose proof (F.returned _ "spn_pool" _ _ _ _ eq_refl Write) as Copy.
  destruct (bound (W 0) (words mid (tier0 1))) eqn:Slot; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. reduce_body Body.
  set (m1 := set64 mid (tier0 1) (W 0) (add (poolTop m) n)) in *.
  destruct (run P k "intern_ls" [poolTop m;n] m1) as [[rs out]|err] eqn:Intern;
    reduce_body Body; [|discriminate].
  destruct (U (W 4294967296) <=? U (hd (W 0) rs)); reduce_body Body; [discriminate|].
  injection Body as R End. subst last. injection Last as Eq. subst t.
  exact (allocated CLevels k n m mid rs out (or_introl eq_refl) Copy Slot Room Intern).
Qed.
Lemma rom k a m vs t : run P k "rom_lit" [a] m = Ok (vs,t) ->
  Upper m -> High m -> H.Bounded m -> H.Bounded t.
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
    refine (I.run_pair CLit k (poolTop m) (W 0) m rs out (or_intror eq_refl) Intern _).
    intro Positive. rewrite zero_unsigned in Positive. lia.
  - expand Body.
    destruct (bound (poolIndex (poolTop m)) (words m (tierA 0 (poolTier (poolTop m))))) eqn:Room;
      reduce_body Body; [|discriminate]. expand Body.
    set (mid := set64 m (tierA 0 (poolTier (poolTop m))) (poolIndex (poolTop m)) a) in *.
    destruct (bound (W 0) (words mid (tier0 1))) eqn:Slot; reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. reduce_body Body.
    set (m1 := set64 mid (tier0 1) (W 0) (add (poolTop m) (W 1))) in *.
    destruct (run P k "intern_lit" [poolTop m;W 1] m1) as [[rs out]|err] eqn:Intern;
      reduce_body Body; [|discriminate].
    injection Body as R End. subst last. injection Last as Eq. subst t.
    exact (single CLit k m a rs out (or_intror eq_refl) Small Hot Room Slot Intern).
Qed.
Lemma str k a m vs t : run P k "str_ls1" [a] m = Ok (vs,t) ->
  Upper m -> High m -> H.Bounded m -> H.Bounded t.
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
  destruct (bound (W 0) (words mid (tier0 1))) eqn:Slot; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. reduce_body Body.
  set (m1 := set64 mid (tier0 1) (W 0) (add (poolTop m) (W 1))) in *.
  destruct (run P k "intern_ls" [poolTop m;W 1] m1) as [[rs out]|err] eqn:Intern;
    reduce_body Body; [|discriminate].
  injection Body as R End. subst last. injection Last as Eq. subst t.
  exact (single CLevels k m a rs out (or_introl eq_refl) Small Hot Room Slot Intern).
Qed.
Theorem effect k f values m replies t :
  H.short f -> List.length values = Sites.arity f ->
  run P k f values m = Ok (replies,t) ->
  Upper m -> High m -> H.Bounded m -> H.Bounded t.
Proof.
  intros [Eq|[Eq|Eq]] Len Run; subst f.
  - change (List.length values = 1%nat) in Len.
    destruct values as [|a [|b bs]]; try discriminate Len.
    exact (rom _ _ _ _ _ Run).
  - change (List.length values = 1%nat) in Len.
    destruct values as [|a [|b bs]]; try discriminate Len.
    exact (str _ _ _ _ _ Run).
  - change (List.length values = 2%nat) in Len.
    destruct values as [|a [|b [|c cs]]]; try discriminate Len.
    exact (many _ _ _ _ _ _ Run).
Qed.
End AguaLPendingHighShort.
