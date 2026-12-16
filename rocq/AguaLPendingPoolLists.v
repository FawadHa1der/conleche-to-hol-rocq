(** The two list constructors and the small ROM literal constructor
    write the high pool only. The recursive spn_pool copy is bounded
    by the checks in spn_ls, including the zero-length call. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceState
  AguaLProtectedArray AguaLProtectedControlCell AguaLArenaMemory AguaLArenaWriteRecord
  AguaLArenaSchemaArrays AguaLArenaSlots AguaLArenaPool AguaLArenaPoolAddress
  AguaLArenaPromotionList AguaLFrontIdGet AguaLEnvPromoteCv AguaLPendingBasisWidth
  AguaLPendingScratchPool AguaCheckerSourceProgram AguaCheckerSourcePart045
  AguaCheckerSourcePart047 AguaCheckerSourcePart048.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceState
  AguaLProtectedArray AguaLProtectedControlCell AguaLArenaMemory AguaLArenaWriteRecord
  AguaLArenaSchemaArrays AguaLArenaSlots AguaLArenaPool AguaLArenaPoolAddress
  AguaLArenaPromotionList AguaLFrontIdGet AguaLPendingScratchPool.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPoolLists.
Local Notation P := AguaCheckerSourceProgram.
Definition readers name := existsb (String.eqb name)
  ["intern_lit";"intern_ls";"limbs_eq";"lit_find";"lit_hash";"lit_match";"lit_push";
   "ls_find";"ls_match";"ls_push"].
Lemma checked : arrayProgramSafeb 0 readers P = true /\ controlProgramSafeb (W 0) readers P = true.
Proof. split;vm_compute;reflexivity. Qed.
Lemma rom_code : lookup P "rom_lit" = Some AguaCheckerSourceFn1454.
Proof. reflexivity. Qed.
Lemma str_code : lookup P "str_ls1" = Some AguaCheckerSourceFn1549.
Proof. reflexivity. Qed.
Lemma lists_code : lookup P "spn_ls" = Some AguaCheckerSourceFn1531.
Proof. reflexivity. Qed.
Lemma copy_code : lookup P "spn_pool" = Some AguaCheckerSourceFn1532.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram.
Lemma reader k f args m values t :
  readers f = true -> run P k f args m = Ok (values,t) -> Keeps m t.
Proof.
  intros Safe Run. pose proof (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run) as Call.
  exact (same _ _
    (call_control_preserved _ readers P k _ _ _ _ _ (control_program_closed _ _ _ (proj2 checked)) Safe Call)
    (call_array_preserved _ readers P k _ _ _ _ _ (array_program_closed _ _ _ (proj1 checked)) Safe Call)).
Qed.

Lemma offset top : poolTier top = W 1 ->
  sub top (evalBin BShl (poolTier top) (W 40)) = poolIndex top.
Proof.
  intro Tier. rewrite Tier. apply U_injective. rewrite sub_unsigned,pool_index_unsigned.
  change (U (evalBin BShl (W 1) (W 40))) with 1099511627776.
  apply (f_equal U) in Tier. rewrite pool_tier_unsigned,one_unsigned in Tier.
  pose proof (Z.div_mod (U top) 1099511627776 ltac:(lia)) as Split.
  pose proof (Z.mod_pos_bound (U top) 1099511627776 ltac:(lia)) as Rem.
  rewrite (Z.mod_small (U top - 1099511627776) wordModulus) by (unfold wordModulus;lia). lia.
Qed.
Lemma fit m top n : Upper m -> poolTier top = W 1 ->
  U (poolIndex top) <= U (len64 m (tierA 0 (poolTier top))) ->
  U n <= U (sub (len64 m (tierA 0 (poolTier top))) (poolIndex top)) ->
  U (poolIndex top) + U n <= capacity m.
Proof.
  intros Small Tier Lo Hi. rewrite Tier in Lo,Hi.
  assert (Len : U (len64 m (tierA 0 (W 1))) = capacity m).
  { unfold len64. rewrite U_W. apply Z.mod_small.
    change (0 <= capacity m < wordModulus).
    change (capacity m < 1099511627776) in Small.
    split; [unfold capacity;lia|unfold wordModulus;lia]. }
  rewrite Len in Lo. rewrite sub_unsigned,Len in Hi.
  change (capacity m < 1099511627776) in Small.
  rewrite Z.mod_small in Hi by (pose proof (pool_index_bound top); unfold wordModulus;lia).
  lia.
Qed.
Lemma advance base n : X64Words.eqb n (W 0) = false ->
  U (poolIndex base) + U n < 1099511627776 ->
  poolTier (add base (W 1)) = poolTier base /\
  U (poolIndex (add base (W 1))) + U (sub n (W 1)) < 1099511627776.
Proof.
  intros Nonzero Room. pose proof (AguaLPendingBasisWidth.pred _ Nonzero) as Pred.
  pose proof (U_range (sub n (W 1))) as Bound.
  assert (One : U (poolIndex base) + U (W 1) < 1099511627776) by (rewrite one_unsigned;lia).
  split; [exact (pool_slice_tier _ _ One)|].
  rewrite (pool_slice_index _ _ One),Pred,add_unsigned,one_unsigned.
  rewrite Z.mod_small by (pose proof (pool_index_bound base);unfold wordModulus;lia). lia.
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
Lemma copy k src base n m vs t :
  poolTier base = W 1 -> U (poolIndex base) + U n < 1099511627776 ->
  run P k "spn_pool" [src;base;n] m = Ok (vs,t) ->
  poolTop t = poolTop m /\ words t (tier0 0) = words m (tier0 0).
Proof.
  revert src base n m vs t. induction k as [|k IH]; intros src base n m vs t Tier Room Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ copy_code (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run))
      as (r & last & Body & _ & Last); [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn1532] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Zero; reduce_body Body.
  - injection Body as R End. subst last. injection Last as Eq. subst t. split; reflexivity.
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
    destruct (IH _ _ _ _ _ _ (eq_trans Next Tier) Fits More) as [Top Array].
    rewrite Top,Array. unfold mid. rewrite Tier. split.
    + unfold poolTop. apply read_word_set64_other. discriminate.
    + apply words_set64_other. change (tier0 0 <> Tiered 0 true). discriminate.
Qed.

Local Ltac top m H :=
  destruct (ld64 m (tier0 1) (W 0)) as [base|err] eqn:Read; reduce_body H; [|discriminate];
  let At := fresh "At" in
  pose proof (front_id_ld64 _ _ _ _ Read) as At; change (poolTop m = base) in At;
  subst base; expand H.

Lemma many k src n m vs t : run P k "spn_ls" [src;n] m = Ok (vs,t) -> Keeps m t.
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
  destruct (copy _ _ _ _ _ _ _ (proj1 Hot) Room Write) as [Top Array].
  destruct (bound (W 0) (words mid (tier0 1))); reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. reduce_body Body.
  set (m1 := set64 mid (tier0 1) (W 0) (add (poolTop m) n)) in *.
  destruct (run P k "intern_ls" [poolTop m;n] m1) as [[rs out]|err] eqn:Intern;
    reduce_body Body; [|discriminate].
  destruct (U (W 4294967296) <=? U (hd (W 0) rs)); reduce_body Body; [discriminate|].
  injection Body as R End. subst last. injection Last as Eq. subst t.
  assert (SmallMid : Upper mid) by
    (exact (size _ _ _ _ _ _ (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Write) Small)).
  assert (Cap : capacity mid = capacity m) by
    (exact (capacity_call _ _ _ _ _ _ (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Write))).
  assert (HotMid : High mid) by (unfold High;rewrite Top,Cap;exact Hot).
  assert (Fits : U (poolIndex (poolTop mid)) + U n <= capacity mid) by (now rewrite Top,Cap).
  pose proof (commit mid n Fits SmallMid HotMid) as More. rewrite Top in More.
  destruct More as [Small1 [Hot1 Old]].
  destruct (reader _ "intern_ls" _ _ _ _ eq_refl Intern Small1 Hot1) as [A [B C]].
  exact (conj A (conj B (eq_trans C (eq_trans Old Array)))).
Qed.
Lemma rom k a m vs t : run P k "rom_lit" [a] m = Ok (vs,t) -> Keeps m t.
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
    exact (reader _ "intern_lit" _ _ _ _ eq_refl Intern Small Hot).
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
    exact (chain m m1 out (single m _ a Hot Room eq_refl)
      (reader _ "intern_lit" _ _ _ _ eq_refl Intern) Small Hot).
Qed.
Lemma str k a m vs t : run P k "str_ls1" [a] m = Ok (vs,t) -> Keeps m t.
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
  exact (chain m m1 out (single m _ a Hot Room eq_refl)
    (reader _ "intern_ls" _ _ _ _ eq_refl Intern) Small Hot).
Qed.
End AguaLPendingPoolLists.
Print Assumptions AguaLPendingPoolLists.copy AguaLPendingPoolLists.many
  AguaLPendingPoolLists.rom AguaLPendingPoolLists.str.
