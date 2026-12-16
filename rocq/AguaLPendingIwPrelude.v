(** When flattening constructors, num_ctors_of and the later copy
    loop see exactly the same row widths. The prior member allocation
    therefore suffices to prove the destination never wraps. No global
    size bound on array 200 is assumed here. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLPendingIwDrivers AguaLPendingIwWrites AguaLPendingIwShape
   AguaLPendingIwMembers AguaLPendingIndBranch AguaLPendingBlockPairing
   AguaLFrontIdGet AguaCheckerSourcePart002.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLPendingIwPrefix AguaLPendingIwDrivers AguaLPendingIwShape AguaLPendingIwMembers
  AguaLPendingIndBranch AguaLPendingBlockPairing AguaLFrontIdGet.
Module AguaLPendingIwPrelude.

Lemma block_shape_ctors_copy_code :
  lookup AguaCheckerSourceProgram "block_shape_ctors_copy" = Some AguaCheckerSourceFn0095.
Proof. reflexivity. Qed.

Lemma block_shape_all_ctors_go_code :
  lookup AguaCheckerSourceProgram "block_shape_all_ctors_go" = Some AguaCheckerSourceFn0093.
Proof. reflexivity. Qed.

Lemma block_shape_all_ctors_code :
  lookup AguaCheckerSourceProgram "block_shape_all_ctors" = Some AguaCheckerSourceFn0092.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Lemma positive widths : 0 <= total widths.
Proof.
  induction widths as [|w rest IH]; cbn [total]; [lia|].
  pose proof (U_range w). lia.
Qed.

Lemma one fuel m ptr dest i before vs t :
  run AguaCheckerSourceProgram fuel "block_shape_ctors_copy" [ptr;dest;i] before = Ok (vs,t) ->
  Grows m before ->
  U ptr < top m -> U (add (cell m ptr) (W 3)) < top m ->
  top m <= U (add dest i) ->
  U (add dest i) + U (cell m (add (cell m ptr) (W 3))) < wordModulus ->
  Grows m t /\ hd (W 0) vs = cell m (add (cell m ptr) (W 3)).
Proof.
  intros Run Grow Here Field Start Room.
  destruct (@invoke_body _ _ _ _ _ _ _ _ block_shape_ctors_copy_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0095 body] in Body. reduce_body Body.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [row|err] eqn:Read; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [src|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [count|err] eqn:Count; reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "iw_copy" ?ps ?heap0] =>
      destruct (run prog fk "iw_copy" ps heap0) as [[out after]|err] eqn:Copy;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst sig last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t. rewrite Result. cbn [retVal hd tl].
  assert (Value : cell m (add (cell m ptr) (W 3)) = count).
  { rewrite <- (proj2 Grow _ Field), <- (proj2 Grow _ Here). unfold cell.
    rewrite (front_id_ld64 _ _ _ _ Read). exact (front_id_ld64 _ _ _ _ Count). }
  rewrite Value in Room |- *. split; [|reflexivity].
  exact (join _ _ _ _ Grow (AguaLPendingIwWrites.copied _ _ _ (top m) _ _ _ _ _ _
    AguaLPendingIwWrites.iw_loop Copy (proj1 Grow) Start Room)).
Qed.

Lemma collect m ptr n widths :
  Old m ptr n widths ->
  forall fuel dest i before vs t,
    run AguaCheckerSourceProgram fuel "block_shape_all_ctors_go"
      [ptr;n;dest;i] before = Ok (vs,t) ->
    Grows m before -> top m <= U (add dest i) ->
    U (add dest i) + total widths < wordModulus -> Grows m t.
Proof.
  intro Rows. induction Rows as [ptr n Zero|ptr n widths Nonzero Here Row Tail IH];
    intros fuel dest i before vs t Run Grow Start Room;
    destruct (@invoke_body _ _ _ _ _ _ _ _ block_shape_all_ctors_go_code (from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & _ & Final);
    destruct fuel as [|k]; try (rewrite exec_zero in Body; discriminate).
  all: rewrite exec_unroll in Body; cbn [AguaCheckerSourceFn0093 body] in Body; reduce_body Body.
  - rewrite Zero in Body. reduce_body Body. injection Body as Signal Last. subst last.
    apply (f_equal heap) in Final. cbn [heap] in Final. subst t. exact Grow.
  - rewrite Nonzero in Body. reduce_body Body.
    rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
    match type of Body with
    | context [run ?prog ?fk "block_shape_ctors_copy" ?ps ?heap0] =>
        destruct (run prog fk "block_shape_ctors_copy" ps heap0) as [[copied next]|err] eqn:First;
          reduce_body Body; [|discriminate]
    end.
    rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
    match type of Body with
    | context [run ?prog ?fk "block_shape_all_ctors_go" ?ps ?heap0] =>
        destruct (run prog fk "block_shape_all_ctors_go" ps heap0) as [[out after]|err] eqn:MoreRows;
          reduce_body Body; [|discriminate]
    end.
    injection Body as Signal Last. subst last.
    apply (f_equal heap) in Final. cbn [heap setLoc] in Final. subst t.
    cbn [total] in Room. pose proof (positive widths).
    destruct (one _ _ _ _ _ _ _ _ First Grow Here Row Start ltac:(lia)) as [Next Width].
    pose proof (U_range (add dest i)).
    pose proof (U_range (cell m (add (cell m ptr) (W 3)))).
    assert (Inc : U (add dest (add i (hd (W 0) copied))) =
       U (add dest i) + U (cell m (add (cell m ptr) (W 3)))).
    { rewrite <- add_assoc, Width, (add_unsigned (add dest i)), Z.mod_small by lia.
      reflexivity. }
    exact (IH _ _ _ _ _ _ MoreRows Next ltac:(lia) ltac:(lia)).
Qed.

Theorem flatten fuel shape m vs t :
  run AguaCheckerSourceProgram fuel "block_shape_all_ctors" [shape] m = Ok (vs,t) ->
  Present m shape -> Grows m t.
Proof.
  intros Run [widths Rows].
  destruct (@invoke_body _ _ _ _ _ _ _ _ block_shape_all_ctors_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0092 body] in Body. reduce_body Body.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [ptr|err] eqn:Read; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [n|err] eqn:Count; reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "num_ctors_of" ?ps ?heap0] =>
      destruct (run prog fk "num_ctors_of" ps heap0) as [[num first]|err] eqn:Sum;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "iw_alloc" ?ps ?heap0] =>
      destruct (run prog fk "iw_alloc" ps heap0) as [[dest mid]|err] eqn:Alloc;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "block_shape_all_ctors_go" ?ps ?heap0] =>
      destruct (run prog fk "block_shape_all_ctors_go" ps heap0) as [[out after]|err] eqn:Fill;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t.
  unfold cell in Rows. rewrite (front_id_ld64 _ _ _ _ Read), (front_id_ld64 _ _ _ _ Count) in Rows.
  destruct (AguaLPendingBlockPairing.members _ _ _ _ _ _ Sum) as [Before [others [Typed Value]]].
  subst first. pose proof (widths_unique _ _ _ _ _ Rows Typed) as Same. subst others.
  destruct (allocated _ _ _ _ _ Alloc) as (Grow & Base & Safe & Bump).
  rewrite Value in Safe.
  eapply (collect _ _ _ _ Rows _ _ _ _ _ _ Fill Grow); rewrite add_zero; lia.
Qed.

Definition Steps k shape m m7 :=
  exists caps m1 names m2 members m3 first m4 second m5 flush m6 raw,
    run AguaCheckerSourceProgram k "block_shape_all_ctors" [shape] m = Ok (caps,m1) /\
    run AguaCheckerSourceProgram k "block_caps_ctor_names" [hd (W 0) caps;hd (W 0) (tl caps)]
      m1 = Ok (names,m2) /\
    run AguaCheckerSourceProgram k "block_shape_member_names" [shape] m2 = Ok (members,m3) /\
    run AguaCheckerSourceProgram k "sl_nodup" [hd (W 0) names;hd (W 0) (tl names)]
      m3 = Ok (first,m4) /\
    run AguaCheckerSourceProgram k "sl_nodup" [hd (W 0) members;hd (W 0) (tl members)]
      m4 = Ok (second,m5) /\
    run AguaCheckerSourceProgram k "flush_caches" [] m5 = Ok (flush,m6) /\
    run AguaCheckerSourceProgram k "block_raw_rec" [shape] m6 = Ok (raw,m7).

Theorem steps k shape m m7 :
  Present m shape -> Steps k shape m m7 -> Grows m m7.
Proof.
  intros Rows (caps & m1 & names & m2 & members & m3 & first & m4 & second & m5 &
    flush & m6 & raw & Caps & Names & Members & First & Second & Flush & Raw).
  exact (chain _ _ _ (flatten _ _ _ _ _ Caps Rows)
    (chain _ _ _ (checked_call "block_caps_ctor_names" _ _ _ _ _ Names eq_refl)
    (chain _ _ _ (checked_call "block_shape_member_names" _ _ _ _ _ Members eq_refl)
    (chain _ _ _ (checked_call "sl_nodup" _ _ _ _ _ First eq_refl)
    (chain _ _ _ (checked_call "sl_nodup" _ _ _ _ _ Second eq_refl)
    (chain _ _ _ (checked_call "flush_caches" _ _ _ _ _ Flush eq_refl)
                 (checked_call "block_raw_rec" _ _ _ _ _ Raw eq_refl))))))).
Qed.

Theorem present fuel src n p before shape m k m7 :
  Reached fuel src n p before shape m -> Steps k shape m m7 -> Present m7 shape.
Proof.
  intros Path Runs. destruct (at_site _ _ _ _ _ _ _ Path) as [Bound Rows].
  exact (present_keep _ _ _ Bound (steps _ _ _ _ Rows Runs) Rows).
Qed.

End AguaLPendingIwPrelude.
Print Assumptions AguaLPendingIwPrelude.one AguaLPendingIwPrelude.collect
   AguaLPendingIwPrelude.flatten AguaLPendingIwPrelude.steps
   AguaLPendingIwPrelude.present.
