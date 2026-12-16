(** A positive raw split partitions the input rows exactly. The
    recursive former branch must read the constructor and recursor
    fields after sl_cons. Its actual allocation preserves those fields. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaCheckerSourceProgram
  AguaLPendingEnvPush AguaLPendingBasisWidth
  AguaCheckerSourcePart003 AguaLPendingBlockLengths AguaLPendingBlockRecord AguaLFrontIdGet.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPromotionList
  AguaLEnvPromoteCv.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingBlockSplit.

Lemma block_split_recs_code :
  lookup AguaCheckerSourceProgram "block_split_recs" = Some AguaCheckerSourceFn0121.
Proof. reflexivity. Qed.
Lemma block_split_ctors_code :
  lookup AguaCheckerSourceProgram "block_split_ctors" = Some AguaCheckerSourceFn0120.
Proof. reflexivity. Qed.
Lemma block_split_code :
  lookup AguaCheckerSourceProgram "block_split" = Some AguaCheckerSourceFn0119.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Import AguaLPendingBlockRecord AguaLFrontIdGet.

Theorem recs fuel ptr n m values t :
  run AguaCheckerSourceProgram fuel "block_split_recs" [ptr;n] m = Ok (values,t) ->
  X64Words.eqb (hd (W 0) values) (W 0) = false ->
  U (hd (W 0) (tl (tl values))) = U n.
Proof.
  revert ptr n m values t.
  induction fuel as [|k IH]; intros ptr n m values t Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ block_split_recs_code (from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & Result & _); [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0121 body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty; reduce_body Body.
  { injection Body as Signal Final. subst sig. rewrite Result. intro OK.
    apply X64Words.eqb_spec in Empty. subst n. reflexivity. }
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [row|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [tag|err];
      reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb tag (W 5)); reduce_body Body.
  2: { injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd].
    rewrite X64Words.eqb_refl. discriminate. }
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "block_split_recs" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "block_split_recs" zzArgs zzHeap) as [[rest mrest]|err] eqn:Tail;
        reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb (hd (W 0) rest) (W 0)) eqn:Found; reduce_body Body.
  { injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd].
    rewrite X64Words.eqb_refl. discriminate. }
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [x5|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [x6|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [x7|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [x8|err];
      reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "rec5" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "rec5" zzArgs zzHeap) as [[item mitem]|err];
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "sl_cons" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "sl_cons" zzArgs zzHeap) as [[out mout]|err] eqn:Cons;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
  intro OK.
  rewrite (AguaLPendingBlockLengths.cons _ _ _ _ _ _ _ Cons), (IH _ _ _ _ _ Tail Found),
    (AguaLPendingBasisWidth.pred n Empty). lia.
Qed.

Theorem ctors fuel ptr n m values t :
  run AguaCheckerSourceProgram fuel "block_split_ctors" [ptr;n] m = Ok (values,t) ->
  X64Words.eqb (hd (W 0) values) (W 0) = false ->
  U (hd (W 0) (tl (tl values))) + U (hd (W 0) (tl (tl (tl (tl values))))) = U n.
Proof.
  revert ptr n m values t.
  induction fuel as [|k IH]; intros ptr n m values t Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ block_split_ctors_code (from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & Result & _); [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0120 body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty; reduce_body Body.
  { injection Body as Signal Final. subst sig. rewrite Result. intro OK.
    apply X64Words.eqb_spec in Empty. subst n. cbn [retVal hd tl].
    assert (Zero : U (W 0) = 0) by (rewrite U_W; reflexivity). lia. }
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [row|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [tag|err];
      reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb tag (W 4)); reduce_body Body.
  2: {
    rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
    match type of Body with
    | context [run ?zzProg ?zzFuel "block_split_recs" ?zzArgs ?zzHeap] =>
        destruct (run zzProg zzFuel "block_split_recs" zzArgs zzHeap) as [[suffix msuffix]|err] eqn:Suffix;
          reduce_body Body; [|discriminate]
    end.
    destruct (X64Words.eqb (hd (W 0) suffix) (W 0)) eqn:Found; reduce_body Body.
    { injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd].
      rewrite X64Words.eqb_refl. discriminate. }
    injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
    intro OK. rewrite (recs _ _ _ _ _ _ Suffix Found).
    assert (Zero : U (W 0) = 0) by (rewrite U_W; reflexivity). lia. }
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "block_split_ctors" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "block_split_ctors" zzArgs zzHeap) as [[rest mrest]|err] eqn:Tail;
        reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb (hd (W 0) rest) (W 0)) eqn:Found; reduce_body Body.
  { injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd].
    rewrite X64Words.eqb_refl. discriminate. }
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [x5|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [x6|err];
      reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "rec3" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "rec3" zzArgs zzHeap) as [[item mitem]|err];
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "sl_cons" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "sl_cons" zzArgs zzHeap) as [[out mout]|err] eqn:Cons;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd tl].
  intro OK. pose proof (IH _ _ _ _ _ Tail Found) as Sum.
  rewrite (AguaLPendingBlockLengths.cons _ _ _ _ _ _ _ Cons).
  rewrite (AguaLPendingBasisWidth.pred n Empty) in Sum. lia.
Qed.

Definition Split m p n :=
  U p + 6 <= top m /\ U p + 6 < wordModulus /\
  U (cell m (add p (W 1))) + U (cell m (add p (W 3))) + U (cell m (add p (W 5))) = U n.

Lemma record k a na b nb c nc m vs t n :
  run AguaCheckerSourceProgram k "rec6" [a;na;b;nb;c;nc] m = Ok (vs,t) ->
  U na + U nb + U nc = U n -> Split t (hd (W 0) vs) n.
Proof.
  intros Make Width.
  destruct (split_record _ _ _ _ _ _ _ _ _ _ Make) as (Old & Safe & A & B & C).
  split; [exact Old|]. split; [exact Safe|]. rewrite A, B, C. exact Width.
Qed.

Lemma transfer k x xs n m vs t p off w :
  run AguaCheckerSourceProgram k "sl_cons" [x;xs;n] m = Ok (vs,t) ->
  U p + 6 <= top m -> U p + 6 < wordModulus -> 0 <= off < 6 ->
  ld64 t (tier0 200) (add p (W off)) = Ok w -> cell m (add p (W off)) = w.
Proof.
  intros Run Old Safe Index Load.
  rewrite <- (extend _ _ _ _ _ _ _ Run (add p (W off))) by (rewrite offset by lia; lia).
  exact (front_id_ld64 _ _ _ _ Load).
Qed.

Theorem split_rows fuel ptr n m values t :
  run AguaCheckerSourceProgram fuel "block_split" [ptr;n] m = Ok (values,t) ->
  X64Words.eqb (hd (W 0) values) (W 0) = false ->
  Split t (hd (W 0) (tl values)) n.
Proof.
  revert ptr n m values t.
  induction fuel as [|k IH]; intros ptr n m values t Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ block_split_code (from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & Result & StateEq); [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0119 body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty; reduce_body Body.
  {
    rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
    match type of Body with
    | context [run ?zzProg ?zzFuel "rec6" ?zzArgs ?zzHeap] =>
        destruct (run zzProg zzFuel "rec6" zzArgs zzHeap) as [[out mout]|err] eqn:Make;
          reduce_body Body; [|discriminate]
    end.
    injection Body as Signal Final. subst sig last.
    apply (f_equal heap) in StateEq. cbn [heap setLoc setHeap] in StateEq.
    subst t. rewrite Result. cbn [retVal hd tl].
    intro OK. apply X64Words.eqb_spec in Empty. subst n.
    apply (record _ _ _ _ _ _ _ _ _ _ _ Make).
    assert (Zero : U (W 0) = 0) by (rewrite U_W; reflexivity). lia. }
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [row|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [tag|err];
      reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb tag (W 3)); reduce_body Body.
  2: {
    rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
    match type of Body with
    | context [run ?zzProg ?zzFuel "block_split_ctors" ?zzArgs ?zzHeap] =>
        destruct (run zzProg zzFuel "block_split_ctors" zzArgs zzHeap) as [[suffix msuffix]|err] eqn:Suffix;
          reduce_body Body; [|discriminate]
    end.
    destruct (X64Words.eqb (hd (W 0) suffix) (W 0)) eqn:Found; reduce_body Body.
    { injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd].
      rewrite X64Words.eqb_refl. discriminate. }
    rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
    match type of Body with
    | context [run ?zzProg ?zzFuel "rec6" ?zzArgs ?zzHeap] =>
        destruct (run zzProg zzFuel "rec6" zzArgs zzHeap) as [[out mout]|err] eqn:Make;
          reduce_body Body; [|discriminate]
    end.
    injection Body as Signal Final. subst sig last.
    apply (f_equal heap) in StateEq. cbn [heap setLoc setHeap] in StateEq.
    subst t. rewrite Result. cbn [retVal hd tl].
    intro OK. apply (record _ _ _ _ _ _ _ _ _ _ _ Make).
    pose proof (ctors _ _ _ _ _ _ Suffix Found).
    assert (Zero : U (W 0) = 0) by (rewrite U_W; reflexivity). lia. }
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "block_split" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "block_split" zzArgs zzHeap) as [[rest next]|err] eqn:Tail;
        reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb (hd (W 0) rest) (W 0)) eqn:Found; reduce_body Body.
  { injection Body as Signal Final. subst sig. rewrite Result. cbn [retVal hd].
    rewrite X64Words.eqb_refl. discriminate. }
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [a|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [na|err] eqn:NA;
      reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "sl_cons" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "sl_cons" zzArgs zzHeap) as [[forms current]|err] eqn:Cons;
        reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [b|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [nb|err] eqn:NB;
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [c|err];
      reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?zzHeap ?zzTier ?zzIdx] => destruct (ld64 zzHeap zzTier zzIdx) as [nc|err] eqn:NC;
      reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?zzProg ?zzFuel "rec6" ?zzArgs ?zzHeap] =>
      destruct (run zzProg zzFuel "rec6" zzArgs zzHeap) as [[out mout]|err] eqn:Make;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Final. subst sig last.
  apply (f_equal heap) in StateEq. cbn [heap setLoc setHeap] in StateEq.
  subst t. rewrite Result. cbn [retVal hd tl].
  intro OK. apply (record _ _ _ _ _ _ _ _ _ _ _ Make).
  destruct (IH _ _ _ _ _ Tail Found) as (Old & Safe & Sum).
  assert (B : cell next (add (hd (W 0) (tl rest)) (W 3)) = nb).
  { eapply (transfer _ _ _ _ _ _ _ _ _ _ Cons Old Safe); [lia|exact NB]. }
  assert (C : cell next (add (hd (W 0) (tl rest)) (W 5)) = nc).
  { eapply (transfer _ _ _ _ _ _ _ _ _ _ Cons Old Safe); [lia|exact NC]. }
  unfold cell in Sum, B, C.
  rewrite (front_id_ld64 _ _ _ _ NA), B, C, (AguaLPendingBasisWidth.pred n Empty) in Sum.
  rewrite (AguaLPendingBlockLengths.cons _ _ _ _ _ _ _ Cons). lia.
Qed.

End AguaLPendingBlockSplit.
Print Assumptions AguaLPendingBlockSplit.recs
  AguaLPendingBlockSplit.ctors
  AguaLPendingBlockSplit.record
  AguaLPendingBlockSplit.transfer
  AguaLPendingBlockSplit.split_rows.
