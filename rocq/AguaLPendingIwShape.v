(** A nonempty block comes from the nine-word constructor in both
    branches of block_shape_seal. Track the returned address through
    every intervening caller, including all early rejection branches. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLPendingIwMembers AguaLPendingIwPackedShape
  AguaLPendingIwMemberCopy AguaLPendingIwDrivers AguaLPendingIndBranch AguaLPendingIwWrites AguaCheckerSourcePart002
   AguaCheckerSourcePart003.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLPendingIwPrefix AguaLPendingIwMembers AguaLPendingIwDrivers AguaLPendingIndBranch.
Module AguaLPendingIwShape.

Lemma block_shape_seal_code :
  lookup AguaCheckerSourceProgram "block_shape_seal" = Some AguaCheckerSourceFn0116.
Proof. reflexivity. Qed.

Lemma block_shape_fin_code :
  lookup AguaCheckerSourceProgram "block_shape_fin" = Some AguaCheckerSourceFn0097.
Proof. reflexivity. Qed.

Lemma block_shape_tail_code :
  lookup AguaCheckerSourceProgram "block_shape_tail" = Some AguaCheckerSourceFn0117.
Proof. reflexivity. Qed.

Lemma block_shape_build_code :
  lookup AguaCheckerSourceProgram "block_shape_build" = Some AguaCheckerSourceFn0094.
Proof. reflexivity. Qed.

Lemma block_shape_code :
  lookup AguaCheckerSourceProgram "block_shape" = Some AguaCheckerSourceFn0091.
Proof. reflexivity. Qed.

Lemma block_parts_code :
  lookup AguaCheckerSourceProgram "block_parts" = Some AguaCheckerSourceFn0078.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Definition Origin values m :=
  X64Words.eqb (hd (W 0) values) (W 0) = false ->
  U (hd (W 0) (tl values)) + 9 <= top m /\ Present m (hd (W 0) (tl values)).

Local Ltac rejected H r values :=
  injection H as Signal Last; subst r; rewrite values; unfold Origin; cbn [retVal hd];
  rewrite X64Words.eqb_refl; discriminate.

Lemma seal fuel ptr n a b c d e f g m vs t widths :
  run AguaCheckerSourceProgram fuel "block_shape_seal" [ptr;n;a;b;c;d;e;f;g] m = Ok (vs,t) ->
  Old m ptr n widths -> Origin vs t.
Proof.
  intros Run Rows.
  destruct (@invoke_body _ _ _ _ _ _ _ _ block_shape_seal_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0116 body] in Body. reduce_body Body.
  match type of Body with
  | context [X64Words.eqb ?x (W 0)] => destruct (X64Words.eqb x (W 0)); reduce_body Body
  end.
  1: {
    rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
    match type of Body with
    | context [run ?prog ?fk "intern_nanon" ?ps ?heap0] =>
        destruct (run prog fk "intern_nanon" ps heap0) as [[anon first]|err] eqn:Anon;
          reduce_body Body; [|discriminate]
    end.
    rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
    match type of Body with
    | context [run ?prog ?fk "block_shape_pack" ?ps ?heap0] =>
        destruct (run prog fk "block_shape_pack" ps heap0) as [[recordData after]|err] eqn:Build;
          reduce_body Body; [|discriminate]
    end.
    injection Body as Signal Last. subst sig last.
    apply (f_equal heap) in Final. cbn [heap setLoc] in Final. subst t. rewrite Result.
    intro Good.
    exact (AguaLPendingIwPackedShape.pack _ _ _ _ _ _ _ _ _ _ _ _ _ _ Build
      (keep _ _ _ _ _ (quiet_run "intern_nanon" _ _ _ _ _ eq_refl Anon) Rows)). }
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "block_shape_pack" ?ps ?heap0] =>
      destruct (run prog fk "block_shape_pack" ps heap0) as [[recordData after]|err] eqn:Build;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst sig last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t. rewrite Result. cbn [retVal hd tl].
  intro Good. exact (AguaLPendingIwPackedShape.pack _ _ _ _ _ _ _ _ _ _ _ _ _ _ Build Rows).
Qed.

Lemma finish fuel args m vs t :
  run AguaCheckerSourceProgram fuel "block_shape_fin" args m = Ok (vs,t) ->
  Origin vs t.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ block_shape_fin_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0097 body] in Body. reduce_body Body.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [row|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [ptr|err]; reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "block_shape_ctors_of" ?ps ?heap0] =>
      destruct (run prog fk "block_shape_ctors_of" ps heap0) as [[rs1 m1]|err] eqn:Call1;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "param_levels" ?ps ?heap0] =>
      destruct (run prog fk "param_levels" ps heap0) as [[rs2 m2]|err] eqn:Call2;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "block_groups" ?ps ?heap0] =>
      destruct (run prog fk "block_groups" ps heap0) as [[rs3 m3]|err] eqn:Call3;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "block_shape_members_of" ?ps ?heap0] =>
      destruct (run prog fk "block_shape_members_of" ps heap0) as [[rs4 m4]|err] eqn:Call4;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "block_shape_recs_of" ?ps ?heap0] =>
      destruct (run prog fk "block_shape_recs_of" ps heap0) as [[rs5 m5]|err] eqn:Call5;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "block_shape_large" ?ps ?heap0] =>
      destruct (run prog fk "block_shape_large" ps heap0) as [[rs6 m6]|err] eqn:Call6;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "block_shape_seal" ?ps ?heap0] =>
      destruct (run prog fk "block_shape_seal" ps heap0) as [[rs7 m7]|err] eqn:Call7;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst sig last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t. rewrite Result. cbn [retVal hd tl].
  destruct (AguaLPendingIwMemberCopy.created _ _ _ _ _ _ _ _ Call4) as [widths Rows].
  pose proof (chain _ _ _ (checked_call "block_shape_recs_of" _ _ _ _ _ Call5 eq_refl)
    (checked_call "block_shape_large" _ _ _ _ _ Call6 eq_refl)) as Grow.
  exact (seal _ _ _ _ _ _ _ _ _ _ _ _ _ _ Call7 (keep _ _ _ _ _ Grow Rows)).
Qed.

Lemma tail fuel args m vs t :
  run AguaCheckerSourceProgram fuel "block_shape_tail" args m = Ok (vs,t) ->
  Origin vs t.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ block_shape_tail_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0117 body] in Body. reduce_body Body.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [row|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [ptr|err]; reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "block_shape_result_sort" ?ps ?heap0] =>
      destruct (run prog fk "block_shape_result_sort" ps heap0) as [[rs1 m1]|err] eqn:Call1;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "pin_word" ?ps ?heap0] =>
      destruct (run prog fk "pin_word" ps heap0) as [[rs2 m2]|err] eqn:Call2;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "lvl_eq_c" ?ps ?heap0] =>
      destruct (run prog fk "lvl_eq_c" ps heap0) as [[rs3 m3]|err] eqn:Call3;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "block_shape_fin" ?ps ?heap0] =>
      destruct (run prog fk "block_shape_fin" ps heap0) as [[rs4 m4]|err] eqn:Call4;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst sig last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t. rewrite Result. cbn [retVal hd tl].
  exact (finish _ _ _ _ _ Call4).
Qed.

Lemma build fuel args m vs t :
  run AguaCheckerSourceProgram fuel "block_shape_build" args m = Ok (vs,t) ->
  Origin vs t.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ block_shape_build_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0094 body] in Body. reduce_body Body.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [row|err]; reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "block_shape_names_of" ?ps ?heap0] =>
      destruct (run prog fk "block_shape_names_of" ps heap0) as [[rs1 m1]|err] eqn:Call1;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "block_member_counts" ?ps ?heap0] =>
      destruct (run prog fk "block_member_counts" ps heap0) as [[rs2 m2]|err] eqn:Call2;
        reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb (hd (W 0) rs2) (W 0)); reduce_body Body.
  { rejected Body sig Result. }
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [src|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [n|err]; reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "er_to_iw" ?ps ?heap0] =>
      destruct (run prog fk "er_to_iw" ps heap0) as [[rs3 m3]|err] eqn:Call3;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "block_shape_pins_ok" ?ps ?heap0] =>
      destruct (run prog fk "block_shape_pins_ok" ps heap0) as [[rs4 m4]|err] eqn:Call4;
        reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb (hd (W 0) rs4) (W 0)); reduce_body Body.
  { rejected Body sig Result. }
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "block_shape_tail" ?ps ?heap0] =>
      destruct (run prog fk "block_shape_tail" ps heap0) as [[rs5 m5]|err] eqn:Call5;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst sig last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t. rewrite Result. cbn [retVal hd tl].
  exact (tail _ _ _ _ _ Call5).
Qed.

Lemma shape fuel args m vs t :
  run AguaCheckerSourceProgram fuel "block_shape" args m = Ok (vs,t) ->
  Origin vs t.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ block_shape_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0091 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "block_split" ?ps ?heap0] =>
      destruct (run prog fk "block_split" ps heap0) as [[rs1 m1]|err] eqn:Call1;
        reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb (hd (W 0) rs1) (W 0)); reduce_body Body.
  { rejected Body sig Result. }
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [forms|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [nf|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [ctors|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [nc|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [recs|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [nr|err]; reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb nf (W 0)); reduce_body Body.
  { rejected Body sig Result. }
  destruct (X64Words.eqb nr (W 0)); reduce_body Body.
  { rejected Body sig Result. }
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "block_shape_build" ?ps ?heap0] =>
      destruct (run prog fk "block_shape_build" ps heap0) as [[rs2 m2]|err] eqn:Call2;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst sig last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t. rewrite Result. cbn [retVal hd tl].
  exact (build _ _ _ _ _ Call2).
Qed.

Lemma parts fuel args m vs t :
  run AguaCheckerSourceProgram fuel "block_parts" args m = Ok (vs,t) ->
  Origin vs t.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ block_parts_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0078 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "block_shape" ?ps ?heap0] =>
      destruct (run prog fk "block_shape" ps heap0) as [[rs1 m1]|err] eqn:Call1;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst sig last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t. rewrite Result. cbn [retVal hd tl].
  exact (shape _ _ _ _ _ Call1).
Qed.

Theorem at_site k src n p m shape site :
  Reached k src n p m shape site -> U shape + 9 <= top site /\ Present site shape.
Proof.
  intros (data & ready & params & checked & result & _ & _ & _ & _ & Run & OK & Pointer).
  subst shape. exact (parts _ _ _ _ _ Run OK).
Qed.

Theorem reached k src n p m shape site :
  Reached k src n p m shape site -> U shape + 9 <= top site.
Proof. intro Path. exact (proj1 (at_site _ _ _ _ _ _ _ Path)). Qed.

End AguaLPendingIwShape.
Print Assumptions AguaLPendingIwShape.seal AguaLPendingIwShape.parts
  AguaLPendingIwShape.at_site AguaLPendingIwShape.reached.
