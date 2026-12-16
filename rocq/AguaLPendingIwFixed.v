(** Three straight-line records reserve one, six, and eleven words.
    The write tactic peels one actual set64 at a time and uses the
    nonwrapping bound returned by the allocator. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLPendingIwPlan AguaCheckerSourcePart003 AguaCheckerSourcePart006
   AguaCheckerSourcePart047.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLPendingIwPrefix AguaLPendingIwPlan.
Module AguaLPendingIwFixed.

Lemma sl_new1_code :
  lookup AguaCheckerSourceProgram "sl_new1" = Some AguaCheckerSourceFn1516.
Proof. reflexivity. Qed.

Lemma check_block_positivity_init_code :
  lookup AguaCheckerSourceProgram "check_block_positivity_init" = Some AguaCheckerSourceFn0199.
Proof. reflexivity. Qed.

Lemma block_shape_nest_ctx_code :
  lookup AguaCheckerSourceProgram "block_shape_nest_ctx" = Some AguaCheckerSourceFn0105.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Lemma longer limit m t q w :
  Preserved limit m t -> limit <= U q ->
  Preserved limit m (set64 t (tier0 200) q w).
Proof.
  intros First Fresh. exact (join _ _ _ _ First (store _ _ _ _ (proj1 First) Fresh)).
Qed.

Local Ltac one_write H :=
  match type of H with
  | context [bound ?p (words ?mem (tier0 200))] =>
      destruct (bound p (words mem (tier0 200))); reduce_body H; [|discriminate]
  end.

Theorem singleton fuel v m vs t :
  run AguaCheckerSourceProgram fuel "sl_new1" [v] m = Ok (vs,t) -> Grows m t.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ sl_new1_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1516 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "iw_alloc" ?ps ?heap0] =>
      destruct (run prog fk "iw_alloc" ps heap0) as [[ptr mid]|err] eqn:Alloc;
        reduce_body Body; [|discriminate]
  end.
  do 1 (one_write Body).
  injection Body as Signal Last. subst last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t.
  destruct (allocated _ _ _ _ _ Alloc) as (Grow & Base & Safe & _).
  assert (Width : U (W 1) = 1) by (rewrite U_W; reflexivity).
  rewrite Width in Safe.
  unfold Grows.
  do 1 (eapply longer; [|try rewrite offset by lia; lia]).
  exact Grow.
Qed.

Theorem initial fuel m vs t :
  run AguaCheckerSourceProgram fuel "check_block_positivity_init" [] m = Ok (vs,t) -> Grows m t.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ check_block_positivity_init_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0199 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "iw_alloc" ?ps ?heap0] =>
      destruct (run prog fk "iw_alloc" ps heap0) as [[ptr mid]|err] eqn:Alloc;
        reduce_body Body; [|discriminate]
  end.
  do 6 (one_write Body).
  injection Body as Signal Last. subst last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t.
  destruct (allocated _ _ _ _ _ Alloc) as (Grow & Base & Safe & _).
  assert (Width : U (W 6) = 6) by (rewrite U_W; reflexivity).
  rewrite Width in Safe.
  unfold Grows.
  do 6 (eapply longer; [|try rewrite offset by lia; lia]).
  exact Grow.
Qed.

Theorem context_record fuel a b c m vs t :
  Below fuel ->
  run AguaCheckerSourceProgram fuel "block_shape_nest_ctx" [a;b;c] m = Ok (vs,t) -> Grows m t.
Proof.
  intros Ready Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ block_shape_nest_ctx_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0105 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "block_shape_member_names" ?ps ?heap0] =>
      destruct (run prog fk "block_shape_member_names" ps heap0) as [[rs1 m1]|err] eqn:Call1;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "block_shape_lps" ?ps ?heap0] =>
      destruct (run prog fk "block_shape_lps" ps heap0) as [[rs2 m2]|err] eqn:Call2;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "block_shape_n_idxs" ?ps ?heap0] =>
      destruct (run prog fk "block_shape_n_idxs" ps heap0) as [[rs3 m3]|err] eqn:Call3;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "param_levels" ?ps ?heap0] =>
      destruct (run prog fk "param_levels" ps heap0) as [[rs4 m4]|err] eqn:Call4;
        reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [first|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [second|err]; reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "iw_alloc" ?ps ?heap0] =>
      destruct (run prog fk "iw_alloc" ps heap0) as [[ptr mid]|err] eqn:Alloc;
        reduce_body Body; [|discriminate]
  end.
  do 11 (one_write Body).
  injection Body as Signal Last. subst last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t.
  eapply chain; [exact (chain _ _ _ (small _ k "block_shape_member_names" _ _ _ _ Ready ltac:(lia) Call1 eq_refl)
      (chain _ _ _ (small _ k "block_shape_lps" _ _ _ _ Ready ltac:(lia) Call2 eq_refl)
      (chain _ _ _ (small _ k "block_shape_n_idxs" _ _ _ _ Ready ltac:(lia) Call3 eq_refl)
      (small _ k "param_levels" _ _ _ _ Ready ltac:(lia) Call4 eq_refl))))|].
  destruct (allocated _ _ _ _ _ Alloc) as (Grow & Base & Safe & _).
  assert (Width : U (W 11) = 11) by (rewrite U_W; reflexivity).
  rewrite Width in Safe.
  unfold Grows.
  do 11 (eapply longer; [|try rewrite offset by lia; lia]).
  exact Grow.
Qed.


End AguaLPendingIwFixed.
Print Assumptions AguaLPendingIwFixed.singleton AguaLPendingIwFixed.initial
   AguaLPendingIwFixed.context_record.
