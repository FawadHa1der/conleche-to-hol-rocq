(** The constructor filter can skip a row. Its safety bound is the
    sum of the number already written and the number left to visit.
    A successful append advances both cursors. A skipped row advances
    only the input cursor. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLPendingIwPlan AguaCheckerSourcePart035.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLPendingIwPrefix AguaLPendingIwPlan.
Module AguaLPendingIwContainer.

Lemma nest_container_ctors_code :
  lookup AguaCheckerSourceProgram "nest_container_ctors" = Some AguaCheckerSourceFn1140.
Proof. reflexivity. Qed.

Lemma nest_container_ctors_go_code :
  lookup AguaCheckerSourceProgram "nest_container_ctors_go" = Some AguaCheckerSourceFn1141.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Lemma filtered fuel limit v key src n dest i count m vs t :
  Below fuel ->
  run AguaCheckerSourceProgram fuel "nest_container_ctors_go"
    [v;key;src;n;dest;i;count] m = Ok (vs,t) ->
  limit <= top m -> limit <= U dest -> U dest + U i + U n < wordModulus ->
  Preserved limit m t.
Proof.
  revert src n i count m vs t.
  induction fuel as [|k IH]; intros src n i count m vs t Ready Run Bound Start Room;
    destruct (@invoke_body _ _ _ _ _ _ _ _ nest_container_ctors_go_code (from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & _ & Final); [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1141 body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty; reduce_body Body.
  { injection Body as Signal Last. subst last.
    apply (f_equal heap) in Final. cbn [heap] in Final. subst t.
    exact (weaken _ _ _ Bound (refl _)). }
  pose proof (AguaLPendingBasisWidth.pred _ Empty) as Dec.
  pose proof (U_range (sub n (W 1))). pose proof (U_range i). pose proof (U_range dest).
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [row|err]; reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "env_find" ?ps ?heap0] =>
      destruct (run prog fk "env_find" ps heap0) as [[found first]|err] eqn:Find;
        reduce_body Body; [|discriminate]
  end.
  pose proof (weaken _ _ _ Bound (quiet_run "env_find" _ _ _ _ _ eq_refl Find)) as First.
  destruct (X64Words.eqb (hd (W 0) found) (W 0)); reduce_body Body.
  {
    rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
    match type of Body with
    | context [run ?prog ?fk "nest_container_ctors_go" ?ps ?heap0] =>
        destruct (run prog fk "nest_container_ctors_go" ps heap0) as [[out after]|err] eqn:Tail;
          reduce_body Body; [|discriminate]
    end.
    injection Body as Signal Last. subst last.
    apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t.
    exact (join _ _ _ _ First (IH _ _ _ _ _ _ _ (lower k Ready) Tail
      (proj1 First) Start ltac:(lia))). }
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "nest_ctor_entry" ?ps ?heap0] =>
      destruct (run prog fk "nest_ctor_entry" ps heap0) as [[entry second]|err] eqn:Entry;
        reduce_body Body; [|discriminate]
  end.
  pose proof (weaken _ _ _ (proj1 First)
    (small _ k "nest_ctor_entry" _ _ _ _ Ready ltac:(lia) Entry eq_refl)) as Second.
  pose proof (join _ _ _ _ First Second) as Prefix.
  destruct (X64Words.eqb (hd (W 0) entry) (W 0)); reduce_body Body.
  {
    rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
    match type of Body with
    | context [run ?prog ?fk "nest_container_ctors_go" ?ps ?heap0] =>
        destruct (run prog fk "nest_container_ctors_go" ps heap0) as [[out after]|err] eqn:Tail;
          reduce_body Body; [|discriminate]
    end.
    injection Body as Signal Last. subst last.
    apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t.
    exact (join _ _ _ _ Prefix (IH _ _ _ _ _ _ _ (lower k Ready) Tail
      (proj1 Prefix) Start ltac:(lia))). }
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "rec2" ?ps ?heap0] =>
      destruct (run prog fk "rec2" ps heap0) as [[recordData third]|err] eqn:Make;
        reduce_body Body; [|discriminate]
  end.
  pose proof (weaken _ _ _ (proj1 Prefix)
    (small _ k "rec2" _ _ _ _ Ready ltac:(lia) Make eq_refl)) as Third.
  assert (Fresh : limit <= U (add dest i)).
  { rewrite add_unsigned,Z.mod_small by lia. lia. }
  pose proof (store _ _ _ (hd (W 0) recordData) (proj1 Third) Fresh) as Write.
  pose proof (join _ _ _ _ Prefix (join _ _ _ _ Third Write)) as Before.
  assert (Inc : U (add i (W 1)) = U i + 1) by (apply offset; lia).
  destruct (bound (add dest i) (words third (tier0 200)));
    reduce_body Body; [|discriminate].
  destruct (X64Words.eqb i (W 0)); reduce_body Body.
  all: rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  all: match type of Body with
  | context [run ?prog ?fk "nest_container_ctors_go" ?ps ?heap0] =>
      destruct (run prog fk "nest_container_ctors_go" ps heap0) as [[out after]|err] eqn:Tail;
        reduce_body Body; [|discriminate]
  end.
  all: injection Body as Signal Last; subst last;
    apply (f_equal heap) in Final; cbn [heap setHeap setLoc] in Final; subst t.
  all: exact (join _ _ _ _ Before (IH _ _ _ _ _ _ _ (lower k Ready) Tail
    (proj1 Before) Start ltac:(lia))).
Qed.

Theorem collect fuel v key src n m vs t :
  Below fuel ->
  run AguaCheckerSourceProgram fuel "nest_container_ctors" [v;key;src;n] m = Ok (vs,t) ->
  Grows m t.
Proof.
  intros Ready Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ nest_container_ctors_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1140 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "iw_alloc" ?ps ?heap0] =>
      destruct (run prog fk "iw_alloc" ps heap0) as [[ptr mid]|err] eqn:Alloc;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "nest_container_ctors_go" ?ps ?heap0] =>
      destruct (run prog fk "nest_container_ctors_go" ps heap0) as [[out after]|err] eqn:Fill;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t.
  destruct (allocated _ _ _ _ _ Alloc) as (Grow & Base & Safe & _).
  assert (Zero : U (W 0) = 0) by (rewrite U_W; reflexivity).
  eapply join; [exact Grow|].
  exact (filtered k (top m) _ _ _ _ _ _ _ _ _ _
    (lower k Ready) Fill (proj1 Grow) ltac:(lia) ltac:(lia)).
Qed.

End AguaLPendingIwContainer.
Print Assumptions AguaLPendingIwContainer.filtered AguaLPendingIwContainer.collect.
