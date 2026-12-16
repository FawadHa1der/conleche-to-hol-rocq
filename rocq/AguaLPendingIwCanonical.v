(** The canon and image loops fill a newly allocated array. A nested
    substitution can itself start a new image loop. Both the recursive
    call and the substitution call consume evaluator fuel. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLPendingIwPlan AguaCheckerSourcePart009 AguaCheckerSourcePart036.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLPendingIwPrefix AguaLPendingIwPlan.
Module AguaLPendingIwCanonical.

Lemma class_key_canon_code :
  lookup AguaCheckerSourceProgram "class_key_canon" = Some AguaCheckerSourceFn0299.
Proof. reflexivity. Qed.

Lemma class_key_canon_go_code :
  lookup AguaCheckerSourceProgram "class_key_canon_go" = Some AguaCheckerSourceFn0300.
Proof. reflexivity. Qed.

Lemma nest_hole_img_ds_code :
  lookup AguaCheckerSourceProgram "nest_hole_img_ds" = Some AguaCheckerSourceFn1168.
Proof. reflexivity. Qed.

Lemma nest_hole_img_ds_go_code :
  lookup AguaCheckerSourceProgram "nest_hole_img_ds_go" = Some AguaCheckerSourceFn1169.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Lemma keys_go fuel limit x y z n dest i m vs t :
  Below fuel ->
  run AguaCheckerSourceProgram fuel "class_key_canon_go" [x;y;z;n;dest;i] m = Ok (vs,t) ->
  limit <= top m -> limit <= U dest -> U dest + U n < wordModulus ->
  Preserved limit m t.
Proof.
  revert i m vs t.
  induction fuel as [|k IH]; intros i m vs t Ready Run Bound Start Room;
    destruct (@invoke_body _ _ _ _ _ _ _ _ class_key_canon_go_code (from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & _ & Final); [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0300 body] in Body. reduce_body Body.
  destruct (U n <=? U i) eqn:Done; reduce_body Body.
  { injection Body as Signal Last. subst last.
    apply (f_equal heap) in Final. cbn [heap] in Final. subst t.
    exact (weaken _ _ _ Bound (refl _)). }
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [row|err]; reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "target_canon_params" ?ps ?heap0] =>
      destruct (run prog fk "target_canon_params" ps heap0) as [[rs1 m1]|err] eqn:Call1;
        reduce_body Body; [|discriminate]
  end.
  destruct (bound (add dest i) (words m1 (tier0 200)));
    reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "class_key_canon_go" ?ps ?heap0] =>
      destruct (run prog fk "class_key_canon_go" ps heap0) as [[out after]|err] eqn:Tail;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t.
  pose proof (small _ k "target_canon_params" _ _ _ _ Ready ltac:(lia) Call1 eq_refl) as Calls.
  pose proof (weaken _ _ _ Bound Calls) as Prefix.
  apply Z.leb_gt in Done. pose proof (U_range dest). pose proof (U_range i).
  assert (Fresh : limit <= U (add dest i)).
  { rewrite add_unsigned,Z.mod_small by lia. lia. }
  pose proof (store _ _ _ (hd (W 0) rs1) (proj1 Prefix) Fresh) as Write.
  exact (join _ _ _ _ Prefix (join _ _ _ _ Write
    (IH _ _ _ _ (lower k Ready) Tail (proj1 Write) Start Room))).
Qed.

Theorem keys fuel a b c m vs t :
  Below fuel ->
  run AguaCheckerSourceProgram fuel "class_key_canon" [a;b;c] m = Ok (vs,t) -> Grows m t.
Proof.
  intros Ready Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ class_key_canon_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0299 body] in Body. reduce_body Body.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [src|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [count|err]; reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "iw_alloc" ?ps ?heap0] =>
      destruct (run prog fk "iw_alloc" ps heap0) as [[ptr mid]|err] eqn:Alloc;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "class_key_canon_go" ?ps ?heap0] =>
      destruct (run prog fk "class_key_canon_go" ps heap0) as [[r next]|err] eqn:Fill;
        reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [owner|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [nm|err]; reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "rec4" ?ps ?heap0] =>
      destruct (run prog fk "rec4" ps heap0) as [[out after]|err] eqn:Finish;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t.
  eapply chain; [|exact (small _ k "rec4" _ _ _ _ Ready ltac:(lia) Finish eq_refl)].
  destruct (allocated _ _ _ _ _ Alloc) as (Grow & Base & Safe & _).
  eapply join; [exact Grow|].
  exact (keys_go k (top m) _ _ _ _ _ _ _ _ _
    (lower k Ready) Fill (proj1 Grow) ltac:(lia) ltac:(lia)).
Qed.

Lemma holes_go fuel limit x y n dest i m vs t :
  Below fuel ->
  run AguaCheckerSourceProgram fuel "nest_hole_img_ds_go" [x;y;n;dest;i] m = Ok (vs,t) ->
  limit <= top m -> limit <= U dest -> U dest + U n < wordModulus ->
  Preserved limit m t.
Proof.
  revert i m vs t.
  induction fuel as [|k IH]; intros i m vs t Ready Run Bound Start Room;
    destruct (@invoke_body _ _ _ _ _ _ _ _ nest_hole_img_ds_go_code (from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & _ & Final); [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1169 body] in Body. reduce_body Body.
  destruct (U n <=? U i) eqn:Done; reduce_body Body.
  { injection Body as Signal Last. subst last.
    apply (f_equal heap) in Final. cbn [heap] in Final. subst t.
    exact (weaken _ _ _ Bound (refl _)). }
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [row|err]; reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "replace_fvars" ?ps ?heap0] =>
      destruct (run prog fk "replace_fvars" ps heap0) as [[rs1 m1]|err] eqn:Call1;
        reduce_body Body; [|discriminate]
  end.
  destruct (bound (add dest i) (words m1 (tier0 200)));
    reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "nest_hole_img_ds_go" ?ps ?heap0] =>
      destruct (run prog fk "nest_hole_img_ds_go" ps heap0) as [[out after]|err] eqn:Tail;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t.
  pose proof (small _ k "replace_fvars" _ _ _ _ Ready ltac:(lia) Call1 eq_refl) as Calls.
  pose proof (weaken _ _ _ Bound Calls) as Prefix.
  apply Z.leb_gt in Done. pose proof (U_range dest). pose proof (U_range i).
  assert (Fresh : limit <= U (add dest i)).
  { rewrite add_unsigned,Z.mod_small by lia. lia. }
  pose proof (store _ _ _ (hd (W 0) rs1) (proj1 Prefix) Fresh) as Write.
  exact (join _ _ _ _ Prefix (join _ _ _ _ Write
    (IH _ _ _ _ (lower k Ready) Tail (proj1 Write) Start Room))).
Qed.

Theorem holes fuel a b c m vs t :
  Below fuel ->
  run AguaCheckerSourceProgram fuel "nest_hole_img_ds" [a;b;c] m = Ok (vs,t) -> Grows m t.
Proof.
  intros Ready Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ nest_hole_img_ds_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1168 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "iw_alloc" ?ps ?heap0] =>
      destruct (run prog fk "iw_alloc" ps heap0) as [[ptr mid]|err] eqn:Alloc;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "nest_hole_img_ds_go" ?ps ?heap0] =>
      destruct (run prog fk "nest_hole_img_ds_go" ps heap0) as [[r next]|err] eqn:Fill;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t.
  destruct (allocated _ _ _ _ _ Alloc) as (Grow & Base & Safe & _).
  eapply join; [exact Grow|].
  exact (holes_go k (top m) _ _ _ _ _ _ _ _
    (lower k Ready) Fill (proj1 Grow) ltac:(lia) ltac:(lia)).
Qed.

End AguaLPendingIwCanonical.
Print Assumptions AguaLPendingIwCanonical.keys AguaLPendingIwCanonical.holes.
