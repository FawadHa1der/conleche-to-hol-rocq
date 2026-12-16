(** The name and index projections advance a destination by one per
    entry. No bound on the source graph is needed. Only the destination
    and the decreasing length determine the write footprint. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLPendingIwWrites AguaCheckerSourcePart001 AguaCheckerSourcePart003
   AguaCheckerSourcePart019 AguaCheckerSourcePart032 AguaCheckerSourcePart042.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLPendingIwPrefix.
Module AguaLPendingIwNames.

Lemma member_names_copy_code :
  lookup AguaCheckerSourceProgram "member_names_copy" = Some AguaCheckerSourceFn1030.
Proof. reflexivity. Qed.

Lemma ptr_names_copy_code :
  lookup AguaCheckerSourceProgram "ptr_names_copy" = Some AguaCheckerSourceFn1364.
Proof. reflexivity. Qed.

Lemma n_idxs_copy_code :
  lookup AguaCheckerSourceProgram "n_idxs_copy" = Some AguaCheckerSourceFn1045.
Proof. reflexivity. Qed.

Lemma block_caps_ctor_names_code :
  lookup AguaCheckerSourceProgram "block_caps_ctor_names" = Some AguaCheckerSourceFn0061.
Proof. reflexivity. Qed.

Lemma block_shape_member_names_code :
  lookup AguaCheckerSourceProgram "block_shape_member_names" = Some AguaCheckerSourceFn0101.
Proof. reflexivity. Qed.

Lemma block_shape_n_idxs_code :
  lookup AguaCheckerSourceProgram "block_shape_n_idxs" = Some AguaCheckerSourceFn0103.
Proof. reflexivity. Qed.

Lemma get_app_args_f_code :
  lookup AguaCheckerSourceProgram "get_app_args_f" = Some AguaCheckerSourceFn0611.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Definition memberCopy name :=
  FunDecl 3 6
  (Seq (Ite (Compare AguaL.Eq (Var 2) (Const (W 0))) (Return [Const (W 0)]) Skip)
  (Seq (Assign 3 (Ld64 200 (Var 1)))
  (Seq (Assign 4 (Ld64 200 (Var 3)))
  (Seq (St64 200 (Var 0) (Ld64 136 (Var 4)))
  (Seq (Call [5%nat] name [Binary BAdd (Var 0) (Const (W 1));
    Binary BAdd (Var 1) (Const (W 1));Binary BSub (Var 2) (Const (W 1))])
    (Return [Const (W 0)])))))).

Lemma names_copy name fuel limit dest src n m vs t :
  lookup AguaCheckerSourceProgram name = Some (memberCopy name) ->
  run AguaCheckerSourceProgram fuel name [dest;src;n] m = Ok (vs,t) ->
  limit <= top m -> limit <= U dest -> U dest + U n < wordModulus ->
  Preserved limit m t.
Proof.
  intro Lookup. revert dest src n m vs t.
  induction fuel as [|k IH]; intros dest src n m vs t Run Bound Start Room;
    destruct (@invoke_body _ _ _ _ _ _ _ _ Lookup (from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & _ & Final); [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [memberCopy body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty; reduce_body Body.
  { injection Body as Signal Last. subst last.
    apply (f_equal heap) in Final. cbn [heap] in Final. subst t.
    exact (weaken _ _ _ Bound (refl _)). }
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [row|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [ptr|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [val|err]; reduce_body Body; [|discriminate]
  end.
  destruct (bound dest (words m (tier0 200))); reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  destruct (run AguaCheckerSourceProgram k name
    [add dest (W 1);add src (W 1);sub n (W 1)] (set64 m (tier0 200) dest val))
    as [[out after]|err] eqn:Tail; reduce_body Body; [|discriminate].
  injection Body as Signal Last. subst last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t.
  pose proof (AguaLPendingBasisWidth.pred _ Empty) as Dec.
  pose proof (U_range (sub n (W 1))).
  assert (Inc : U (add dest (W 1)) = U dest + 1) by (apply offset; lia).
  pose proof (store _ _ _ val Bound Start) as First.
  exact (join _ _ _ _ First (IH _ _ _ _ _ _ Tail (proj1 First) ltac:(lia) ltac:(lia))).
Qed.

Lemma indices_copy fuel limit dest src n m vs t :
  run AguaCheckerSourceProgram fuel "n_idxs_copy" [dest;src;n] m = Ok (vs,t) ->
  limit <= top m -> limit <= U dest -> U dest + U n < wordModulus ->
  Preserved limit m t.
Proof.
  revert dest src n m vs t.
  induction fuel as [|k IH]; intros dest src n m vs t Run Bound Start Room;
    destruct (@invoke_body _ _ _ _ _ _ _ _ n_idxs_copy_code (from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & _ & Final); [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1045 body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty; reduce_body Body.
  { injection Body as Signal Last. subst last.
    apply (f_equal heap) in Final. cbn [heap] in Final. subst t.
    exact (weaken _ _ _ Bound (refl _)). }
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [row|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [val|err]; reduce_body Body; [|discriminate]
  end.
  destruct (bound dest (words m (tier0 200))); reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  destruct (run AguaCheckerSourceProgram k "n_idxs_copy"
    [add dest (W 1);add src (W 1);sub n (W 1)] (set64 m (tier0 200) dest val))
    as [[out after]|err] eqn:Tail; reduce_body Body; [|discriminate].
  injection Body as Signal Last. subst last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t.
  pose proof (AguaLPendingBasisWidth.pred _ Empty) as Dec.
  pose proof (U_range (sub n (W 1))).
  assert (Inc : U (add dest (W 1)) = U dest + 1) by (apply offset; lia).
  pose proof (store _ _ _ val Bound Start) as First.
  exact (join _ _ _ _ First (IH _ _ _ _ _ _ Tail (proj1 First) ltac:(lia) ltac:(lia))).
Qed.

Theorem caps fuel src n m vs t :
  run AguaCheckerSourceProgram fuel "block_caps_ctor_names" [src;n] m = Ok (vs,t) -> Grows m t.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ block_caps_ctor_names_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0061 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "iw_alloc" ?ps ?heap0] =>
      destruct (run prog fk "iw_alloc" ps heap0) as [[ptr mid]|err] eqn:Alloc;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "member_names_copy" ?ps ?heap0] =>
      destruct (run prog fk "member_names_copy" ps heap0) as [[out after]|err] eqn:Copy;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t.
  destruct (allocated _ _ _ _ _ Alloc) as (Grow & Base & Safe & _).
  eapply join; [exact Grow|].
  exact (names_copy _ k (top m) _ _ _ _ _ _ member_names_copy_code Copy
    (proj1 Grow) ltac:(lia) ltac:(lia)).
Qed.

Theorem members fuel shape m vs t :
  run AguaCheckerSourceProgram fuel "block_shape_member_names" [shape] m = Ok (vs,t) -> Grows m t.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ block_shape_member_names_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0101 body] in Body. reduce_body Body.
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
  | context [run ?prog ?fk "iw_alloc" ?ps ?heap0] =>
      destruct (run prog fk "iw_alloc" ps heap0) as [[ptr mid]|err] eqn:Alloc;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "member_names_copy" ?ps ?heap0] =>
      destruct (run prog fk "member_names_copy" ps heap0) as [[out after]|err] eqn:Copy;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t.
  destruct (allocated _ _ _ _ _ Alloc) as (Grow & Base & Safe & _).
  eapply join; [exact Grow|].
  exact (names_copy _ k (top m) _ _ _ _ _ _ member_names_copy_code Copy
    (proj1 Grow) ltac:(lia) ltac:(lia)).
Qed.

Theorem indices fuel shape m vs t :
  run AguaCheckerSourceProgram fuel "block_shape_n_idxs" [shape] m = Ok (vs,t) -> Grows m t.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ block_shape_n_idxs_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0103 body] in Body. reduce_body Body.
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
  | context [run ?prog ?fk "iw_alloc" ?ps ?heap0] =>
      destruct (run prog fk "iw_alloc" ps heap0) as [[ptr mid]|err] eqn:Alloc;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "n_idxs_copy" ?ps ?heap0] =>
      destruct (run prog fk "n_idxs_copy" ps heap0) as [[out after]|err] eqn:Copy;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t.
  destruct (allocated _ _ _ _ _ Alloc) as (Grow & Base & Safe & _).
  eapply join; [exact Grow|].
  exact (indices_copy k (top m) _ _ _ _ _ _ Copy (proj1 Grow) ltac:(lia) ltac:(lia)).
Qed.

Theorem spine fuel cap x m vs t :
  run AguaCheckerSourceProgram fuel "get_app_args_f" [cap;x] m = Ok (vs,t) -> Grows m t.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ get_app_args_f_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0611 body] in Body. reduce_body Body.
  destruct (X64Words.eqb cap (W 4000000000)); reduce_body Body; [|discriminate].
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [saved|err]; reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "get_app_args" ?ps ?heap0] =>
      destruct (run prog fk "get_app_args" ps heap0) as [[args start]|err] eqn:Get;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "iw_alloc" ?ps ?heap0] =>
      destruct (run prog fk "iw_alloc" ps heap0) as [[ptr mid]|err] eqn:Alloc;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "spn_to_iw" ?ps ?heap0] =>
      destruct (run prog fk "spn_to_iw" ps heap0) as [[out after]|err] eqn:Copy;
        reduce_body Body; [|discriminate]
  end.
  destruct (bound (W 136) (words after (tier0 1))); reduce_body Body; [|discriminate].
  injection Body as Signal Last. subst last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t.
  destruct (allocated _ _ _ _ _ Alloc) as (Grow & Base & Safe & _).
  pose proof (AguaLPendingIwWrites.copied _ _ k (top start) _ _ _ _ _ _
    AguaLPendingIwWrites.spn_loop Copy (proj1 Grow) ltac:(lia) ltac:(lia)) as Kept.
  exact (chain _ _ _ (quiet_run "get_app_args" _ _ _ _ _ eq_refl Get)
    (chain _ _ _ (join _ _ _ _ Grow Kept) (spn_top _ saved))).
Qed.

End AguaLPendingIwNames.
Print Assumptions AguaLPendingIwNames.names_copy AguaLPendingIwNames.indices_copy
   AguaLPendingIwNames.caps AguaLPendingIwNames.members
   AguaLPendingIwNames.indices AguaLPendingIwNames.spine.
