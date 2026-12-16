(** The only consumer after the pass which writes IW before the classes
    pointer is loaded is check_block_idx_sorts. Its field loop fills a
    freshly allocated vector backwards. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLPendingIwWrites AguaLPendingIwVectors
  AguaCheckerSourcePart005 AguaCheckerSourcePart006 AguaCheckerSourcePart007.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLPendingIwPrefix.
Module AguaLPendingIwSorts.
Lemma go_code :
  lookup AguaCheckerSourceProgram "check_struct_field_sorts_i_go" = Some AguaCheckerSourceFn0233.
Proof. reflexivity. Qed.
Lemma fields_code :
  lookup AguaCheckerSourceProgram "check_struct_field_sorts_i" = Some AguaCheckerSourceFn0232.
Proof. reflexivity. Qed.
Lemma one_code :
  lookup AguaCheckerSourceProgram "check_block_idx_sorts_one" = Some AguaCheckerSourceFn0192.
Proof. reflexivity. Qed.
Lemma list_code :
  lookup AguaCheckerSourceProgram "check_block_idx_sorts" = Some AguaCheckerSourceFn0191.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Lemma fill fuel limit a b c d e f g h i dest n m vs t :
  run AguaCheckerSourceProgram fuel "check_struct_field_sorts_i_go"
    [a;b;c;d;e;f;g;h;i;dest;n] m = Ok (vs,t) ->
  limit <= top m -> limit <= U dest -> U dest + U n < wordModulus ->
  Preserved limit m t.
Proof.
  revert n m vs t.
  induction fuel as [|k IH]; intros n m vs t Run Bound Start Room;
    destruct (@invoke_body _ _ _ _ _ _ _ _ go_code (from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & _ & Final); [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0233 body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty; reduce_body Body.
  { injection Body as Signal End. subst last.
    apply (f_equal heap) in Final. cbn [heap] in Final. subst t.
    exact (weaken _ _ _ Bound (refl _)). }
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?p ?fuel "sl_get" ?args ?start] =>
      destruct (run p fuel "sl_get" args start) as [[xs first]|err] eqn:Get;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?p ?fuel "fvar_type_d" ?args ?start] =>
      destruct (run p fuel "fvar_type_d" args start) as [[types second]|err] eqn:Types;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?p ?fuel "infer_type_core" ?args ?start] =>
      destruct (run p fuel "infer_type_core" args start) as [[inferred third]|err] eqn:Infer;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?p ?fuel "ensure_sort_core" ?args ?start] =>
      destruct (run p fuel "ensure_sort_core" args start) as [[sort fourth]|err] eqn:Sort;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?p ?fuel "check_field_sort_bound" ?args ?start] =>
      destruct (run p fuel "check_field_sort_bound" args start) as [[checked fifth]|err] eqn:Checked;
        reduce_body Body; [|discriminate]
  end.
  destruct (bound (add dest (sub n (W 1))) (words fifth (tier0 200)));
    reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?p ?fuel "check_struct_field_sorts_i_go" ?args ?start] =>
      destruct (run p fuel "check_struct_field_sorts_i_go" args start) as [[results after]|err] eqn:Tail;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal End. subst last.
  apply (f_equal heap) in Final. cbn [heap setLoc] in Final. subst t.
  pose proof (chain _ _ _ (quiet_run "sl_get" _ _ _ _ _ eq_refl Get)
    (chain _ _ _ (quiet_run "fvar_type_d" _ _ _ _ _ eq_refl Types)
      (chain _ _ _ (quiet_run "infer_type_core" _ _ _ _ _ eq_refl Infer)
        (chain _ _ _ (quiet_run "ensure_sort_core" _ _ _ _ _ eq_refl Sort)
                     (quiet_run "check_field_sort_bound" _ _ _ _ _ eq_refl Checked))))) as Calls.
  pose proof (weaken _ _ _ Bound Calls) as Prefix.
  pose proof (AguaLPendingBasisWidth.pred _ Empty) as Dec.
  pose proof (U_range dest). pose proof (U_range (sub n (W 1))).
  assert (Fresh : limit <= U (add dest (sub n (W 1)))).
  { rewrite add_unsigned,Z.mod_small by lia. lia. }
  pose proof (store _ _ _ (hd (W 0) sort) (proj1 Prefix) Fresh) as Write.
  eapply join; [exact Prefix|]. eapply join; [exact Write|].
  exact (IH _ _ _ _ Tail (proj1 Write) Start ltac:(lia)).
Qed.

Lemma vector k a b c d e f g h i n m vs t :
  run AguaCheckerSourceProgram k "check_struct_field_sorts_i"
    [a;b;c;d;e;f;g;h;i;n] m = Ok (vs,t) -> Grows m t.
Proof.
  intro Run. destruct (@invoke_body _ _ _ _ _ _ _ _ fields_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & _ & Final).
  destruct k as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0232 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?p ?fuel "iw_alloc" ?args ?start] =>
      destruct (run p fuel "iw_alloc" args start) as [[ptr next]|err] eqn:Alloc;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?p ?fuel "check_struct_field_sorts_i_go" ?args ?start] =>
      destruct (run p fuel "check_struct_field_sorts_i_go" args start) as [[out after]|err] eqn:Write;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal End. subst last.
  apply (f_equal heap) in Final. cbn [heap setLoc] in Final. subst t.
  destruct (allocated _ _ _ _ _ Alloc) as (Grow & Base & Safe & _).
  eapply join; [exact Grow|].
  eapply (fill k (top m) _ _ _ _ _ _ _ _ _ _ _ _ _ _ Write);
    [exact (proj1 Grow)|lia|lia].
Qed.

Lemma one k v shape row rowRec m vs t :
  run AguaCheckerSourceProgram k "check_block_idx_sorts_one" [v;shape;row;rowRec] m = Ok (vs,t) ->
  Grows m t.
Proof.
  intro Run. destruct (@invoke_body _ _ _ _ _ _ _ _ one_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & _ & Final).
  destruct k as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0192 body] in Body. reduce_body Body.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [params|err]; reduce_body Body; [|discriminate]
  end. match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [len|err]; reduce_body Body; [|discriminate]
  end. match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [sort|err]; reduce_body Body; [|discriminate]
  end.
  destruct (U (add params len) <? U params); reduce_body Body; [discriminate|].
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [ty|err]; reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?p ?fuel "open_pis_at_fvars_f" ?args ?start] =>
      destruct (run p fuel "open_pis_at_fvars_f" args start) as [[opened first]|err] eqn:Opened;
        reduce_body Body; [|discriminate]
  end.
  destruct (X64Words.eqb (hd (W 0) opened) (W 0)); reduce_body Body; [discriminate|].
  destruct (U params <? U (hd (W 0) (tl (tl opened)))); reduce_body Body.
  all: rewrite invoke_from_run in Body. all: cbn [heap setLoc setHeap] in Body.
  all: match type of Body with
  | context [run ?p ?fuel "check_struct_field_sorts_i" ?args ?start] =>
      destruct (run p fuel "check_struct_field_sorts_i" args start) as [[sorts second]|err] eqn:Sorts;
        reduce_body Body; [|discriminate]
  end.
  all: rewrite invoke_from_run in Body. all: cbn [heap setLoc setHeap] in Body.
  all: match type of Body with
  | context [run ?p ?fuel "rec2" ?args ?start] =>
      destruct (run p fuel "rec2" args start) as [[result after]|err] eqn:Rec;
        reduce_body Body; [|discriminate]
  end.
  all: injection Body as Signal End; subst last;
    apply (f_equal heap) in Final; cbn [heap setLoc] in Final; subst t.
  all: exact (chain _ _ _ (AguaLPendingIwVectors.opened _ _ _ _ _ _ _ Opened)
    (chain _ _ _ (vector _ _ _ _ _ _ _ _ _ _ _ _ _ _ Sorts)
      (proj1 (AguaLPendingIwWrites.record_frame _ 2 _ _ _ _ _ AguaLPendingIwWrites.record2
        ltac:(lia) ltac:(unfold wordModulus; lia) Rec)))).
Qed.

Theorem sorts fuel v shape rows n recs nr m vs t :
  run AguaCheckerSourceProgram fuel "check_block_idx_sorts" [v;shape;rows;n;recs;nr] m =
    Ok (vs,t) -> Grows m t.
Proof.
  revert rows n recs nr m vs t.
  induction fuel as [|k IH]; intros rows n recs nr m vs t Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ list_code (from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & _ & Final); [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0191 body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)); reduce_body Body.
  { injection Body as Signal End. subst last.
    apply (f_equal heap) in Final. cbn [heap] in Final. subst t. apply refl. }
  destruct (X64Words.eqb nr (W 0)); reduce_body Body.
  { injection Body as Signal End. subst last.
    apply (f_equal heap) in Final. cbn [heap] in Final. subst t. apply refl. }
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [row|err]; reduce_body Body; [|discriminate]
  end. match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [rowRec|err]; reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?p ?fuel "check_block_idx_sorts_one" ?args ?start] =>
      destruct (run p fuel "check_block_idx_sorts_one" args start) as [[item first]|err] eqn:One;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?p ?fuel "check_block_idx_sorts" ?args ?start] =>
      destruct (run p fuel "check_block_idx_sorts" args start) as [[rest second]|err] eqn:Rest;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?p ?fuel "sl_cons" ?args ?start] =>
      destruct (run p fuel "sl_cons" args start) as [[result after]|err] eqn:Cons;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal End. subst last.
  apply (f_equal heap) in Final. cbn [heap setLoc] in Final. subst t.
  exact (chain _ _ _ (one _ _ _ _ _ _ _ _ One)
    (chain _ _ _ (IH _ _ _ _ _ _ _ Rest) (AguaLPendingIwWrites.cons _ _ _ _ _ _ _ Cons))).
Qed.

End AguaLPendingIwSorts.
Print Assumptions AguaLPendingIwSorts.fill AguaLPendingIwSorts.sorts.
