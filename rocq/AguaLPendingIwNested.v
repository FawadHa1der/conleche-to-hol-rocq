(** The root-hole, placeholder and seed loops write at base plus i
    only on the branch i < n. The wrapper supplies the actual allocation
    and its nonwrapping bound. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLPendingIwPlan AguaCheckerSourcePart036 AguaCheckerSourcePart037.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLPendingIwPrefix AguaLPendingIwPlan.
Module AguaLPendingIwNested.

Lemma nest_ctx_root_holes_code :
  lookup AguaCheckerSourceProgram "nest_ctx_root_holes" = Some AguaCheckerSourceFn1153.
Proof. reflexivity. Qed.

Lemma nest_ctx_root_holes_go_code :
  lookup AguaCheckerSourceProgram "nest_ctx_root_holes_go" = Some AguaCheckerSourceFn1154.
Proof. reflexivity. Qed.

Lemma nest_phs_code :
  lookup AguaCheckerSourceProgram "nest_phs" = Some AguaCheckerSourceFn1186.
Proof. reflexivity. Qed.

Lemma nest_phs_go_code :
  lookup AguaCheckerSourceProgram "nest_phs_go" = Some AguaCheckerSourceFn1187.
Proof. reflexivity. Qed.

Lemma nest_seed_of_code :
  lookup AguaCheckerSourceProgram "nest_seed_of" = Some AguaCheckerSourceFn1196.
Proof. reflexivity. Qed.

Lemma nest_seed_of_go_code :
  lookup AguaCheckerSourceProgram "nest_seed_of_go" = Some AguaCheckerSourceFn1197.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Lemma roots_go fuel limit x n y z a b dest i m vs t :
  Below fuel ->
  run AguaCheckerSourceProgram fuel "nest_ctx_root_holes_go" [x;n;y;z;a;b;dest;i] m = Ok (vs,t) ->
  limit <= top m -> limit <= U dest -> U dest + U n < wordModulus ->
  Preserved limit m t.
Proof.
  revert i m vs t.
  induction fuel as [|k IH]; intros i m vs t Ready Run Bound Start Room;
    destruct (@invoke_body _ _ _ _ _ _ _ _ nest_ctx_root_holes_go_code (from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & _ & Final); [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1154 body] in Body. reduce_body Body.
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
  | context [run ?prog ?fk "rec4" ?ps ?heap0] =>
      destruct (run prog fk "rec4" ps heap0) as [[rs1 m1]|err] eqn:Call1;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "rec2" ?ps ?heap0] =>
      destruct (run prog fk "rec2" ps heap0) as [[rs2 m2]|err] eqn:Call2;
        reduce_body Body; [|discriminate]
  end.
  destruct (bound (add dest i) (words m2 (tier0 200)));
    reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "nest_ctx_root_holes_go" ?ps ?heap0] =>
      destruct (run prog fk "nest_ctx_root_holes_go" ps heap0) as [[out after]|err] eqn:Tail;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t.
  pose proof (chain _ _ _ (small _ k "rec4" _ _ _ _ Ready ltac:(lia) Call1 eq_refl)
      (small _ k "rec2" _ _ _ _ Ready ltac:(lia) Call2 eq_refl)) as Calls.
  pose proof (weaken _ _ _ Bound Calls) as Prefix.
  apply Z.leb_gt in Done. pose proof (U_range dest). pose proof (U_range i).
  assert (Fresh : limit <= U (add dest i)).
  { rewrite add_unsigned,Z.mod_small by lia. lia. }
  pose proof (store _ _ _ (hd (W 0) rs2) (proj1 Prefix) Fresh) as Write.
  exact (join _ _ _ _ Prefix (join _ _ _ _ Write
    (IH _ _ _ _ (lower k Ready) Tail (proj1 Write) Start Room))).
Qed.

Theorem roots fuel c m vs t :
  Below fuel ->
  run AguaCheckerSourceProgram fuel "nest_ctx_root_holes" [c] m = Ok (vs,t) -> Grows m t.
Proof.
  intros Ready Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ nest_ctx_root_holes_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1153 body] in Body. reduce_body Body.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [r1|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [r2|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [r3|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [r4|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [r5|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [r6|err]; reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "iw_alloc" ?ps ?heap0] =>
      destruct (run prog fk "iw_alloc" ps heap0) as [[ptr mid]|err] eqn:Alloc;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "nest_ctx_root_holes_go" ?ps ?heap0] =>
      destruct (run prog fk "nest_ctx_root_holes_go" ps heap0) as [[r next]|err] eqn:Fill;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t.
  destruct (allocated _ _ _ _ _ Alloc) as (Grow & Base & Safe & _).
  eapply join; [exact Grow|].
  exact (roots_go k (top m) _ _ _ _ _ _ _ _ _ _ _
    (lower k Ready) Fill (proj1 Grow) ltac:(lia) ltac:(lia)).
Qed.

Lemma phs_go fuel limit dest n i m vs t :
  Below fuel ->
  run AguaCheckerSourceProgram fuel "nest_phs_go" [dest;n;i] m = Ok (vs,t) ->
  limit <= top m -> limit <= U dest -> U dest + U n < wordModulus ->
  Preserved limit m t.
Proof.
  revert i m vs t.
  induction fuel as [|k IH]; intros i m vs t Ready Run Bound Start Room;
    destruct (@invoke_body _ _ _ _ _ _ _ _ nest_phs_go_code (from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & _ & Final); [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1187 body] in Body. reduce_body Body.
  destruct (U n <=? U i) eqn:Done; reduce_body Body.
  { injection Body as Signal Last. subst last.
    apply (f_equal heap) in Final. cbn [heap] in Final. subst t.
    exact (weaken _ _ _ Bound (refl _)). }
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "pin_word" ?ps ?heap0] =>
      destruct (run prog fk "pin_word" ps heap0) as [[rs1 m1]|err] eqn:Call1;
        reduce_body Body; [|discriminate]
  end.
  destruct (U (W 4294967296) <=? U (hd (W 0) rs1)); reduce_body Body; [discriminate|].
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "intern_sort" ?ps ?heap0] =>
      destruct (run prog fk "intern_sort" ps heap0) as [[rs2 m2]|err] eqn:Call2;
        reduce_body Body; [|discriminate]
  end.
  destruct (U (W 4294967296) <=? U (hd (W 0) rs2)); reduce_body Body; [discriminate|].
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "intern_fvar" ?ps ?heap0] =>
      destruct (run prog fk "intern_fvar" ps heap0) as [[rs3 m3]|err] eqn:Call3;
        reduce_body Body; [|discriminate]
  end.
  destruct (U (W 4294967296) <=? U (hd (W 0) rs3)); reduce_body Body; [discriminate|].
  destruct (bound (add dest i) (words m3 (tier0 200)));
    reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "nest_phs_go" ?ps ?heap0] =>
      destruct (run prog fk "nest_phs_go" ps heap0) as [[out after]|err] eqn:Tail;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t.
  pose proof (chain _ _ _ (small _ k "pin_word" _ _ _ _ Ready ltac:(lia) Call1 eq_refl)
      (chain _ _ _ (small _ k "intern_sort" _ _ _ _ Ready ltac:(lia) Call2 eq_refl)
      (small _ k "intern_fvar" _ _ _ _ Ready ltac:(lia) Call3 eq_refl))) as Calls.
  pose proof (weaken _ _ _ Bound Calls) as Prefix.
  apply Z.leb_gt in Done. pose proof (U_range dest). pose proof (U_range i).
  assert (Fresh : limit <= U (add dest i)).
  { rewrite add_unsigned,Z.mod_small by lia. lia. }
  pose proof (store _ _ _ (hd (W 0) rs3) (proj1 Prefix) Fresh) as Write.
  exact (join _ _ _ _ Prefix (join _ _ _ _ Write
    (IH _ _ _ _ (lower k Ready) Tail (proj1 Write) Start Room))).
Qed.

Theorem phs fuel c m vs t :
  Below fuel ->
  run AguaCheckerSourceProgram fuel "nest_phs" [c] m = Ok (vs,t) -> Grows m t.
Proof.
  intros Ready Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ nest_phs_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1186 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "iw_alloc" ?ps ?heap0] =>
      destruct (run prog fk "iw_alloc" ps heap0) as [[ptr mid]|err] eqn:Alloc;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "nest_phs_go" ?ps ?heap0] =>
      destruct (run prog fk "nest_phs_go" ps heap0) as [[r next]|err] eqn:Fill;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t.
  destruct (allocated _ _ _ _ _ Alloc) as (Grow & Base & Safe & _).
  eapply join; [exact Grow|].
  exact (phs_go k (top m) _ _ _ _ _ _
    (lower k Ready) Fill (proj1 Grow) ltac:(lia) ltac:(lia)).
Qed.

Lemma seeds_go fuel limit w x y n dest i m vs t :
  Below fuel ->
  run AguaCheckerSourceProgram fuel "nest_seed_of_go" [w;x;y;n;dest;i] m = Ok (vs,t) ->
  limit <= top m -> limit <= U dest -> U dest + U n < wordModulus ->
  Preserved limit m t.
Proof.
  revert i m vs t.
  induction fuel as [|k IH]; intros i m vs t Ready Run Bound Start Room;
    destruct (@invoke_body _ _ _ _ _ _ _ _ nest_seed_of_go_code (from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & _ & Final); [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1197 body] in Body. reduce_body Body.
  destruct (U n <=? U i) eqn:Done; reduce_body Body.
  { injection Body as Signal Last. subst last.
    apply (f_equal heap) in Final. cbn [heap] in Final. subst t.
    exact (weaken _ _ _ Bound (refl _)). }
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [f0|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [f1|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [f10|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [f4|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [row|err]; reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "replace_apps" ?ps ?heap0] =>
      destruct (run prog fk "replace_apps" ps heap0) as [[rs1 m1]|err] eqn:Call1;
        reduce_body Body; [|discriminate]
  end.
  destruct (U (W 4294967296) <=? U (hd (W 0) rs1)); reduce_body Body; [discriminate|].
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "replace_fvars" ?ps ?heap0] =>
      destruct (run prog fk "replace_fvars" ps heap0) as [[rs2 m2]|err] eqn:Call2;
        reduce_body Body; [|discriminate]
  end.
  destruct (bound (add dest i) (words m2 (tier0 200)));
    reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "nest_seed_of_go" ?ps ?heap0] =>
      destruct (run prog fk "nest_seed_of_go" ps heap0) as [[out after]|err] eqn:Tail;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t.
  pose proof (chain _ _ _ (small _ k "replace_apps" _ _ _ _ Ready ltac:(lia) Call1 eq_refl)
      (small _ k "replace_fvars" _ _ _ _ Ready ltac:(lia) Call2 eq_refl)) as Calls.
  pose proof (weaken _ _ _ Bound Calls) as Prefix.
  apply Z.leb_gt in Done. pose proof (U_range dest). pose proof (U_range i).
  assert (Fresh : limit <= U (add dest i)).
  { rewrite add_unsigned,Z.mod_small by lia. lia. }
  pose proof (store _ _ _ (hd (W 0) rs2) (proj1 Prefix) Fresh) as Write.
  exact (join _ _ _ _ Prefix (join _ _ _ _ Write
    (IH _ _ _ _ (lower k Ready) Tail (proj1 Write) Start Room))).
Qed.

Theorem seeds fuel a b c d e f g h m vs t :
  Below fuel ->
  run AguaCheckerSourceProgram fuel "nest_seed_of" [a;b;c;d;e;f;g;h] m = Ok (vs,t) -> Grows m t.
Proof.
  intros Ready Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ nest_seed_of_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1196 body] in Body. reduce_body Body.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [owner|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [count|err]; reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "rec5" ?ps ?heap0] =>
      destruct (run prog fk "rec5" ps heap0) as [[first before]|err] eqn:Make;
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
  | context [run ?prog ?fk "nest_seed_of_go" ?ps ?heap0] =>
      destruct (run prog fk "nest_seed_of_go" ps heap0) as [[r next]|err] eqn:Fill;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "rec4" ?ps ?heap0] =>
      destruct (run prog fk "rec4" ps heap0) as [[out after]|err] eqn:Finish;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t.
  eapply chain; [exact (small _ k "rec5" _ _ _ _ Ready ltac:(lia) Make eq_refl)|].
  eapply chain; [|exact (small _ k "rec4" _ _ _ _ Ready ltac:(lia) Finish eq_refl)].
  destruct (allocated _ _ _ _ _ Alloc) as (Grow & Base & Safe & _).
  eapply join; [exact Grow|].
  exact (seeds_go k (top before) _ _ _ _ _ _ _ _ _
    (lower k Ready) Fill (proj1 Grow) ltac:(lia) ltac:(lia)).
Qed.

End AguaLPendingIwNested.
Print Assumptions AguaLPendingIwNested.roots AguaLPendingIwNested.phs AguaLPendingIwNested.seeds.
