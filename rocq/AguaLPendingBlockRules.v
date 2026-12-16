(** The guard of rules_to_erec bounds the allocation to eleven words per
    rule without wrap. Each iteration follows a pointer from word array
    200, copies one rule and advances the destination by eleven words. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaLEnvPromoteKeep
  AguaLPendingBlockStores AguaCheckerSourceProgram AguaCheckerSourcePart046.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaLEnvPromoteKeep.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingBlockRules.

Lemma rules_code :
  lookup AguaCheckerSourceProgram "rules_to_erec" = Some AguaCheckerSourceFn1478.
Proof. reflexivity. Qed.
Lemma go_code :
  lookup AguaCheckerSourceProgram "rules_to_erec_go" = Some AguaCheckerSourceFn1479.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram W U add sub mul ld64 invoke run.

Lemma allocation_size n :
  (U (W 4294967296) <=? U n) = false ->
  U n < 4294967296 /\ U (mul n (W 11)) = U n * 11.
Proof.
  intro Guard. apply Z.leb_gt in Guard.
  assert (Limit : U (W 4294967296) = 4294967296) by (rewrite U_W; reflexivity).
  assert (Width : U (W 11) = 11) by (rewrite U_W; reflexivity).
  rewrite Limit in Guard. split; [exact Guard|].
  rewrite mul_unsigned, Width. apply Z.mod_small.
  pose proof (U_range n). unfold wordModulus in *. lia.
Qed.

Lemma advance old d n :
  Room old d (U n * 11) -> X64Words.eqb n (W 0) = false ->
  Room old d 11 /\ Room old (add d (W 11)) (U (sub n (W 1)) * 11).
Proof.
  intros Space Nonzero. unfold X64Words.eqb in Nonzero.
  apply Z.eqb_neq in Nonzero. rewrite U_W in Nonzero.
  change (U n <> 0) in Nonzero. pose proof (U_range n).
  split.
  - unfold Room in *. lia.
  - assert (One : U (W 1) = 1) by (rewrite U_W; reflexivity).
    rewrite sub_unsigned, One, Z.mod_small by lia.
    eapply AguaLEnvPromoteKeep.offset; [exact Space|lia|lia|lia].
Qed.

Local Opaque X64Words.eqb.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap] in H.

Lemma walk old fuel d src n s values t :
  Keep old (heap s) -> Room old d (U n * 11) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "rules_to_erec_go" [d;src;n] s = Ok (values,t) ->
  Keep old (heap t).
Proof.
  revert d src n s values t.
  induction fuel as [|k IH]; intros d src n s values t Kept Space Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ go_code Run)
      as (sig & last & Body & _ & Final); [discriminate|].
  subst t. cbn [heap]. rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn1479 body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty; reduce_body Body.
  - injection Body as Signal StateEq. subst sig last. exact Kept.
  - destruct (advance _ _ _ Space Empty) as [Here Later].
    destruct (ld64 (heap s) (tier0 200) src) as [p|err]; reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. cbn [heap] in Body.
    destruct (run AguaCheckerSourceProgram k "rule_copy" [d;p] (heap s))
      as [[rs after]|err] eqn:Copy; reduce_body Body; [|discriminate].
    pose proof (AguaLPendingBlockStores.rule old k d p (State (heap s) (localsInit [])) _ _
      Kept Here (from_run _ _ _ _ _ _ Copy)) as Next.
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "rules_to_erec_go"
      [add d (W 11);add src (W 1);sub n (W 1)] after)
      as [[out final]|err] eqn:Tail; reduce_body Body; [|discriminate].
    injection Body as Signal StateEq. subst sig last.
    exact (IH (add d (W 11)) (add src (W 1)) (sub n (W 1))
      (State after (localsInit [])) _ _ Next Later (from_run _ _ _ _ _ _ Tail)).
Qed.

Theorem rules old k src n s values t :
  Keep old (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "rules_to_erec" [src;n] s = Ok (values,t) ->
  Keep old (heap t).
Proof.
  intros Kept Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ rules_code Run)
    as (sig & last & Body & _ & Final).
  destruct k as [|fuel]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn1478 body] in Body. reduce_body Body.
  destruct (U (W 4294967296) <=? U n) eqn:Guard; reduce_body Body; [discriminate|].
  destruct (allocation_size _ Guard) as [_ Width].
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram fuel "erec_alloc" [mul n (W 11)] (heap s))
    as [[bases reserved]|err] eqn:Alloc; reduce_body Body; [|discriminate].
  destruct (AguaLEnvPromoteKeep.alloc old fuel (mul n (W 11))
    (State (heap s) (localsInit [])) _ _ Kept (from_run _ _ _ _ _ _ Alloc)) as [Next Space].
  rewrite Width in Space.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram fuel "rules_to_erec_go" [hd (W 0) bases;src;n] reserved)
    as [[rs after]|err] eqn:Go; reduce_body Body; [|discriminate].
  injection Body as Signal StateEq. subst sig last t.
  exact (walk old fuel (hd (W 0) bases) src n (State reserved (localsInit [])) _ _
    Next Space (from_run _ _ _ _ _ _ Go)).
Qed.

End AguaLPendingBlockRules.
Print Assumptions AguaLPendingBlockRules.rules.
