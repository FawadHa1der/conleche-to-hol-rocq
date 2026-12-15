(** EREC writes in the promotion routines.  The copy reads from the
    current heap on each iteration, so no disjointness assumption on
    the source is needed for preservation of the earlier prefix. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLEnvPromoteKeep AguaCheckerSourceProgram AguaCheckerSourcePart004
  AguaCheckerSourcePart011 AguaCheckerSourcePart014 AguaCheckerSourcePart015
  AguaCheckerSourcePart041.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLEnvPromoteKeep.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLEnvPromoteStores.

Lemma copy_code : lookup AguaCheckerSourceProgram "erec_cp" = Some AguaCheckerSourceFn0474.
Proof. reflexivity. Qed.
Lemma wr1_code : lookup AguaCheckerSourceProgram "erec_wr1" = Some AguaCheckerSourceFn0482.
Proof. reflexivity. Qed.
Lemma wr2_code : lookup AguaCheckerSourceProgram "erec_wr2" = Some AguaCheckerSourceFn0483.
Proof. reflexivity. Qed.
Lemma wr3_code : lookup AguaCheckerSourceProgram "erec_wr3" = Some AguaCheckerSourceFn0484.
Proof. reflexivity. Qed.
Lemma wr4_code : lookup AguaCheckerSourceProgram "erec_wr4" = Some AguaCheckerSourceFn0485.
Proof. reflexivity. Qed.
Lemma wr5_code : lookup AguaCheckerSourceProgram "erec_wr5" = Some AguaCheckerSourceFn0486.
Proof. reflexivity. Qed.
Lemma cv_code : lookup AguaCheckerSourceProgram "cv_wr" = Some AguaCheckerSourceFn0381.
Proof. reflexivity. Qed.
Lemma caps_code : lookup AguaCheckerSourceProgram "caps_wr" = Some AguaCheckerSourceFn0150.
Proof. reflexivity. Qed.
Lemma proj_code : lookup AguaCheckerSourceProgram "proj_wr" = Some AguaCheckerSourceFn1334.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram U W add sub ld64 bound set64 invoke.

Lemma remaining old d n :
  Room old d (U n) -> X64Words.eqb n (W 0) = false ->
  Room old (add d (W 1)) (U (sub n (W 1))).
Proof.
  intros Space Nonzero. unfold X64Words.eqb in Nonzero.
  apply Z.eqb_neq in Nonzero. rewrite U_W in Nonzero.
  change (U n <> 0) in Nonzero. pose proof (U_range n) as Range.
  assert (One : U (W 1) = 1) by (rewrite U_W; reflexivity).
  rewrite sub_unsigned, One, Z.mod_small by lia.
  eapply AguaLEnvPromoteKeep.offset; [exact Space|lia|lia|lia].
Qed.

Lemma copy old fuel d src n s values t :
  Keep old (heap s) -> Room old d (U n) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "erec_cp" [d;src;n] s = Ok (values,t) ->
  Keep old (heap t).
Proof.
  revert d src n s values t.
  induction fuel as [|k IH]; intros d src n s values t Kept Space Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ copy_code Run)
      as (sig & last & Body & _ & Final); [discriminate|].
  subst t. cbn [heap]. rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn0474 body step evalC evalE evalCmp evalArgs bind
       locals localsInit nth heap] in Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty;
    cbn [bind step evalArgs evalE locals localsInit nth heap setLoc setHeap Nat.eqb] in Body.
  - injection Body as Signal StateEq. subst sig last. exact Kept.
  - destruct (ld64 (heap s) (tier0 136) src) as [v|err];
      cbn [bind step evalArgs evalE evalBin heap locals setLoc localsInit nth Nat.eqb] in Body;
      [|discriminate].
    destruct (bound d (words (heap s) (tier0 136)));
      cbn [bind step evalArgs evalE evalBin heap locals setHeap setLoc localsInit nth Nat.eqb] in Body;
      [|discriminate].
    match type of Body with
    | context [invoke AguaCheckerSourceProgram ?interpreter "erec_cp" ?args ?start] =>
        change interpreter with (exec AguaCheckerSourceProgram k) in Body;
        destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
          "erec_cp" args start) as [[rs next]|err] eqn:Tail;
        cbn [bind step evalArgs evalE] in Body; [|discriminate];
        assert (Prefix : Keep old (heap start)) by
          (cbn [heap setHeap setLoc]; apply AguaLEnvPromoteKeep.write;
           [exact Kept|exact (proj1 Space)]);
        pose proof (IH (add d (W 1)) (add src (W 1)) (sub n (W 1))
          start rs next Prefix (remaining old d n Space Empty) Tail) as After
    end.
    injection Body as Signal StateEq. subst sig last.
    cbn [heap setLocs setLoc]. exact After.
Qed.

Lemma write_after old m d width k w :
  Keep old m -> Room old d width -> 0 <= k -> k + 1 <= width ->
  Keep old (set64 m (tier0 136) (add d (W k)) w).
Proof.
  intros Kept Space Low High. apply AguaLEnvPromoteKeep.write; [exact Kept|].
  exact (proj1 (AguaLEnvPromoteKeep.offset old d width k 1 Space Low ltac:(lia) High)).
Qed.

(** All eight writers are straight-line sequences of checked St64
    operations.  Follow their actual offsets, including the sparse
    writes to the caps and projection fields. *)
Local Ltac stores fuel t code Kept Space Run :=
  let sig := fresh "sig" in let last := fresh "last" in
  let Body := fresh "Body" in let Final := fresh "Final" in
  destruct (@invoke_body _ _ _ _ _ _ _ _ code Run)
    as (sig & last & Body & _ & Final);
  subst t; cbn [heap];
  destruct fuel as [|k]; [discriminate|]; rewrite exec_unroll in Body;
  cbn [AguaCheckerSourceFn0482 AguaCheckerSourceFn0483 AguaCheckerSourceFn0484
       AguaCheckerSourceFn0485 AguaCheckerSourceFn0486 AguaCheckerSourceFn0381
       AguaCheckerSourceFn0150 AguaCheckerSourceFn1334 body step evalArgs evalE
       evalBin bind locals localsInit nth heap] in Body;
  repeat match type of Body with
  | context [if bound ?address ?array then _ else _] =>
      destruct (bound address array);
      cbn [bind step evalE evalArgs evalBin setHeap heap locals localsInit nth] in Body;
      [|discriminate]
  end;
  injection Body as Signal StateEq; subst sig last; cbn [heap setHeap];
  repeat match goal with
  | |- Keep _ (set64 _ _ (add _ (W _)) _) =>
      eapply write_after; [|exact Space|lia|lia]
  | |- Keep _ (set64 _ _ _ _) =>
      apply AguaLEnvPromoteKeep.write; [|exact (proj1 Space)]
  end;
  exact Kept.

Lemma erec_wr1 old fuel d a s values t :
  Keep old (heap s) -> Room old d 1 ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "erec_wr1" [d;a] s = Ok (values,t) ->
  Keep old (heap t).
Proof. intros Kept Space Run. stores fuel t wr1_code Kept Space Run. Qed.

Lemma erec_wr2 old fuel d a b s values t :
  Keep old (heap s) -> Room old d 2 ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "erec_wr2" [d;a;b] s = Ok (values,t) ->
  Keep old (heap t).
Proof. intros Kept Space Run. stores fuel t wr2_code Kept Space Run. Qed.

Lemma erec_wr3 old fuel d a b c s values t :
  Keep old (heap s) -> Room old d 3 ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "erec_wr3" [d;a;b;c] s = Ok (values,t) ->
  Keep old (heap t).
Proof. intros Kept Space Run. stores fuel t wr3_code Kept Space Run. Qed.

Lemma erec_wr4 old fuel d a b c e s values t :
  Keep old (heap s) -> Room old d 4 ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "erec_wr4" [d;a;b;c;e] s = Ok (values,t) ->
  Keep old (heap t).
Proof. intros Kept Space Run. stores fuel t wr4_code Kept Space Run. Qed.

Lemma erec_wr5 old fuel d a b c e f s values t :
  Keep old (heap s) -> Room old d 5 ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "erec_wr5" [d;a;b;c;e;f] s = Ok (values,t) ->
  Keep old (heap t).
Proof. intros Kept Space Run. stores fuel t wr5_code Kept Space Run. Qed.

Lemma cv_wr old fuel d a b c e s values t :
  Keep old (heap s) -> Room old d 4 ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "cv_wr" [d;a;b;c;e] s = Ok (values,t) ->
  Keep old (heap t).
Proof. intros Kept Space Run. stores fuel t cv_code Kept Space Run. Qed.

Lemma caps_wr old fuel d a b c s values t :
  Keep old (heap s) -> Room old d 15 ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "caps_wr" [d;a;b;c] s = Ok (values,t) ->
  Keep old (heap t).
Proof. intros Kept Space Run. stores fuel t caps_code Kept Space Run. Qed.

Lemma proj_wr old fuel d a b c e f g s values t :
  Keep old (heap s) -> Room old d 13 ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "proj_wr" [d;a;b;c;e;f;g] s = Ok (values,t) ->
  Keep old (heap t).
Proof. intros Kept Space Run. stores fuel t proj_code Kept Space Run. Qed.

End AguaLEnvPromoteStores.
