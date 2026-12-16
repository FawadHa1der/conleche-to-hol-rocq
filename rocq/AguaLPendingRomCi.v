(** An execution of rci_ci selects the size of the constant-info
    record from its tag before any writes. The record, capability
    slices, rule vectors and their nested payloads all preserve the
    EREC prefix active on entry. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLEnvPromoteStores
  AguaLErecAllocMeaning AguaLErecInitializedPool AguaLEnvRec AguaLPendingDecode
  AguaLPendingDeclSafe AguaLPendingIndRec AguaLPendingRomCv AguaLPendingRomCaps AguaLPendingRomRule
  AguaCheckerSourceProgram
  AguaCheckerSourcePart043.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPromotionList
  AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvRec AguaLPendingDecode AguaLPendingIndRec.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRomCi.

Definition sizeChoice :=
  (Ite (Compare AguaL.Eq (Var 1) (Const (W 0))) (Assign 2 (Const (W 5)))
  (Ite (Compare AguaL.Eq (Var 1) (Const (W 2))) (Assign 2 (Const (W 5)))
  (Ite (Compare AguaL.Eq (Var 1) (Const (W 1))) (Assign 2 (Const (W 8)))
  (Ite (Compare AguaL.Eq (Var 1) (Const (W 3))) (Assign 2 (Const (W 20)))
  (Ite (Compare AguaL.Eq (Var 1) (Const (W 4))) (Assign 2 (Const (W 7)))
  (Ite (Compare AguaL.Eq (Var 1) (Const (W 5))) (Assign 2 (Const (W 9))) (Stop (Const (W 0))))))))).
Definition writeRecord :=
  (Seq (Call [3%nat] "erec_alloc" [(Var 2)])
  (Seq (St64 136 (Var 3) (Var 1))
  (Seq (Call [0%nat] "rci_cv" [(Var 0);(Binary BAdd (Var 3) (Const (W 1)))])
  (Seq (Ite (Compare AguaL.Eq (Var 1) (Const (W 1)))
  (Seq (Call [4%nat;0%nat] "rom_expr" [(Var 0)])
  (Seq (St64 136 (Binary BAdd (Var 3) (Const (W 5))) (Var 4))
  (Seq (Call [5%nat] "rom_u64" [(Var 0)])
  (Seq (St64 136 (Binary BAdd (Var 3) (Const (W 6))) (Var 5))
  (Seq (Call [5%nat] "rom_u64" [(Binary BAdd (Var 0) (Const (W 8)))])
  (Seq (St64 136 (Binary BAdd (Var 3) (Const (W 7))) (Var 5))
       (Return [(Var 3);(Binary BAdd (Var 0) (Const (W 16)))]))))))) Skip)
  (Seq (Ite (Compare AguaL.Eq (Var 1) (Const (W 3)))
  (Seq (Call [0%nat] "rci_caps" [(Var 0);(Binary BAdd (Var 3) (Const (W 5)))])
       (Return [(Var 3);(Var 0)])) Skip)
  (Seq (Ite (Compare AguaL.Eq (Var 1) (Const (W 4)))
  (Seq (Call [5%nat] "rom_u64" [(Var 0)])
  (Seq (St64 136 (Binary BAdd (Var 3) (Const (W 5))) (Var 5))
  (Seq (Call [5%nat] "rom_u64" [(Binary BAdd (Var 0) (Const (W 8)))])
  (Seq (St64 136 (Binary BAdd (Var 3) (Const (W 6))) (Var 5))
       (Return [(Var 3);(Binary BAdd (Var 0) (Const (W 16)))]))))) Skip)
  (Seq (Ite (Compare AguaL.Eq (Var 1) (Const (W 5)))
  (Seq (Call [5%nat] "rom_u64" [(Var 0)])
  (Seq (St64 136 (Binary BAdd (Var 3) (Const (W 5))) (Var 5))
  (Seq (Call [5%nat] "rom_u64" [(Binary BAdd (Var 0) (Const (W 8)))])
  (Seq (St64 136 (Binary BAdd (Var 3) (Const (W 6))) (Var 5))
  (Seq (Call [6%nat] "rom_u64" [(Binary BAdd (Var 0) (Const (W 16)))])
  (Seq (Call [7%nat] "erec_alloc" [(Binary BMul (Const (W 11)) (Var 6))])
  (Seq (St64 136 (Binary BAdd (Var 3) (Const (W 7))) (Var 7))
  (Seq (St64 136 (Binary BAdd (Var 3) (Const (W 8))) (Var 6))
  (Seq (Call [0%nat] "rci_rules_to" [(Binary BAdd (Var 0) (Const (W 24)));(Var 7);(Var 6)])
       (Return [(Var 3);(Var 0)])))))))))) Skip)
       (Return [(Var 3);(Var 0)])))))))).
Definition constantInfo :=
  Seq (Call [1%nat] "rom_u64" [Var 0])
  (Seq (Assign 0 (Binary BAdd (Var 0) (Const (W 8))))
       (Seq sizeChoice writeRecord)).
Lemma ci_code : lookup AguaCheckerSourceProgram "rci_ci" = Some (FunDecl 1 8 constantInfo).
Proof. change (lookup AguaCheckerSourceProgram "rci_ci" = Some AguaCheckerSourceFn1378).
  reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram W U add sub mul X64Words.eqb bound invoke run.

Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap] in H.


Definition adequate tag width :=
  5 <= U width /\
  (X64Words.eqb tag (W 1) = true -> 8 <= U width) /\
  (X64Words.eqb tag (W 3) = true -> 20 <= U width) /\
  (X64Words.eqb tag (W 4) = true -> 7 <= U width) /\
  (X64Words.eqb tag (W 5) = true -> 9 <= U width).

Lemma select_size old k s sig t :
  Keep old (heap s) ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) sizeChoice s = Ok (sig,t) ->
  sig = Normal /\ Keep old (heap t) /\ adequate (locals t 1) (locals t 2).
Proof.
  intros Kept Body. unfold sizeChoice in Body. reduce_body Body.
  destruct (X64Words.eqb (locals s 1) (W 0)) eqn:Tag; reduce_body Body; [|clear Tag].
  2: destruct (X64Words.eqb (locals s 1) (W 2)) eqn:Tag; reduce_body Body; [|clear Tag].
  3: destruct (X64Words.eqb (locals s 1) (W 1)) eqn:Tag; reduce_body Body; [|clear Tag].
  4: destruct (X64Words.eqb (locals s 1) (W 3)) eqn:Tag; reduce_body Body; [|clear Tag].
  5: destruct (X64Words.eqb (locals s 1) (W 4)) eqn:Tag; reduce_body Body; [|clear Tag].
  6: destruct (X64Words.eqb (locals s 1) (W 5)) eqn:Tag; reduce_body Body; [|discriminate].
  all: injection Body as Signal StateEq; subst sig t;
    split; [reflexivity|]; split; [exact Kept|]; unfold adequate;
    cbn [locals setLoc Nat.eqb]; apply X64Words.eqb_spec in Tag; rewrite Tag;
    rewrite !U_W, Z.mod_small by (unfold wordModulus; lia);
    repeat split; first [lia | intro Other; first [lia |
      apply X64Words.eqb_spec in Other; apply (f_equal U) in Other;
      rewrite !U_W in Other; discriminate]].
Qed.

Lemma write_kept old k s sig t :
  Keep old (heap s) -> adequate (locals s 1) (locals s 2) ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) writeRecord s = Ok (sig,t) ->
  Keep old (heap t).
Proof.
  intros Kept (Base & One & Three & Four & Five) Body. unfold writeRecord in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "erec_alloc" [locals s 2] (heap s))
    as [[bases m1]|err] eqn:Read1; reduce_body Body; [|discriminate].
  destruct (fresh old k _ _ _ _ Kept Read1) as [K1 [Space _]].
  set (d := hd (W 0) bases) in *.
  destruct (bound d (words m1 (tier0 136))); reduce_body Body; [|discriminate].
  set (m2 := set64 m1 (tier0 136) d (locals s 1)) in Body.
  assert (K2 : Keep old m2) by
    (exact (AguaLEnvPromoteKeep.write old m1 d (locals s 1) K1 (proj1 Space))).
  rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "rci_cv" [locals s 0;add d (W 1)] m2)
    as [[headInfo m3]|err] eqn:Read3; reduce_body Body; [|discriminate].
  assert (Pair3 : Room old (add d (W 1)) 4)
    by (apply (AguaLEnvPromoteKeep.offset old d (U (locals s 2)) 1 4 Space); lia).
  pose proof (AguaLPendingRomCv.header old k _ _ (State m2 (localsInit [])) _ _
    K2 Pair3 (from_run _ _ _ _ _ _ Read3)) as K3.
  destruct (X64Words.eqb (locals s 1) (W 1)) eqn:Tag1; reduce_body Body.
  { assert (Enough : 8 <= U (locals s 2)) by (apply One; first [exact Tag1|reflexivity]).
    rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "rom_expr" [(hd (W 0) headInfo)] m3)
      as [[expr m4]|err] eqn:Read4; reduce_body Body; [|discriminate].
    pose proof (AguaLPendingRomCv.stable_run old "rom_expr" _ _ _ _ _ eq_refl K3 Read4) as K4.
    destruct (bound (add d (W 5)) (words m4 (tier0 136))); reduce_body Body; [|discriminate].
    set (m5 := set64 m4 (tier0 136) (add d (W 5)) (hd (W 0) expr)) in Body.
    assert (K5 : Keep old m5) by
      (exact (AguaLEnvPromoteStores.write_after old m4 d (U (locals s 2)) 5 (hd (W 0) expr)
        K4 Space ltac:(lia) ltac:(lia))).
    rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "rom_u64" [(hd (W 0) (tl expr))] m5)
      as [[w0 m6]|err] eqn:Read6; reduce_body Body; [|discriminate].
    pose proof (AguaLPendingRomCv.stable_run old "rom_u64" _ _ _ _ _ eq_refl K5 Read6) as K6.
    destruct (bound (add d (W 6)) (words m6 (tier0 136))); reduce_body Body; [|discriminate].
    set (m7 := set64 m6 (tier0 136) (add d (W 6)) (hd (W 0) w0)) in Body.
    assert (K7 : Keep old m7) by
      (exact (AguaLEnvPromoteStores.write_after old m6 d (U (locals s 2)) 6 (hd (W 0) w0)
        K6 Space ltac:(lia) ltac:(lia))).
    rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "rom_u64" [add (hd (W 0) (tl expr)) (W 8)] m7)
      as [[w1 m8]|err] eqn:Read8; reduce_body Body; [|discriminate].
    pose proof (AguaLPendingRomCv.stable_run old "rom_u64" _ _ _ _ _ eq_refl K7 Read8) as K8.
    destruct (bound (add d (W 7)) (words m8 (tier0 136))); reduce_body Body; [|discriminate].
    set (m9 := set64 m8 (tier0 136) (add d (W 7)) (hd (W 0) w1)) in Body.
    assert (K9 : Keep old m9) by
      (exact (AguaLEnvPromoteStores.write_after old m8 d (U (locals s 2)) 7 (hd (W 0) w1)
        K8 Space ltac:(lia) ltac:(lia))).
    injection Body as Signal StateEq. subst sig t. exact K9. }
  destruct (X64Words.eqb (locals s 1) (W 3)) eqn:Tag3; reduce_body Body.
  { assert (Enough : 20 <= U (locals s 2)) by (apply Three; first [exact Tag3|reflexivity]).
    rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "rci_caps" [(hd (W 0) headInfo);add d (W 5)] m3)
      as [[caps m4]|err] eqn:Read4; reduce_body Body; [|discriminate].
    assert (Pair4 : Room old (add d (W 5)) 15)
      by (apply (AguaLEnvPromoteKeep.offset old d (U (locals s 2)) 5 15 Space); lia).
    pose proof (AguaLPendingRomCaps.caps old k _ _ (State m3 (localsInit [])) _ _
      K3 Pair4 (from_run _ _ _ _ _ _ Read4)) as K4.
    injection Body as Signal StateEq. subst sig t. exact K4. }
  destruct (X64Words.eqb (locals s 1) (W 4)) eqn:Tag4; reduce_body Body.
  { assert (Enough : 7 <= U (locals s 2)) by (apply Four; first [exact Tag4|reflexivity]).
    rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "rom_u64" [(hd (W 0) headInfo)] m3)
      as [[w0 m4]|err] eqn:Read4; reduce_body Body; [|discriminate].
    pose proof (AguaLPendingRomCv.stable_run old "rom_u64" _ _ _ _ _ eq_refl K3 Read4) as K4.
    destruct (bound (add d (W 5)) (words m4 (tier0 136))); reduce_body Body; [|discriminate].
    set (m5 := set64 m4 (tier0 136) (add d (W 5)) (hd (W 0) w0)) in Body.
    assert (K5 : Keep old m5) by
      (exact (AguaLEnvPromoteStores.write_after old m4 d (U (locals s 2)) 5 (hd (W 0) w0)
        K4 Space ltac:(lia) ltac:(lia))).
    rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "rom_u64" [add (hd (W 0) headInfo) (W 8)] m5)
      as [[w1 m6]|err] eqn:Read6; reduce_body Body; [|discriminate].
    pose proof (AguaLPendingRomCv.stable_run old "rom_u64" _ _ _ _ _ eq_refl K5 Read6) as K6.
    destruct (bound (add d (W 6)) (words m6 (tier0 136))); reduce_body Body; [|discriminate].
    set (m7 := set64 m6 (tier0 136) (add d (W 6)) (hd (W 0) w1)) in Body.
    assert (K7 : Keep old m7) by
      (exact (AguaLEnvPromoteStores.write_after old m6 d (U (locals s 2)) 6 (hd (W 0) w1)
        K6 Space ltac:(lia) ltac:(lia))).
    injection Body as Signal StateEq. subst sig t. exact K7. }
  destruct (X64Words.eqb (locals s 1) (W 5)) eqn:Tag5; reduce_body Body.
  { assert (Enough : 9 <= U (locals s 2)) by (apply Five; first [exact Tag5|reflexivity]).
    rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "rom_u64" [(hd (W 0) headInfo)] m3)
      as [[w0 m4]|err] eqn:Read4; reduce_body Body; [|discriminate].
    pose proof (AguaLPendingRomCv.stable_run old "rom_u64" _ _ _ _ _ eq_refl K3 Read4) as K4.
    destruct (bound (add d (W 5)) (words m4 (tier0 136))); reduce_body Body; [|discriminate].
    set (m5 := set64 m4 (tier0 136) (add d (W 5)) (hd (W 0) w0)) in Body.
    assert (K5 : Keep old m5) by
      (exact (AguaLEnvPromoteStores.write_after old m4 d (U (locals s 2)) 5 (hd (W 0) w0)
        K4 Space ltac:(lia) ltac:(lia))).
    rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "rom_u64" [add (hd (W 0) headInfo) (W 8)] m5)
      as [[w1 m6]|err] eqn:Read6; reduce_body Body; [|discriminate].
    pose proof (AguaLPendingRomCv.stable_run old "rom_u64" _ _ _ _ _ eq_refl K5 Read6) as K6.
    destruct (bound (add d (W 6)) (words m6 (tier0 136))); reduce_body Body; [|discriminate].
    set (m7 := set64 m6 (tier0 136) (add d (W 6)) (hd (W 0) w1)) in Body.
    assert (K7 : Keep old m7) by
      (exact (AguaLEnvPromoteStores.write_after old m6 d (U (locals s 2)) 6 (hd (W 0) w1)
        K6 Space ltac:(lia) ltac:(lia))).
    rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "rom_u64" [add (hd (W 0) headInfo) (W 16)] m7)
      as [[count m8]|err] eqn:Read8; reduce_body Body; [|discriminate].
    pose proof (AguaLPendingRomCv.stable_run old "rom_u64" _ _ _ _ _ eq_refl K7 Read8) as K8.
    rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "erec_alloc" [mul (W 11) (hd (W 0) count)] m8)
      as [[table m9]|err] eqn:Read9; reduce_body Body; [|discriminate].
    destruct (fresh old k _ _ _ _ K8 Read9) as [K9 [Rules _]].
    destruct (bound (add d (W 7)) (words m9 (tier0 136))); reduce_body Body; [|discriminate].
    set (m10 := set64 m9 (tier0 136) (add d (W 7)) (hd (W 0) table)) in Body.
    assert (K10 : Keep old m10) by
      (exact (AguaLEnvPromoteStores.write_after old m9 d (U (locals s 2)) 7 (hd (W 0) table)
        K9 Space ltac:(lia) ltac:(lia))).
    destruct (bound (add d (W 8)) (words m10 (tier0 136))); reduce_body Body; [|discriminate].
    set (m11 := set64 m10 (tier0 136) (add d (W 8)) (hd (W 0) count)) in Body.
    assert (K11 : Keep old m11) by
      (exact (AguaLEnvPromoteStores.write_after old m10 d (U (locals s 2)) 8 (hd (W 0) count)
        K10 Space ltac:(lia) ltac:(lia))).
    rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "rci_rules_to" [add (hd (W 0) headInfo) (W 24);hd (W 0) table;hd (W 0) count] m11)
      as [[final m12]|err] eqn:Read12; reduce_body Body; [|discriminate].
    pose proof (AguaLPendingRomRule.rules_kept old k _ _ _ (State m11 (localsInit [])) _ _
      K11 (proj1 Rules) (from_run _ _ _ _ _ _ Read12)) as K12.
    injection Body as Signal StateEq. subst sig t. exact K12. }
  injection Body as Signal StateEq. subst sig t. exact K3.
Qed.

Local Opaque sizeChoice writeRecord.
Theorem ci_kept old fuel src s values t :
  Keep old (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "rci_ci" [src] s = Ok (values,t) ->
  Keep old (heap t).
Proof.
  intros Kept Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ ci_code Call) as (sig & last & Body & _ & Final).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [body] in Body. unfold constantInfo in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "rom_u64" [src] (heap s))
    as [[tags m1]|err] eqn:Read1; reduce_body Body; [|discriminate].
  pose proof (AguaLPendingRomCv.stable_run old "rom_u64" _ _ _ _ _ eq_refl Kept Read1) as K1.
  match type of Body with
  | context [step AguaCheckerSourceProgram ?recursor sizeChoice ?start] =>
      destruct (step AguaCheckerSourceProgram recursor sizeChoice start)
        as [[r middle]|err] eqn:Choice; cbn [bind] in Body; [|discriminate];
      destruct (select_size old k start r middle K1 Choice) as [NormalResult [Next SizedResult]]
  end.
  subst r. cbn [bind] in Body. rewrite Final.
  exact (write_kept old k middle sig last Next SizedResult Body).
Qed.

Theorem extension fuel index s values t :
  PoolSmall (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "rci_ci" [index] s = Ok (values,t) ->
  ArrExt (erecP (heap s)) (erecP (heap t)).
Proof.
  intros Small Call.
  assert (Start : Keep (erecP (heap s)) (heap s)).
  { split; [exact Small|]. intros j w At. exact At. }
  exact (proj2 (ci_kept _ _ _ _ _ _ Start Call)).
Qed.
End AguaLPendingRomCi.
Print Assumptions AguaLPendingRomCi.ci_kept.
Print Assumptions AguaLPendingRomCi.extension.
