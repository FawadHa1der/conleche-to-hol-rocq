(** DIND copies use the fresh interval allocated for this call.
    The optional rule vector may have a separate allocation. Both
    backpatches of the record fall within its own allocation. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLEnvPromoteStores
  AguaLErecAlloc AguaLErecAllocMeaning AguaCheckerErecAlloc AguaCheckerSourceProgram
  AguaCheckerSourcePart013 AguaCheckerSourcePart023.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaLEnvPromoteKeep.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingIndRec.

Definition atD n := Ld64 68 (Binary BAdd (Var 0) (Const (W n))).
Definition rules :=
  Seq (Assign 5 (Const (W 9)))
  (Seq (Ite (Compare Ule (Const (W 1152921504606846976)) (atD 8))
        (Stop (Const (W 0))) Skip)
  (Seq (Call [4%nat] "erec_alloc" [Binary BMul (Const (W 11)) (atD 8)])
       (Call [3%nat] "dind_copy" [Var 4;atD 7;Binary BMul (Const (W 11)) (atD 8)]))).
Definition choose :=
  Ite (Compare AguaL.Eq (Var 1) (Const (W 3))) (Assign 5 (Const (W 20)))
  (Ite (Compare AguaL.Eq (Var 1) (Const (W 4))) (Assign 5 (Const (W 7)))
  (Ite (Compare AguaL.Eq (Var 1) (Const (W 5))) rules (Stop (Const (W 0))))).
Definition finish :=
  Seq (Call [6%nat] "erec_alloc" [Var 5])
  (Seq (Call [3%nat] "dind_copy" [Var 6;Var 0;Var 5])
  (Seq (St64 136 (Binary BAdd (Var 6) (Const (W 2))) (Var 2))
  (Seq (Ite (Compare AguaL.Eq (Var 1) (Const (W 5)))
         (St64 136 (Binary BAdd (Var 6) (Const (W 7))) (Var 4)) Skip)
       (Return [Var 6])))).
Definition recordBody :=
  Seq (Assign 1 (Ld64 68 (Var 0)))
  (Seq (Call [2%nat] "erec_alloc" [atD 3])
  (Seq (Call [3%nat] "dind_copy" [Var 2;atD 2;atD 3])
  (Seq (Assign 4 (Const (W 0))) (Seq choose finish)))).

Lemma dind_code : lookup AguaCheckerSourceProgram "dind_copy" = Some AguaCheckerSourceFn0424.
Proof. reflexivity. Qed.
Lemma record_code : lookup AguaCheckerSourceProgram "ind_rec_copy" = Some (FunDecl 1 7 recordBody).
Proof. change (lookup AguaCheckerSourceProgram "ind_rec_copy" = Some AguaCheckerSourceFn0746).
  reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram W U add sub mul X64Words.eqb ld64 bound invoke run.

Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap atD] in H.

(** The two reads of a vector length straddle an erec_alloc, whose only
    store is to the control table. They are the very same word. *)
Local Transparent ld64.
Lemma fresh old k n m bases t :
  Keep old m -> run AguaCheckerSourceProgram k "erec_alloc" [n] m = Ok (bases,t) ->
  Keep old t /\ Room old (hd (W 0) bases) (U n) /\
  forall i, ld64 t (tier0 68) i = ld64 m (tier0 68) i.
Proof.
  intros Kept Run.
  pose proof (from_run _ _ _ _ _ _ Run) as Call.
  destruct (alloc old k n (State m (localsInit [])) _ _ Kept Call) as [Next Space].
  split; [exact Next|]. split; [exact Space|].
  destruct (checker_erec_alloc_meaning k (State m (localsInit [])) n bases
    (State t (localsInit [])) (proj1 Kept) Call)
    as [_ (base & _ & _ & Memory & _)].
  change (t = AguaLErecAlloc.allocated m base n) in Memory. subst t. intro i.
  unfold ld64. reflexivity.
Qed.
Local Opaque ld64.

Lemma copy old fuel d src n s values t :
  Keep old (heap s) -> Room old d (U n) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "dind_copy" [d;src;n] s = Ok (values,t) ->
  Keep old (heap t).
Proof.
  revert d src n s values t.
  induction fuel as [|k IH]; intros d src n s values t Kept Space Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ dind_code Run)
      as (sig & last & Body & _ & Final); [discriminate|].
  subst t. cbn [heap]. rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn0424 body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty; reduce_body Body.
  - injection Body as Signal StateEq. subst sig last. exact Kept.
  - destruct (X64Words.eqb src (W 0)); reduce_body Body; [discriminate|].
    destruct (ld64 (heap s) (tier0 68) src) as [v|err]; reduce_body Body; [|discriminate].
    destruct (bound d (words (heap s) (tier0 136))); reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setHeap] in Body.
    destruct (run AguaCheckerSourceProgram k "dind_copy"
      [add d (W 1);add src (W 1);sub n (W 1)] (set64 (heap s) (tier0 136) d v))
      as [[rs next]|err] eqn:Tail; reduce_body Body; [|discriminate].
    injection Body as Signal StateEq. subst sig last.
    pose proof (AguaLEnvPromoteKeep.write old _ _ v Kept (proj1 Space)) as Prefix.
    exact (IH (add d (W 1)) (add src (W 1)) (sub n (W 1)) (State (set64 (heap s) (tier0 136) d v) (localsInit [])) _ _ Prefix
      (AguaLEnvPromoteStores.remaining old d n Space Empty) (from_run _ _ _ _ _ _ Tail)).
Qed.

Lemma copied old k d src n m values t :
  Keep old m -> Room old d (U n) ->
  run AguaCheckerSourceProgram k "dind_copy" [d;src;n] m = Ok (values,t) ->
  Keep old t.
Proof.
  intros Kept Space Run.
  exact (copy old k d src n (State m (localsInit [])) _ _ Kept Space (from_run _ _ _ _ _ _ Run)).
Qed.

Definition Sized old t :=
  Keep old (heap t) /\ 3 <= U (locals t 5) /\
  (X64Words.eqb (locals t 1) (W 5) = true -> 8 <= U (locals t 5)).

Lemma rule_case old k s sig t :
  Keep old (heap s) ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) rules s = Ok (sig,t) ->
  sig = Normal /\ Sized old t.
Proof.
  intros Prior Body. unfold rules in Body. reduce_body Body.
  destruct (ld64 (heap s) (tier0 68) (add (locals s 0) (W 8))) as [count|err] eqn:Count;
    reduce_body Body; [|discriminate].
  destruct (U (W 1152921504606846976) <=? U count); reduce_body Body; [discriminate|].
  try rewrite Count in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "erec_alloc" [mul (W 11) count] (heap s))
    as [[bases m]|err] eqn:Alloc; reduce_body Body; [|discriminate].
  destruct (fresh _ _ _ _ _ _ Prior Alloc) as [Next [Room Same]].
  destruct (ld64 m (tier0 68) (add (locals s 0) (W 7))) as [src|err];
    reduce_body Body; [|discriminate].
  rewrite Same, Count in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "dind_copy" [hd (W 0) bases;src;mul (W 11) count] m)
    as [[vs after]|err] eqn:Copy; reduce_body Body; [|discriminate].
  injection Body as Signal StateEq. subst sig t.
  split; [reflexivity|]. unfold Sized. split; [exact (copied _ _ _ _ _ _ _ _ Next Room Copy)|].
  cbn [locals setLocs setLoc Nat.eqb]. rewrite (U_W 9), Z.mod_small by (unfold wordModulus; lia). split; [lia|intros; lia].
Qed.

Local Opaque rules.
Lemma chosen old k s sig t :
  Keep old (heap s) ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) choose s = Ok (sig,t) ->
  sig = Normal /\ Sized old t.
Proof.
  intros Prior Body. unfold choose in Body. reduce_body Body.
  destruct (X64Words.eqb (locals s 1) (W 3)) eqn:Three; reduce_body Body.
  - injection Body as Signal StateEq. subst sig t. split; [reflexivity|].
    unfold Sized. split; [exact Prior|]. cbn [locals setLoc Nat.eqb].
    rewrite (U_W 20), Z.mod_small by (unfold wordModulus; lia). split; [lia|intros; lia].
  - destruct (X64Words.eqb (locals s 1) (W 4)) eqn:Four; reduce_body Body.
    + injection Body as Signal StateEq. subst sig t. split; [reflexivity|].
      unfold Sized. split; [exact Prior|]. cbn [locals setLoc Nat.eqb]. split.
      * rewrite (U_W 7), Z.mod_small by (unfold wordModulus; lia). lia.
      * intro Five. apply X64Words.eqb_spec in Four. apply X64Words.eqb_spec in Five.
        rewrite Four in Five. apply (f_equal U) in Five. rewrite !U_W in Five. discriminate.
    + destruct (X64Words.eqb (locals s 1) (W 5)); reduce_body Body;
        [exact (rule_case _ _ _ _ _ Prior Body)|discriminate].
Qed.

Lemma finish_kept old k s sig t :
  Sized old s ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) finish s = Ok (sig,t) ->
  Keep old (heap t).
Proof.
  intros [Prior [Low High]] Body. unfold finish in Body. reduce_body Body.
  rewrite invoke_from_run in Body.
  destruct (run AguaCheckerSourceProgram k "erec_alloc" [locals s 5] (heap s))
    as [[bases m]|err] eqn:Alloc; reduce_body Body; [|discriminate].
  destruct (fresh _ _ _ _ _ _ Prior Alloc) as [Next [Space _]].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "dind_copy" [hd (W 0) bases;locals s 0;locals s 5] m)
    as [[vs after]|err] eqn:Copy; reduce_body Body; [|discriminate].
  pose proof (copied _ _ _ _ _ _ _ _ Next Space Copy) as K.
  set (d := hd (W 0) bases) in *.
  destruct (bound (add d (W 2)) (words after (tier0 136))); reduce_body Body; [|discriminate].
  pose proof (AguaLEnvPromoteStores.write_after old after d _ 2 (locals s 2)
    K Space ltac:(lia) ltac:(lia)) as M.
  destruct (X64Words.eqb (locals s 1) (W 5)) eqn:Five; reduce_body Body.
  - assert (Enough : 8 <= U (locals s 5)) by (apply High; first [exact Five|reflexivity]).
    match type of Body with
    | context [if bound ?address ?array then _ else _] =>
        destruct (bound address array); reduce_body Body; [|discriminate]
    end.
    injection Body as Signal StateEq. subst sig t.
    exact (AguaLEnvPromoteStores.write_after old _ d _ 7 (locals s 4)
      M Space ltac:(lia) ltac:(lia)).
  - injection Body as Signal StateEq. subst sig t. exact M.
Qed.

Local Opaque choose finish.
Theorem record_keep old fuel src s values t :
  Keep old (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "ind_rec_copy" [src] s = Ok (values,t) ->
  Keep old (heap t).
Proof.
  intros Prior Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ record_code Run)
    as (sig & last & Body & _ & Final).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [body] in Body. unfold recordBody in Body. reduce_body Body.
  destruct (ld64 (heap s) (tier0 68) src) as [tag|err]; reduce_body Body; [|discriminate].
  destruct (ld64 (heap s) (tier0 68) (add src (W 3))) as [n|err] eqn:Count;
    reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "erec_alloc" [n] (heap s))
    as [[bases m]|err] eqn:Alloc; reduce_body Body; [|discriminate].
  destruct (fresh _ _ _ _ _ _ Prior Alloc) as [Next [Space Same]].
  destruct (ld64 m (tier0 68) (add src (W 2))) as [off|err]; reduce_body Body; [|discriminate].
  rewrite Same, Count in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "dind_copy" [hd (W 0) bases;off;n] m)
    as [[vs after]|err] eqn:Copy; reduce_body Body; [|discriminate].
  pose proof (copied _ _ _ _ _ _ _ _ Next Space Copy) as K.
  match type of Body with
  | context [step AguaCheckerSourceProgram ?recursor choose ?start] =>
      destruct (step AguaCheckerSourceProgram recursor choose start)
        as [[r middle]|err] eqn:Choice; cbn [bind] in Body; [|discriminate];
      destruct (chosen old k start r middle K Choice) as [NormalResult SizedResult]
  end.
  subst r. cbn [bind] in Body. rewrite Final.
  exact (finish_kept old k middle sig last SizedResult Body).
Qed.
End AguaLPendingIndRec.
Print Assumptions AguaLPendingIndRec.copy.
Print Assumptions AguaLPendingIndRec.record_keep.
