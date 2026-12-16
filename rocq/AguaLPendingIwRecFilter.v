(** The matching constructor filter writes one output per accepted
    input. The number of outputs never exceeds the input position. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLPendingIwRecCalls
  AguaCheckerSourcePart007.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLPendingIwPrefix AguaLPendingIwRecCalls.
Module AguaLPendingIwRecFilter.

Lemma class_ctor_of_nfs_code :
  lookup AguaCheckerSourceProgram "class_ctor_of_nfs" = Some AguaCheckerSourceFn0253.
Proof. reflexivity. Qed.
Definition collect :=
  (While (Compare AguaL.Ult (Var 4%nat) (Var 1%nat))
    (Seq (Assign 5%nat (Ld64 200%nat (Binary BAdd (Var 0%nat) (Var 4%nat))))
    (Seq (Ite (Compare AguaL.Eq (Ld64 200%nat (Var 5%nat)) (Var 2%nat))
    (Seq (St64 200%nat (Binary BAdd (Var 3%nat) (Var 6%nat)) (Var 5%nat)) (Assign 6%nat (Binary BAdd (Var 6%nat) (Const (W 1))))) Skip) (Assign 4%nat (Binary BAdd (Var 4%nat) (Const (W 1))))))).
Lemma collect_body : body AguaCheckerSourceFn0253 =

    (Seq (Call [3%nat] "iw_alloc" [(Var 1%nat)])
    (Seq (Assign 4%nat (Const (W 0)))
    (Seq (Assign 6%nat (Const (W 0)))
    (Seq collect (Return [(Var 3%nat);(Var 6%nat)]))))).
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Lemma loop k limit s sig t :
  limit <= top (heap s) -> limit <= U (locals s 3%nat) ->
  U (locals s 3%nat) + U (locals s 1%nat) < wordModulus ->
  U (locals s 6%nat) <= U (locals s 4%nat) ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) collect s = Ok (sig,t) ->
  Preserved limit (heap s) (heap t).
Proof.
  revert s. induction k as [|k IH]; intros s Bound Start Room Count Body.
  all: unfold collect in Body; reduce_body Body.
  all: destruct (U (locals s 4%nat) <? U (locals s 1%nat)) eqn:Inside; reduce_body Body.
  2,4: injection Body as Signal Last; subst t; exact (weaken _ _ _ Bound (refl _)).
  all: destruct (ld64 (heap s) (tier0 200) (add (locals s 0%nat) (locals s 4%nat)))
    as [row|err]; reduce_body Body; [|discriminate].
  all: destruct (ld64 (heap s) (tier0 200) row) as [key|err]; reduce_body Body; [|discriminate].
  all: destruct (X64Words.eqb key (locals s 2%nat)); reduce_body Body.
  1,3: destruct (bound (add (locals s 3%nat) (locals s 6%nat)) (words (heap s) (tier0 200)));
    reduce_body Body; [|discriminate].
  1,2: rewrite exec_zero in Body; discriminate.
  all: rewrite exec_unroll in Body; apply Z.ltb_lt in Inside.
  all: pose proof (U_range (locals s 1%nat)).
  all: match type of Body with
  | step _ _ _ ?mid = _ => specialize (IH mid)
  end.
  all: cbn [heap locals setHeap setLoc Nat.eqb] in IH.
  - pose proof (store limit (heap s) (add (locals s 3%nat) (locals s 6%nat)) row Bound
      (address _ _ (locals s 6%nat) _ Start Room ltac:(lia))) as Write.
    exact (join _ _ _ _ Write (IH (proj1 Write) Start Room
      ltac:(rewrite !offset by lia; lia) Body)).
  - exact (IH Bound Start Room ltac:(rewrite offset by lia; lia) Body).
Qed.

Local Opaque collect.
Theorem filter fuel xs n key m vs t :
  run AguaCheckerSourceProgram fuel "class_ctor_of_nfs" [xs;n;key] m = Ok (vs,t) ->
  Grows m t.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ class_ctor_of_nfs_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & _ & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll,collect_body in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "iw_alloc" ?ps ?heap0] =>
      destruct (run prog fk "iw_alloc" ps heap0) as [[ptr next]|err] eqn:Alloc;
        reduce_body Body; [|discriminate]
  end.
  destruct (allocated _ _ _ _ _ Alloc) as (Grow & Base & Safe & Bump).
  assert (Start : top m <= U (hd (W 0) ptr)) by lia.
  assert (Room : U (hd (W 0) ptr) + U n < wordModulus) by lia.
  match type of Body with
  | context [step ?p ?e collect ?mid] =>
      destruct (step p e collect mid) as [[r after]|err] eqn:Walk;
        cbn [bind] in Body; [|discriminate];
      pose proof (loop k (top m) mid r after (proj1 Grow) Start Room
        (Z.le_refl (U (W 0))) Walk) as Kept
  end.
  destruct r; reduce_body Body; injection Body as Signal Last; subst last;
    apply (f_equal heap) in Final; cbn [heap] in Final; subst t;
    exact (join _ _ _ _ Grow Kept).
Qed.

End AguaLPendingIwRecFilter.
Print Assumptions AguaLPendingIwRecFilter.loop
  AguaLPendingIwRecFilter.filter.
