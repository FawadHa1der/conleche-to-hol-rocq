(** The class normal-form table is a vector of pointers. Each iteration
    first computes the new normal forms, then allocates thirteen words,
    copies nine fields, writes four and publishes only to the fresh vector. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLPendingIwRecPlan AguaLPendingIwRecCalls AguaLPendingBlockPrepare
  AguaLPendingIwRecRecord AguaLBce AguaLBceFacts AguaLBcePostContract AguaLBcePost
  AguaCheckerSourcePart010.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLPendingIwPrefix AguaLPendingIwRecPlan AguaLPendingIwRecCalls AguaLPendingBlockPrepare AguaLPendingIwRecRecord.
Module AguaLPendingIwRecNfs.

Lemma classes_nfs_code :
  lookup AguaCheckerSourceProgram "classes_nfs" = Some AguaCheckerSourceFn0342.
Proof. reflexivity. Qed.

Definition prelude := [
  (Assign 10%nat (Ld64 200%nat (Binary BAdd (Var 6%nat) (Var 9%nat))));
  (Call [11%nat;12%nat] "target_major_nfs" [(Var 0%nat);(Var 1%nat);(Var 2%nat);(Var 3%nat);(Ld64 200%nat (Binary BAdd (Var 10%nat) (Const (W 11))));(Ld64 200%nat (Binary BAdd (Var 10%nat) (Const (W 12))));(Ld64 200%nat (Binary BAdd (Var 10%nat) (Const (W 1))));(Ld64 200%nat (Binary BAdd (Var 10%nat) (Const (W 2))));(Ld64 200%nat (Binary BAdd (Var 10%nat) (Const (W 3))));(Ld64 200%nat (Binary BAdd (Var 10%nat) (Const (W 6))));(Ld64 200%nat (Binary BAdd (Var 10%nat) (Const (W 7))));(Var 4%nat);(Var 5%nat)])].
Definition copy := (While (Compare AguaL.Ult (Var 14%nat) (Const (W 9))) (Seq (St64 200%nat (Binary BAdd (Var 13%nat) (Var 14%nat)) (Ld64 200%nat (Binary BAdd (Var 10%nat) (Var 14%nat)))) (Assign 14%nat (Binary BAdd (Var 14%nat) (Const (W 1)))))).
Definition details := [
  (St64 200%nat (Binary BAdd (Var 13%nat) (Const (W 9))) (Var 11%nat));
  (St64 200%nat (Binary BAdd (Var 13%nat) (Const (W 10))) (Var 12%nat));
  (St64 200%nat (Binary BAdd (Var 13%nat) (Const (W 11))) (Ld64 200%nat (Binary BAdd (Var 10%nat) (Const (W 11)))));
  (St64 200%nat (Binary BAdd (Var 13%nat) (Const (W 12))) (Ld64 200%nat (Binary BAdd (Var 10%nat) (Const (W 12)))))].
Definition publish := (Seq (St64 200%nat (Binary BAdd (Var 8%nat) (Var 9%nat)) (Var 13%nat)) (Assign 9%nat (Binary BAdd (Var 9%nat) (Const (W 1))))).
Definition row := append_code prelude
  (Seq (Call [13%nat] "iw_alloc" [Const (W 13)])
  (Seq (Assign 14%nat (Const (W 0)))
  (Seq copy (append_code details publish)))).
Definition table := While (Compare AguaL.Ult (Var 9) (Var 7)) row.
Lemma table_body : body AguaCheckerSourceFn0342 =
  (Seq (Call [8%nat] "iw_alloc" [(Var 7%nat)]) (Seq (Assign 9%nat (Const (W 0))) (Seq table (Return [(Var 8%nat);(Var 7%nat)])))).
Proof. reflexivity. Qed.

Lemma checks : fits allowed (append_code prelude Skip) = true.
Proof. reflexivity. Qed.
Lemma writes : Forall (Field 13%nat 13) details.
Proof.
  unfold details.
  constructor. { right. right. exists 9, (Var 11%nat). split; [reflexivity|lia]. }
  constructor. { right. right. exists 10, (Var 12%nat). split; [reflexivity|lia]. }
  constructor. { right. right. exists 11, (Ld64 200%nat (Binary BAdd (Var 10%nat) (Const (W 11)))). split; [reflexivity|lia]. }
  constructor. { right. right. exists 12, (Ld64 200%nat (Binary BAdd (Var 10%nat) (Const (W 12)))). split; [reflexivity|lia]. }
  constructor.
Qed.
Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Lemma saved k c s sig t j :
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) c s = Ok (sig,t) ->
  ~ In j (AguaLBce.writes c) -> locals t j = locals s j.
Proof.
  intros Run Stable. exact (AguaLBcePostContract.post_locals
    (@AguaLBcePost.fsound_stepExec AguaCheckerSourceProgram k _ _ AguaLBce.empty _ _ Run
      (AguaLBceFacts.holds_empty s)) j Stable).
Qed.

Lemma stable_row k s sig t :
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) row s = Ok (sig,t) ->
  locals t 7%nat = locals s 7%nat /\ locals t 8%nat = locals s 8%nat.
Proof.
  intro Run. split; apply (saved _ _ _ _ _ _ Run);
    cbn [row prelude copy details publish append_code AguaLBce.writes List.app In]; intuition discriminate.
Qed.

Lemma stable_copy k s sig t :
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) copy s = Ok (sig,t) ->
  locals t 8%nat = locals s 8%nat /\ locals t 9%nat = locals s 9%nat /\
  locals t 13%nat = locals s 13%nat.
Proof.
  intro Run. repeat split; apply (saved _ _ _ _ _ _ Run);
    cbn [copy AguaLBce.writes List.app In]; intuition discriminate.
Qed.

Lemma copied k limit s sig t :
  limit <= top (heap s) -> limit <= U (locals s 13%nat) ->
  U (locals s 13%nat) + 13 < wordModulus ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) copy s = Ok (sig,t) ->
  sig = Normal /\ Preserved limit (heap s) (heap t).
Proof.
  revert s. induction k as [|k IH]; intros s Old Start Room Body.
  all: unfold copy in Body; reduce_body Body.
  all: destruct (U (locals s 14%nat) <? U (W 9)) eqn:Inside; reduce_body Body.
  2,4: injection Body as Signal Last; subst sig t;
    exact (conj eq_refl (weaken _ _ _ Old (refl _))).
  all: destruct (ld64 (heap s) (tier0 200) (add (locals s 10%nat) (locals s 14%nat)))
    as [x|err]; reduce_body Body; [|discriminate].
  all: destruct (bound (add (locals s 13%nat) (locals s 14%nat)) (words (heap s) (tier0 200)));
    reduce_body Body; [|discriminate].
  - rewrite exec_zero in Body. discriminate.
  - rewrite exec_unroll in Body. apply Z.ltb_lt in Inside.
    assert (Nine : U (W 9) = 9) by (rewrite U_W; reflexivity).
    pose proof (store limit (heap s) (add (locals s 13%nat) (locals s 14%nat)) x Old
      (address _ _ _ (W 9) Start ltac:(lia) Inside)) as Written.
    match type of Body with
    | step _ _ _ ?mid = _ => specialize (IH mid)
    end.
    cbn [heap locals setHeap setLoc Nat.eqb] in IH.
    destruct (IH (proj1 Written) Start Room Body) as [Done Later].
    exact (conj Done (join _ _ _ _ Written Later)).
Qed.

Lemma published k limit s sig t :
  limit <= top (heap s) -> limit <= U (add (locals s 8%nat) (locals s 9%nat)) ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) publish s = Ok (sig,t) ->
  sig = Normal /\ Preserved limit (heap s) (heap t).
Proof.
  intros Old Fresh Body. unfold publish in Body. reduce_body Body.
  destruct (bound (add (locals s 8%nat) (locals s 9%nat)) (words (heap s) (tier0 200)));
    reduce_body Body; [|discriminate].
  injection Body as Signal Last. subst sig t.
  exact (conj eq_refl (store _ _ _ (locals s 13%nat) Old Fresh)).
Qed.

Local Opaque copy.
Lemma fill k limit s sig t :
  Ready (Datatypes.S k) ->
  limit <= top (heap s) -> limit <= U (add (locals s 8%nat) (locals s 9%nat)) ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) row s = Ok (sig,t) ->
  sig = Normal /\ Preserved limit (heap s) (heap t).
Proof.
  intros Ready0 Old Fresh Body. unfold row in Body.
  destruct (separate_body _ _ prelude _ _ _ _ eq_refl Body) as (start & First & Rest).
  pose proof (weaken _ _ _ Old (step_sound allowed _ Ready0 _ _ _ _ checks First)) as Prefix.
  assert (Dest : locals start 8%nat = locals s 8%nat).
  { exact (proj2 (keeps _ _ (append_code prelude Skip) _ _ _ 8%nat eq_refl First)). }
  assert (Idx : locals start 9%nat = locals s 9%nat).
  { exact (proj2 (keeps _ _ (append_code prelude Skip) _ _ _ 9%nat eq_refl First)). }
  cbn [step evalArgs evalE bind] in Rest. rewrite invoke_from_run in Rest.
  destruct (run AguaCheckerSourceProgram k "iw_alloc" [W 13] (heap start))
    as [[ptr allocatedHeap]|err] eqn:Alloc; cbn [bind setLocs hd tl step evalE] in Rest; [|discriminate].
  destruct (allocated _ _ _ _ _ Alloc) as (Grow & Base & Fit & _).
  assert (Size : U (W 13) = 13) by (rewrite U_W; reflexivity).
  pose proof (weaken _ _ _ (proj1 Prefix) Grow) as New.
  assert (Lower : limit <= U (hd (W 0) ptr)).
  { rewrite Base. exact (proj1 Prefix). }
  assert (Room : U (hd (W 0) ptr) + 13 < wordModulus) by lia.
  destruct (bind_ok Rest) as [[flag after] [Run Later]].
  match type of Run with
  | step _ _ _ ?beginState = _ =>
      destruct (copied k limit beginState flag after (proj1 New) Lower Room Run) as [Done Copy]
  end.
  subst flag. cbn [bind] in Later.
  destruct (stable_copy _ _ _ _ Run) as (D & I & P).
  cbn [heap locals setHeap setLoc Nat.eqb] in D,I,P.
  destruct (separate_body _ _ details publish _ _ _ eq_refl Later) as (mid & Init & Last).
  pose proof (fields k limit 13%nat 13 details after Normal mid Ready0 eq_refl writes
    (proj1 Copy) ltac:(rewrite P; exact Lower) ltac:(rewrite P; exact Room) Init) as Fixed.
  assert (Safe : limit <= U (add (locals mid 8%nat) (locals mid 9%nat))).
  { rewrite (proj2 (keeps _ _ (append_code details Skip) _ _ _ 8%nat eq_refl Init)),
      (proj2 (keeps _ _ (append_code details Skip) _ _ _ 9%nat eq_refl Init)), D, I, Dest, Idx. exact Fresh. }
  destruct (published k limit mid sig t (proj1 Fixed) Safe Last) as [Signal Publish].
  exact (conj Signal (join _ _ _ _ Prefix (join _ _ _ _ New
    (join _ _ _ _ Copy (join _ _ _ _ Fixed Publish))))).
Qed.

Local Opaque row.
Lemma loop k limit s sig t :
  Ready (Datatypes.S k) -> limit <= top (heap s) -> limit <= U (locals s 8%nat) ->
  U (locals s 8%nat) + U (locals s 7%nat) < wordModulus ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) table s = Ok (sig,t) ->
  Preserved limit (heap s) (heap t).
Proof.
  revert s. induction k as [|k IH]; intros s Ready0 Old Start Room Body.
  all: unfold table in Body; cbn [step evalC evalE evalCmp bind] in Body.
  all: destruct (U (locals s 9%nat) <? U (locals s 7%nat)) eqn:Inside; cbn [bind] in Body.
  2,4: injection Body as Signal Last; subst t; exact (weaken _ _ _ Old (refl _)).
  all: destruct (bind_ok Body) as [[flag mid] [Run Rest]].
  all: apply Z.ltb_lt in Inside.
  all: destruct (fill _ _ _ _ _ Ready0 Old (address _ _ _ _ Start Room Inside) Run)
    as [Done Write]; subst flag; cbn [bind] in Rest.
  - rewrite exec_zero in Rest. discriminate.
  - rewrite exec_unroll in Rest. destruct (stable_row _ _ _ _ Run) as [N D].
    exact (join _ _ _ _ Write (IH mid (earlier _ Ready0) (proj1 Write)
      ltac:(rewrite D; exact Start) ltac:(rewrite D,N; exact Room) Rest)).
Qed.

Local Opaque table.
Theorem classes fuel args m vs t :
  Ready fuel -> run AguaCheckerSourceProgram fuel "classes_nfs" args m = Ok (vs,t) ->
  Grows m t.
Proof.
  intros Ready0 Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ classes_nfs_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & _ & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll,table_body in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "iw_alloc" ?ps ?heap0] =>
      destruct (run prog fk "iw_alloc" ps heap0) as [[ptr next]|err] eqn:Alloc;
        reduce_body Body; [|discriminate]
  end.
  destruct (allocated _ _ _ _ _ Alloc) as (Grow & Base & Fit & _).
  assert (Start : top m <= U (hd (W 0) ptr)) by lia.
  assert (Room : U (hd (W 0) ptr) + U (localsInit args 7%nat) < wordModulus).
  { rewrite Base. exact Fit. }
  match type of Body with
  | context [step ?p ?e table ?mid] =>
      destruct (step p e table mid) as [[r after]|err] eqn:Walk;
        cbn [bind] in Body; [|discriminate];
      pose proof (loop k (top m) mid r after Ready0 (proj1 Grow) Start Room Walk) as Kept
  end.
  destruct r; reduce_body Body; injection Body as Signal Last; subst last;
    apply (f_equal heap) in Final; cbn [heap] in Final; subst t;
    exact (join _ _ _ _ Grow Kept).
Qed.

End AguaLPendingIwRecNfs.
Print Assumptions AguaLPendingIwRecNfs.copied
  AguaLPendingIwRecNfs.fill
  AguaLPendingIwRecNfs.classes.
