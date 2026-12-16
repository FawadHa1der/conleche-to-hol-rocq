(** A local reservation proof only concerns paths to the store.
    In particular the loop body may fail and no end-to-end successful
    return is assumed. Calls may mutate either tier of the pool. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLBce AguaLBceFacts AguaLBcePostContract AguaLBcePost AguaLCapacityWords
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLFrontPoolAppendFrame
  AguaLFrontPoolRoom AguaLProtectedControlCell AguaLPendingPoolTrim
  AguaLPendingSliceSingle AguaLPendingSliceCopies AguaLPendingSliceBounds
  AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLBceFacts AguaLBcePostContract AguaLBcePost AguaLCapacityWords
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLFrontPoolAppendFrame
  AguaLFrontPoolRoom AguaLProtectedControlCell AguaLPendingSliceSingle
  AguaLPendingSliceCopies AguaLPendingSliceBounds.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingSliceGuards.
Local Notation P := AguaCheckerSourceProgram.
Definition Write c s :=
  forall b d x y,
    c = St64 1 (Const (W 0)) (Binary BAdd b d) ->
    evalE b s = Ok x -> evalE d s = Ok y ->
    Capacity (heap s) -> Reserved (heap s) x y.
Fixpoint Safe k c s {struct c} : Prop :=
  match c with
  | Seq a b => Safe k a s /\ forall mid,
      step P (exec P (Nat.pred k)) a s = Ok (Normal,mid) -> Safe k b mid
  | Ite _ a b => Safe k a s /\ Safe k b s
  | While _ a => clean a = true
  | St64 _ _ _ => Write c s
  | _ => True
  end.
Lemma silent k c s : clean c = true -> Safe k c s.
Proof.
  revert s. induction c as [|x e|a i e|a i e|a IHa b IHb|cond a IHa b IHb|cond a IH|
    |es|ys f args|e|g e|a t i e|d i src r n|d i src r n|x src i e classes|a t i e];
    intros s Good; cbn [clean] in Good; cbn [Safe]; try exact I; try discriminate Good.
  - apply andb_true_iff in Good as [A B]. split; [exact (IHa s A)|].
    intros t _. exact (IHb t B).
  - apply andb_true_iff in Good as [A B]. exact (conj (IHa s A) (IHb s B)).
  - exact Good.
Qed.
Definition readers f := existsb (String.eqb f)
  ["nat_limb";"nat_trim";"mac_hi";"add_carry";"sub_borrow";
   "div_add";"div_sub";"div_shl1";"div_step"].
Lemma closed : ControlClosed (W 0) readers P.
Proof. apply control_program_closed. vm_compute. reflexivity. Qed.
Definition protected xs c := clean c && controlSafeb (W 0) readers c &&
  forallb (fun j => unwritten j c) xs.
Definition free m := sub (len64 m (tierA 0 (poolTier (poolTop m)))) (poolIndex (poolTop m)).
Definition Room s := locals s 4 = poolTop (heap s) /\ U (locals s 5) <= U (free (heap s)).
Local Opaque AguaCheckerSourceProgram W U add sub set64 exec invoke X64Words.eqb.
Lemma fits m n : Capacity m -> U n <= U (free m) -> PoolRoom m (poolTop m) n.
Proof.
  intros [Small [Here _]] Space.
  pose proof (pool_small_selected _ (poolTier (poolTop m)) Small) as Cap.
  unfold free in Space. unfold Active in Here. unfold PoolRoom.
  rewrite sub_unsigned,observed_length_fit in Space by (unfold wordModulus;lia).
  rewrite Z.mod_small in Space by (pose proof (pool_index_bound (poolTop m));
    unfold wordModulus;lia). lia.
Qed.
Lemma transfer k c s t xs :
  protected xs c = true ->
  step P (exec P k) c s = Ok (Normal,t) ->
  (forall j, In j xs -> locals t j = locals s j) /\
  poolTop (heap t) = poolTop (heap s) /\ free (heap t) = free (heap s).
Proof.
  unfold protected. intros Clean Run.
  apply andb_true_iff in Clean as [Both Keep]. apply andb_true_iff in Both as [_ Ctrl].
  pose proof (@fsound_stepExec P k c s AguaLBce.empty Normal t Run (holds_empty s)) as Post.
  assert (Top : poolTop (heap t) = poolTop (heap s)).
  { rewrite <- exec_unroll in Run.
    exact (exec_control_preserved _ _ _ _ closed c s Normal t Ctrl Run). }
  split.
  - rewrite forallb_forall in Keep. intros j Member.
    exact (post_locals Post j (outside _ _ (Keep j Member))).
  - split; [exact Top|]. unfold free,len64. rewrite Top,(proj2 (post_sizes Post) _). reflexivity.
Qed.
Lemma ordinary k xs c s : protected xs c = true -> Safe k c s.
Proof.
  unfold protected. intros H. apply andb_true_iff in H as [H _].
  apply andb_true_iff in H as [H _]. exact (silent k c s H).
Qed.
Lemma group k a b c s :
  Safe k (Seq (Seq a b) c) s -> Safe k (Seq a (Seq b c)) s.
Proof.
  intros [[A B] C]. split;[exact A|]. intros t Left. split;[exact (B t Left)|].
  intros u Right. apply C. cbn [step]. rewrite Left. exact Right.
Qed.
Lemma after k c t s :
  clean c = true ->
  (forall u, step P (exec P (Nat.pred k)) c s = Ok (Normal,u) -> Safe k t u) ->
  Safe k (Seq c t) s.
Proof. intros Clean Next. exact (conj (silent k c s Clean) Next). Qed.
Lemma after_guard k cond c s :
  (evalC cond s = Ok false -> Safe k c s) ->
  Safe k (Seq (Ite cond (Stop (Const (W 0))) Skip) c) s.
Proof.
  intro Next. apply after; [reflexivity|]. intros t Run.
  destruct (eligible _ _ _ _ Run) as [Eq Test]. subst t. exact (Next Test).
Qed.
Lemma publish k s : Room s ->
  Safe k (Seq (St64 1 (Const (W 0)) (Binary BAdd (Var 4) (Var 5))) (Return [Var 5])) s.
Proof.
  intros [Top Guard]. split; [|intros;exact I].
  intros b d x y Eq A B Cap. injection Eq as L R. subst b d.
  cbn [evalE] in A,B. injection A as X. injection B as Y. subst x y.
  rewrite Top. exact (conj eq_refl (fits _ _ Cap Guard)).
Qed.
Lemma trim k s t e n :
  locals s 4 = poolTop (heap s) ->
  evalE e s = Ok n -> U n <= U (free (heap s)) ->
  step P (exec P k) (Call [5%nat] "nat_trim" [Var 4;e]) s = Ok (Normal,t) -> Room t.
Proof.
  intros Top Value Guard Run. cbn [step evalArgs evalE bind] in Run.
  rewrite Value in Run. cbn [bind] in Run.
  destruct (invoke P (exec P k) "nat_trim" [locals s 4;n] s)
    as [[vs mid]|err] eqn:Trim; cbn [bind] in Run; [|discriminate].
  destruct (AguaLPendingPoolTrim.trim _ _ _ _ _ _ Trim) as [Same Short]. subst mid.
  injection Run as Eq. subst t. split; [exact Top|]. exact (Z.le_trans _ _ _ Short Guard).
Qed.
End AguaLPendingSliceGuards.
