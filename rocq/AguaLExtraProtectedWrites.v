(** Checked constructor-store write effects through arbitrary source loops
    and calls. Every allowed callee is checked against its actual body. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceLoads AguaLBceState AguaLProtectedIndex AguaLArenaExtraProtectedMemory.
Import ListNotations X64Words AguaL AguaLBceLoads AguaLBceState AguaLProtectedIndex AguaLArenaExtraProtectedMemory.
Set Implicit Arguments.
Module AguaLExtraProtectedWrites.
Fixpoint extraStoreWrites ra sa ex ca calls command := match command with
  | St64 a index _=>Nat.eqb a 1 && counterIndex ca index
  | St64T a _ _ _=>Nat.eqb a ra || Nat.eqb a sa || Nat.eqb a ex
  | Seq a b | Ite _ a b=>extraStoreWrites ra sa ex ca calls a && extraStoreWrites ra sa ex ca calls b
  | While _ a=>extraStoreWrites ra sa ex ca calls a
  | Call _ name _=>calls name
  | Skip | Assign _ _ | Break | Return _ | Stop _ | Scan8 _ _ _ _ _=>true
  | _=>false end.
Definition ExtraStoreProgram ra sa ex ca calls (p:program) := forall name fd,
  calls name=true -> lookup p name=Some fd -> extraStoreWrites ra sa ex ca calls (body fd)=true.
Definition ExtraStoreSound ra sa ex ca calls (k:stmt->state->result (signal*state)) :=
  forall command s r t,extraStoreWrites ra sa ex ca calls command=true -> k command s=Ok (r,t) ->
    ExtraStoreFrame ra sa ex ca (heap s) (heap t).
Lemma invoke_extra_store_frame ra sa ex ca calls p k name args s values t :
  ExtraStoreProgram ra sa ex ca calls p -> ExtraStoreSound ra sa ex ca calls k -> calls name=true ->
  invoke p k name args s=Ok (values,t) -> ExtraStoreFrame ra sa ex ca (heap s) (heap t).
Proof.
  intros Program Sound Allowed Run; unfold invoke in Run.
  destruct (lookup p name) as [fd|] eqn:Lookup; [|discriminate].
  destruct (bind_ok Run) as [[r last] [Body Result]]; inversion Result; subst values t.
  exact (Sound _ _ _ _ (Program name fd Allowed Lookup) Body).
Qed.
Theorem step_extra_store_frame ra sa ex ca calls p k : ra<>1%nat -> sa<>1%nat -> ex<>1%nat ->
  ExtraStoreProgram ra sa ex ca calls p -> ExtraStoreSound ra sa ex ca calls k -> ExtraStoreSound ra sa ex ca calls (step p k).
Proof.
  intros R S E Program Sound command; induction command as
    [|x e|a i e|a i e|c IHc d IHd|b c IHc d IHd|b c IHc|
     |es|xs name args|e|g e|a tier i e|dest di source si n|dest di source si n|x source i e classes|a tier i e];
    intros s r t Checked Run; cbn [extraStoreWrites] in Checked; cbn [step] in Run; try discriminate.
  - inversion Run; subst; apply extra_store_frame_refl.
  - destruct (bind_ok Run) as [v [Value Result]]; inversion Result; subst; apply extra_store_frame_refl.
  - apply andb_true_iff in Checked as [Array IndexChecked]; apply Nat.eqb_eq in Array; subst a.
    destruct (bind_ok Run) as [j [Index Rest]]; destruct (bind_ok Rest) as [v [Value Result]].
    destruct (bound j (words (heap s) (tier0 1))); [|discriminate].
    inversion Result; subst; apply extra_store_frame_counter; eapply counter_index_eval; eauto.
  - apply andb_true_iff in Checked as [C D].
    destruct (bind_ok Run) as [[sig mid] [First Rest]].
    pose proof (IHc _ _ _ C First) as Frame; destruct sig.
    + eapply extra_store_frame_trans; [exact Frame|apply IHd with (r:=r); assumption].
    + inversion Rest; subst; exact Frame.
    + inversion Rest; subst; exact Frame.
  - apply andb_true_iff in Checked as [C D].
    destruct (bind_ok Run) as [value [Condition Branch]]; destruct value;
      [apply IHc with (r:=r)|apply IHd with (r:=r)]; assumption.
  - destruct (bind_ok Run) as [value [Condition Branch]]; destruct value.
    + destruct (bind_ok Branch) as [[sig mid] [Body Rest]].
      pose proof (IHc _ _ _ Checked Body) as Frame; destruct sig.
      * eapply extra_store_frame_trans; [exact Frame|apply Sound with (command:=While b c) (r:=r); assumption].
      * inversion Rest; subst; exact Frame.
      * inversion Rest; subst; exact Frame.
    + inversion Branch; subst; apply extra_store_frame_refl.
  - inversion Run; subst; apply extra_store_frame_refl.
  - destruct (bind_ok Run) as [values [Values Result]]; inversion Result; subst; apply extra_store_frame_refl.
  - destruct (bind_ok Run) as [values [Args Rest]]; destruct (bind_ok Rest) as [[rs mid] [Call Result]].
    inversion Result; subst; rewrite setLocs_heap.
    exact (@invoke_extra_store_frame ra sa ex ca calls p k name values s rs mid Program Sound Checked Call).
  - destruct (bind_ok Run) as [v [Value Impossible]]; discriminate.
  - rewrite !orb_true_iff in Checked; destruct Checked as [[Array|Array]|Array]; apply Nat.eqb_eq in Array;
      destruct (bind_ok Run) as [u [Tier Rest0]]; destruct (bind_ok Rest0) as [j [Index Rest1]];
      destruct (bind_ok Rest1) as [v [Value Result]];
      destruct (bound j (words (heap s) (tierA a u))); try discriminate;
      inversion Result; subst; apply extra_store_frame_tier; auto.
  - destruct (bind_ok Run) as [vi [Index Rest]]; destruct (bind_ok Rest) as [ve [End Result]].
    destruct ((U vi <=? U ve)%Z && (U ve <=? Z.of_nat (List.length (src8 (heap s) source)))%Z); [|discriminate].
    inversion Result; subst; apply extra_store_frame_refl.
Qed.
Theorem exec_extra_store_frame ra sa ex ca calls p fuel : ra<>1%nat -> sa<>1%nat -> ex<>1%nat ->
  ExtraStoreProgram ra sa ex ca calls p -> ExtraStoreSound ra sa ex ca calls (exec p fuel).
Proof.
  intros R S E Program; induction fuel as [|fuel IH]; [intros c s r t Checked Run; discriminate|].
  apply step_extra_store_frame; assumption.
Qed.
Theorem call_extra_store_frame ra sa ex ca calls p fuel name args s values t :
  ra<>1%nat -> sa<>1%nat -> ex<>1%nat -> ExtraStoreProgram ra sa ex ca calls p -> calls name=true ->
  invoke p (exec p fuel) name args s=Ok (values,t) -> ExtraStoreFrame ra sa ex ca (heap s) (heap t).
Proof.
  intros R S E Program Allowed Run; exact (@invoke_extra_store_frame ra sa ex ca calls p (exec p fuel) name args s values t
    Program (@exec_extra_store_frame ra sa ex ca calls p fuel R S E Program) Allowed Run).
Qed.
Print Assumptions call_extra_store_frame.
End AguaLExtraProtectedWrites.
