(** Decompose the real worker boundaries into the concrete scratch reset and
    a frame for all nineteen arena stores. CTL[24..25,42..47] may change
    at entry. No claim is made about old scratch records remaining live. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays
  AguaLArenaSlots AguaLArenaStoreReadFrame AguaLArenaScratchResetCode
  AguaLArenaScratchResetMemory AguaLArenaScratchResetInvoke AguaLArenaScratchResetFrame
  AguaLArenaScratchResetPoolAccess AguaLArenaScratchResetEpoch AguaLArenaScratchResetNameFrame AguaLArenaScratchResetSlices
  AguaLArenaScratchResetNameControl AguaLArenaMemoLayout AguaLArenaMemoClearCode
  AguaLArenaMemoClearInvoke AguaLArenaMemoClearFrame AguaLPendingLqReset
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays
  AguaLArenaSlots AguaLArenaStoreReadFrame AguaLArenaScratchResetCode
  AguaLArenaScratchResetMemory AguaLArenaScratchResetInvoke AguaLArenaScratchResetFrame
  AguaLArenaScratchResetPoolAccess AguaLArenaScratchResetEpoch AguaLArenaScratchResetNameFrame AguaLArenaScratchResetSlices
  AguaLArenaScratchResetNameControl AguaLArenaMemoLayout AguaLArenaMemoClearCode
  AguaLArenaMemoClearInvoke AguaLArenaMemoClearFrame AguaLPendingLqReset.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingGraphBoundary.

Definition Protected i := U i < 24 \/ 26 <= U i < 42 \/ U i = 62.
Record Frame m t : Prop := {
  size : List.length (words t (tier0 1)) = List.length (words m (tier0 1));
  control : forall i, Protected i -> readWord t (tier0 1) i = readWord m (tier0 1) i;
  arrays : forall a, a <> tier0 1 -> words t a = words m a
}.

Lemma compose m t u : Frame m t -> Frame t u -> Frame m u.
Proof.
  intros [A B C] [D E F]. constructor.
  - exact (eq_trans D A).
  - intros i P. exact (eq_trans (E i P) (B i P)).
  - intros a H. exact (eq_trans (F a H) (C a H)).
Qed.

Lemma low i : U i < 24 -> Protected i.
Proof. now left. Qed.
Lemma generation : Protected (W 62).
Proof. right. right. reflexivity. Qed.
Lemma mode : Protected (W 1).
Proof. left. reflexivity. Qed.
Lemma counter c t : U t < 2 -> Protected (add (countAddress (constructorSchema c)) t).
Proof.
  intro T. destruct (tier_small_cases t T) as [ -> | -> ]; destruct c;
    unfold Protected; vm_compute; intuition discriminate.
Qed.
Lemma stores m t : Frame m t -> forall c, StoreReadFrame (constructorSchema c) m t.
Proof.
  intros [A B C] c. constructor.
  - exact A.
  - exact (B _ generation).
  - exact (B _ mode).
  - intros u Uu. apply B. exact (counter _ u Uu).
  - intro u. split; apply C; intro Same; apply (f_equal arr) in Same;
      cbn [arr tierA tier0] in Same; destruct c; discriminate.
Qed.

Lemma flag m f : bound (W 62) (words m (tier0 1)) = true ->
  readWord (scratchResetMemory m f) (tier0 1) (W 1) = f.
Proof.
  intro Ctl. unfold scratchResetMemory,scratchTailMemory.
  rewrite scratch_top_other_control by (vm_compute;discriminate).
  unfold scratchMemoryA. rewrite scratch_zero_ctl_read by
    (apply scratch_counts_apart;vm_compute;reflexivity).
  assert (Room : bound (W 1) (words (set64 (scratchPreMemory m) (tier0 1) (W 62)
    (add (readWord (scratchPreMemory m) (tier0 1) (W 62)) scratchEpochStep)) (tier0 1)) = true).
  { unfold bound. rewrite size_set64,scratch_pre_sizes.
    apply scratch_ctl_small_index; [lia|exact Ctl]. }
  rewrite read_word_set64,X64Words.eqb_refl,Room. reflexivity.
Qed.

Lemma reset_count m f c :
  count (constructorSchema c) (scratchResetMemory m f) (W 0) = count (constructorSchema c) m (W 0).
Proof.
  unfold count. rewrite add_zero. destruct c.
  all: cbn [constructorSchema countAddress]; apply scratch_reset_other_control;
    [discriminate|discriminate|discriminate|apply scratch_counts_apart;vm_compute;reflexivity].
Qed.

Lemma reset_empty m f c : bound (W 62) (words m (tier0 1)) = true ->
  count (constructorSchema c) (scratchResetMemory m f) (W 1) = W 0.
Proof.
  intro Ctl. unfold count. destruct c.
  all: match goal with |- readWord _ _ ?i = _ =>
    let index := eval vm_compute in (U i) in
    change (readWord (scratchResetMemory m f) (tier0 1) (W index) = W 0);
    apply scratch_reset_control_zero;
    [unfold scratchCounts;repeat (first [left;reflexivity|right])|lia|exact Ctl] end.
Qed.

Lemma reset_array m f a : a <> 1%nat -> a <> 62%nat ->
  words (scratchResetMemory m f) (tierA a (W 0)) = words m (tierA a (W 0)).
Proof.
  intros One Top. apply (proj2 (proj2 (proj2 (scratch_reset_frame m f)))).
  - intro Same. apply (f_equal arr) in Same. exact (One Same).
  - intro Same. apply (f_equal arr) in Same. exact (Top Same).
  - intros sa _ Same. apply (f_equal hi) in Same. discriminate.
Qed.

Definition Stable m t :=
  (forall c, count (constructorSchema c) t (W 0) = count (constructorSchema c) m (W 0)) /\
  (forall a, a <> 1%nat -> a <> 62%nat ->
    words t (tierA a (W 0)) = words m (tierA a (W 0))) /\
  (forall u, words t (tierA 0 u) = words m (tierA 0 u)).
Definition Reset m f t :=
  bound (W 62) (words m (tier0 1)) = true /\ Frame (scratchResetMemory m f) t.

Lemma stable m f t : Reset m f t ->
  readWord t (tier0 1) (W 1) = f /\ Stable m t.
Proof.
  intros [Room F]. split.
  - rewrite (control _ _ F _ mode). apply flag. exact Room.
  - split.
    + intro c. rewrite (read_frame_count _ _ _ (stores _ _ F c) (W 0) eq_refl).
      apply reset_count.
    + split.
      * intros a One Top. rewrite (arrays _ _ F).
        -- apply reset_array; assumption.
        -- intro Same. apply (f_equal arr) in Same. exact (One Same).
      * intro u. rewrite (arrays _ _ F) by discriminate. apply scratch_reset_pool_array.
Qed.

Definition Clear (p : string * Z) :=
  lookup AguaCheckerSourceProgram (fst p) = Some (exactMemoClear (MemoSchema 0 (W (snd p)))) /\
  ~ Protected (W (snd p)) /\ ~ Protected (add (W (snd p)) (W 1)).
Definition flushCalls := List.app clearsBefore (("lq_clear",116)::clearsAfter).
Local Ltac clears :=
  repeat (apply Forall_cons; [unfold Clear; split; [reflexivity|unfold Protected; vm_compute; intuition discriminate]|]);
  apply Forall_nil.
Lemma enter_clears : Forall Clear clearsEnter.
Proof. unfold clearsEnter. clears. Qed.
Lemma flush_clears : Forall Clear flushCalls.
Proof. unfold flushCalls,clearsBefore,clearsAfter. cbn [List.app]. clears. Qed.

Local Opaque AguaCheckerSourceProgram invoke W U add mul set64 memoClearMemory scratchResetMemory.
Lemma cleared k name index s ws t :
  Clear (name,index) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    name [] s = Ok (ws,t) -> Frame (heap s) (heap t).
Proof.
  intros [Lookup [First Second]] Call.
  destruct (memo_clear_invoke AguaCheckerSourceProgram name (MemoSchema 0 (W index))
    k s ws t Lookup Call) as (_ & Last & _).
  subst t. cbn [heap setHeap]. constructor.
  - apply memo_clear_size.
  - intros i P. apply memo_clear_other_control.
    + intro E. apply First. subst i. exact P.
    + intro E. apply Second. subst i. exact P.
  - intros a Different. apply memo_clear_arrays. exact Different.
Qed.

Lemma chain k xs s sig t :
  Forall Clear xs ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    (clearing xs finish) s = Ok (sig,t) -> Frame (heap s) (heap t).
Proof.
  intro Safe. revert s. induction Safe as [|[name index] rest Head Tail IH]; intros s Run.
  - cbn [clearing finish step evalArgs evalE bind] in Run. injection Run as Signal Same.
    subst t. constructor; intros; reflexivity.
  - change (step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      (Seq (Call [0%nat] name []) (clearing rest finish)) s = Ok (sig,t)) in Run.
    cbn [step evalArgs bind] in Run.
    destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) name [] s)
      as [[ws middle]|err] eqn:Call; cbn [bind] in Run; [|discriminate].
    exact (compose _ (heap middle) _ (cleared _ _ _ _ _ _ Head Call)
      (IH (setLocs middle [0%nat] ws) Run)).
Qed.

Theorem flushed fuel s values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "flush_caches" [] s = Ok (values,t) -> Frame (heap s) (heap t).
Proof.
  intro Call. destruct (@invoke_body _ _ _ _ _ _ _ _ flush_code Call)
    as (sig & last & Body & _ & Final).
  subst t. destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  exact (chain k flushCalls (State (heap s) (localsInit [])) sig last flush_clears Body).
Qed.

Theorem entry fuel s values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "scratch_enter" [] s = Ok (values,t) -> Reset (heap s) (W 1) (heap t).
Proof.
  intro Call. destruct (@invoke_body _ _ _ _ _ _ _ _ enter_code Call)
    as (sig & last & Body & _ & Final).
  subst t. destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [body enterBody step evalE evalArgs bind] in Body.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "scratch_reset" [W 1] (State (heap s) (localsInit [])))
    as [[ws after]|err] eqn:ResetCall; cbn [bind] in Body; [|discriminate].
  pose proof (chain k clearsEnter (setLocs after [0%nat] ws) sig last enter_clears Body) as F.
  destruct (scratch_reset_success _ _ _ _ _ _ reset_code ResetCall) as (_ & Last & Room).
  subst after. exact (conj Room F).
Qed.

Theorem enter fuel s values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "scratch_enter" [] s = Ok (values,t) ->
  readWord (heap t) (tier0 1) (W 1) = W 1 /\ Stable (heap s) (heap t).
Proof. intro Run. exact (stable _ _ _ (entry _ _ _ _ Run)). Qed.

Theorem dropped fuel s values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "scratch_drop" [] s = Ok (values,t) ->
  exists m, Frame (heap s) m /\ bound (W 62) (words m (tier0 1)) = true /\
    heap t = scratchResetMemory m (W 0).
Proof.
  intro Call. destruct (@invoke_body _ _ _ _ _ _ _ _ drop_code Call)
    as (sig & last & Body & _ & Final).
  subst t. destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [body dropBody step evalE evalArgs bind] in Body.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "flush_caches" [] (State (heap s) (localsInit [])))
    as [[ws after]|err] eqn:Flush; cbn [step evalE evalArgs bind] in Body; [|discriminate].
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "scratch_reset" [W 0] (setLocs after [0%nat] ws))
    as [[rs completed]|err] eqn:ResetCall;
    cbn [finish step evalE evalArgs bind] in Body; [|discriminate].
  injection Body as Signal Same. subst last.
  destruct (scratch_reset_success _ _ _ _ _ _ reset_code ResetCall) as (_ & Last & Room).
  subst completed. exists (heap after). exact (conj (flushed _ _ _ _ Flush) (conj Room eq_refl)).
Qed.

End AguaLPendingGraphBoundary.
Print Assumptions AguaLPendingGraphBoundary.enter AguaLPendingGraphBoundary.dropped
  AguaLPendingGraphBoundary.reset_empty AguaLPendingGraphBoundary.stores.
