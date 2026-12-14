(** Hide the code bytes from the logical data machine. All successful
    memory effects of that machine check ownership before any write.
    The physical machine is therefore free to expose these bytes for
    instruction fetch, even across calls and overlapping data stores. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words X64.
Import X64Words X64.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64CodeOverlay.

Definition Overlay (image logical physical : memory) :=
  forall q, match image q with
  | Some b => logical q = None /\ physical q = Some b
  | None => logical q = physical q
  end.
Definition mask (image physical : memory) : memory :=
  fun q => match image q with Some _ => None | None => physical q end.
Definition hidden (image : memory) (d : data) := setMem d (mask image (dmem d)).
Definition DataOverlay (image : memory) (s t : data) :=
  regs s = regs t /\ status s = status t /\ zmms s = zmms t /\ Overlay image (dmem s) (dmem t).
Definition StateOverlay (image : memory) (s t : state) :=
  pc s = pc t /\ DataOverlay image (machine s) (machine t).
Definition LoadedImage (image physical : memory) :=
  forall q b, image q = Some b -> physical q = Some b.

Lemma hidden_overlay image physical :
  LoadedImage image (dmem physical) -> DataOverlay image (hidden image physical) physical.
Proof.
  intro Loaded. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  intro q. change (dmem (hidden image physical)) with (mask image (dmem physical)).
  unfold mask. destruct (image q) as [b|] eqn:Cell; [|reflexivity].
  split; [reflexivity|exact (Loaded q b Cell)].
Qed.

Lemma overlay_loaded image m n : Overlay image m n -> LoadedImage image n.
Proof. intros H a b C. specialize (H a). rewrite C in H. exact (proj2 H). Qed.

Lemma overlay_extends image m n : Overlay image m n ->
  forall a b, m a = Some b -> n a = Some b.
Proof.
  intros H a b Read. specialize (H a). destruct (image a) as [c|].
  - destruct H as [Empty _]. congruence.
  - now rewrite <- H.
Qed.

Lemma overlay_load image n m m' a x :
  Overlay image m m' -> load n m a = Some x -> load n m' a = Some x.
Proof.
  intro Frame. revert a x. induction n as [|n IH]; intros a x Read; [exact Read|].
  cbn [load] in Read |- *. destruct (m a) as [b|] eqn:Cell; [|discriminate].
  destruct (load n m (add a (W 1))) as [v|] eqn:Rest; [|discriminate].
  rewrite (overlay_extends _ _ _ Frame a b Cell), (IH _ _ Rest). exact Read.
Qed.

Lemma overlay_put image m m' a old b : Overlay image m m' -> m a = Some old ->
  Overlay image (putByte m a b) (putByte m' a b).
Proof.
  intros H Owned q. specialize (H q). unfold putByte.
  destruct (eqb q a) eqn:Same; [|exact H]. apply eqb_spec in Same. subst q.
  destruct (image a); [destruct H as [Empty _]; congruence|reflexivity].
Qed.

(** The original load checks even the bytes written last. For the store
    induction we only need the tail to remain readable, not to have the
    same value. This avoids assumptions on sizes and address wraparound. *)
Lemma put_keeps_readable n m a p b x :
  load n m a = Some x -> exists y, load n (putByte m p b) a = Some y.
Proof.
  revert a x. induction n as [|n IH]; intros a x Read; [exists 0; reflexivity|].
  cbn [load] in Read |- *. destruct (m a) as [c|] eqn:Cell; [|discriminate].
  destruct (load n m (add a (W 1))) as [v|] eqn:Rest; [|discriminate].
  destruct (IH _ _ Rest) as [y Load]. rewrite Load.
  unfold putByte. destruct (eqb a p); [|rewrite Cell]; eexists; reflexivity.
Qed.

Lemma overlay_store image n m m' a old value :
  Overlay image m m' -> load n m a = Some old ->
  Overlay image (store n m a value) (store n m' a value).
Proof.
  revert m m' a old value. induction n as [|n IH]; intros m m' a old value Frame Read.
  - exact Frame.
  - cbn [load] in Read. destruct (m a) as [b|] eqn:Cell; [|discriminate].
    destruct (load n m (add a (W 1))) as [v|] eqn:Rest; [|discriminate].
    destruct (put_keeps_readable n m _ a (B value) v Rest) as [tail ReadTail].
    cbn [store]. eapply IH; [exact (overlay_put _ _ _ _ _ _ Frame Cell)|exact ReadTail].
Qed.

Lemma overlay_reg image s t r v :
  DataOverlay image s t -> DataOverlay image (setReg s r v) (setReg t r v).
Proof.
  intros [R [F [V M]]]. unfold DataOverlay. cbn [setReg regs status zmms dmem].
  rewrite R. auto.
Qed.
Lemma overlay_flags image s t f :
  DataOverlay image s t -> DataOverlay image (setFlags s f) (setFlags t f).
Proof. intros [R [_ [V M]]]. unfold DataOverlay. cbn [setFlags regs status zmms dmem]. auto. Qed.
Lemma overlay_address image s t a :
  DataOverlay image s t -> addr s a = addr t a.
Proof. intros [R _]. unfold addr. now rewrite R. Qed.
Lemma overlay_shift_count image s t c :
  DataOverlay image s t -> shiftCount s c = shiftCount t c.
Proof. intros [R _]. unfold shiftCount. now rewrite R. Qed.

End X64CodeOverlay.
Print Assumptions X64CodeOverlay.overlay_load.
Print Assumptions X64CodeOverlay.overlay_store.
