(** Follow one literal install_decl_step through install_step and the
    optional enqueue. The PEND words here are physical words. Reading
    the promoted group at its pointer is a separate obligation. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaMemory AguaLArrayWrites
  AguaCheckerSourceProgram AguaCheckerInstallDeclGuard AguaLInstallStepSuffix
  AguaLPendingPush AguaLPendingProgram AguaLPendingMarker AguaLPendingAppendCall AguaLPendingAppend
  AguaLPendingDecode AguaLPendingReads AguaLPendingSome AguaLPendingSomeFrame.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaMemory AguaLArrayWrites
  AguaLPendingAppend AguaLPendingDecode AguaLPendingReads AguaLPendingSomeFrame.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingOriginStep.

Local Opaque AguaCheckerSourceProgram exec invoke W U readWord set64.

Definition Stored m j g i v :=
  nth_error (records m) (3*j) = Some g /\
  nth_error (records m) (3*j+1) = Some i /\
  nth_error (records m) (3*j+2) = Some v.

Definition Prefix m t :=
  forall j g i v, j < pendCount m -> Stored m j g i v -> Stored t j g i v.

Definition Same m t := pendCount t = pendCount m /\ records t = records m.

Definition Issued k i v next nt group s values done g :=
  exists fuel tables grown pointers promoted pushed copiedValues copied droppedValues dropped,
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "is_some" [i;v;next;nt;group] s = Ok (values,done) /\
    k = Datatypes.S fuel /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
      "tbl_grown" [nt] (AguaLPendingSome.afterGrowth (heap s) i v next nt group) = Ok (tables,grown) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
      "promote_vg" [group;next] (setLocs grown [6%nat] tables) = Ok (pointers,promoted) /\
    g = hd (W 0) pointers /\ pendCount (heap promoted) = pendCount (heap s) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
      "pend_push" [g;i;v] (setLocs promoted [8%nat] pointers) = Ok ([W 0],pushed) /\
    heap pushed = pendPushMem (heap promoted) g i v /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
      "promote_new" [AguaLPendingSome.growth v next;hd (W 0) tables;next;W 0]
      (setLocs pushed [7%nat] [W 0]) = Ok (copiedValues,copied) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
      "scratch_drop" [] (setLocs copied [7%nat] copiedValues) = Ok (droppedValues,dropped) /\
    heap done = heap dropped.

Definition Enqueued fuel i v s values last g :=
  exists k counts counted flushes flushed scratch opened results action replies done,
    fuel = Datatypes.S k /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "tbl_cnt" [] (State (heap s) (localsInit [i;v])) = Ok (counts,counted) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "flush_caches" [] (setLocs counted [2%nat] counts) = Ok (flushes,flushed) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "scratch_enter" [] (setLocs flushed [6%nat] flushes) = Ok (scratch,opened) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "install_step_go" [i;v] (setLocs opened [6%nat] scratch) = Ok (results,action) /\
    locals last = locals s /\
    values = [hd (W 0) results] /\
    heap last = heap done /\
    X64Words.eqb (hd (W 0) (tl results)) (W 0) = false /\
    Same (heap s) (heap action) /\
    Issued k i v (hd (W 0) results) (hd (W 0) counts) (hd (W 0) (tl (tl results)))
      (setLocs action [3%nat;4%nat;5%nat] results) replies done g.

Definition Deferred fuel i v s values last g :=
  exists k guardStart checked middle actionStart returned done,
    fuel = Datatypes.S k /\ heap guardStart = heap s /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "and_pin_ok" [i] guardStart = Ok (checked,middle) /\
    hd (W 0) checked <> W 0 /\ heap actionStart = heap middle /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "install_step" [i;v] actionStart = Ok (returned,done) /\
    values = [hd (W 0) returned] /\ heap last = heap done /\
    Same (heap s) (heap actionStart) /\
    Enqueued k i v actionStart returned done g.

(** The witness is indexed by the exact enclosing invocation. *)
Definition Effect m t i v (witness : word -> Prop) :=
  Prefix m t /\
  (pendCount t = pendCount m \/
   (pendCount t = Datatypes.S (pendCount m) /\
    exists g, Stored t (pendCount m) g i v /\ witness g)).

Lemma preserved m t i v P : Same m t -> Effect m t i v P.
Proof.
  intros [Count Array]. split; [|left; exact Count].
  intros j a b c _ Old. unfold Stored. rewrite Array. exact Old.
Qed.

Lemma before m s t i v (P Q : word -> Prop) :
  Same m s -> Effect s t i v P -> (forall g, P g -> Q g) -> Effect m t i v Q.
Proof.
  intros [Count Array] [Keep Last] Link. split.
  - intros j a b c Bound Old. apply Keep; [rewrite Count; exact Bound|].
    unfold Stored. rewrite Array. exact Old.
  - rewrite Count in Last. destruct Last as [Eq|[Next (g & Read & Trace)]].
    + left. exact Eq.
    + right. split; [exact Next|]. exists g. exact (conj Read (Link g Trace)).
Qed.

Lemma same_trans m s t : Same m s -> Same s t -> Same m t.
Proof.
  intros [C A] [D B]. exact (conj (eq_trans D C) (eq_trans B A)).
Qed.

Local Lemma earlier (a : list word) p x n :
  n < p -> nth_error (setAt a p x) n = nth_error a n.
Proof.
  intro Lt. rewrite nth_setAt, (proj2 (Nat.eqb_neq n p) ltac:(lia)). reflexivity.
Qed.

Local Lemma slot (a : list word) p x :
  p < List.length a -> nth_error (setAt a p x) p = Some x.
Proof.
  intro InRange. rewrite nth_setAt, Nat.eqb_refl.
  destruct (nth_error a p) eqn:Read; [reflexivity|].
  apply nth_error_None in Read. lia.
Qed.

Lemma write m t g i v :
  let n := pendCount m in
  let a := records m in
  3*n+2 < List.length a ->
  records t = setAt (setAt (setAt a (3*n) g) (3*n+1) i) (3*n+2) v ->
  Prefix m t /\ Stored t n g i v.
Proof.
  intros n a Room Array. split.
  - intros j p q r Inside Old. unfold Stored. rewrite Array.
    change (j < n) in Inside. repeat rewrite earlier by lia. exact Old.
  - unfold Stored. rewrite Array. split.
    + rewrite earlier by lia. rewrite earlier by lia. apply slot. lia.
    + split.
      * rewrite earlier by lia. apply slot. rewrite setAt_length. lia.
      * apply slot. rewrite !setAt_length. exact Room.
Qed.

Lemma some_effect k i v next nt group s values done :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "is_some" [i;v;next;nt;group] s = Ok (values,done) ->
  Effect (heap s) (heap done) i v (Issued k i v next nt group s values done).
Proof.
  intro SomeCall.
  destruct (AguaLPendingSome.execution _ _ _ _ _ _ _ _ _ SomeCall)
    as [_ [_ (fuel & tables & grown & pointers & promoted & pushed & copies & copied &
      drops & dropped & Fuel & Table & Promote & Push & Memory & Copy & Drop & Final)]].
  destruct (unchanged_call "tbl_grown" _ _ _ _ _ eq_refl Table) as [C0 A0].
  destruct (unchanged_call "promote_vg" _ _ _ _ _ eq_refl Promote) as [C1 A1].
  destruct (unchanged_call "promote_new" _ _ _ _ _ eq_refl Copy) as [_ A2].
  destruct (unchanged_call "scratch_drop" _ _ _ _ _ eq_refl Drop) as [_ A3].
  assert (Start : heap (AguaLPendingSome.afterGrowth (heap s) i v next nt group) = heap s).
  { unfold AguaLPendingSome.afterGrowth. destruct (Z.leb (U v) (U next)); reflexivity. }
  cbn [setLocs setLoc heap] in C1, A1, A2, A3.
  rewrite Start in C0, A0. rewrite C0 in C1. rewrite A0 in A1.
  destruct (@invoke_body _ _ _ AguaLPendingPush.pushFunction _ _ _ _
    AguaLPendingMarker.source_push Push) as (sig & last & Body & _).
  destruct (AguaLPendingAppendCall.execution _ _ _ _ _ _ _ _ Body)
    as (_ & _ & Guard & Room & _).
  cbn [setLocs setLoc heap] in Guard, Room.
  pose proof (appended_words (heap promoted) (hd (W 0) pointers) i v Guard) as Written.
  change (3 * pendCount (heap promoted) + 2 < List.length (records (heap promoted))) in Room.
  assert (Raw : records (heap done) = records (pendPushMem (heap promoted) (hd (W 0) pointers) i v)).
  { rewrite Final, A3, A2, Memory. reflexivity. }
  destruct (write (heap promoted) (heap done) (hd (W 0) pointers) i v Room
    (eq_trans Raw Written)) as [Keep Entry].
  eapply (before (heap s) (heap promoted) (heap done) i v
    (Issued k i v next nt group s values done) _ (conj C1 A1)); [|intros g Trace; exact Trace].
  split; [exact Keep|]. right. rewrite C1. split.
  - exact (proj1 (some_call _ _ _ _ _ _ _ _ _ SomeCall)).
  - exists (hd (W 0) pointers). rewrite C1 in Entry. split; [exact Entry|].
    exists fuel,tables,grown,pointers,promoted,pushed,copies,copied,drops,dropped.
    split; [exact SomeCall|]. split; [exact Fuel|]. split; [exact Table|].
    split; [exact Promote|]. split; [reflexivity|]. split; [exact C1|].
    split; [exact Push|]. split; [exact Memory|]. exact (conj Copy (conj Drop Final)).
Qed.

Lemma step_effect fuel i v s values last :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "install_step" [i;v] s = Ok (values,last) ->
  Effect (heap s) (heap last) i v (Enqueued fuel i v s values last).
Proof.
  intro Call.
  destruct (AguaLInstallStepSuffix.execution _ _ _ _ _ _ Call)
    as (k & counts & counted & flushes & flushed & scratch & opened & results &
        action & replies & done & Fuel & Count & Flush & Scratch & Go & Locals & Values & Final & Branch).
  assert (Frame : Same (heap s) (heap action)).
  { apply (same_trans _ (heap counted)).
    - exact (unchanged_call "tbl_cnt" _ _ _ _ _ eq_refl Count).
    - apply (same_trans _ (heap flushed)).
      + exact (unchanged_call "flush_caches" _ _ _ _ _ eq_refl Flush).
      + apply (same_trans _ (heap opened)).
        * exact (unchanged_call "scratch_enter" _ _ _ _ _ eq_refl Scratch).
        * exact (unchanged_call "install_step_go" _ _ _ _ _ eq_refl Go). }
  assert (Result : forall Q, Effect (heap s) (heap done) i v Q ->
    Effect (heap s) (heap last) i v Q).
  { intros Q Run. rewrite Final. exact Run. }
  apply Result. destruct Branch as [[_ SkipCall]|[Flag SaveCall]].
  - apply preserved. apply (same_trans _ (heap action) _ Frame).
    exact (unchanged_call "is_none" _ _ _ _ _ eq_refl SkipCall).
  - apply (before _ _ _ _ _ _ _ Frame (some_effect _ _ _ _ _ _ _ _ _ SaveCall)).
    intros g Push.
    exists k,counts,counted,flushes,flushed,scratch,opened,results,action,replies,done.
    split; [exact Fuel|]. split; [exact Count|]. split; [exact Flush|].
    split; [exact Scratch|]. split; [exact Go|]. split; [exact Locals|].
    split; [exact Values|]. split; [exact Final|]. exact (conj Flag (conj Frame Push)).
Qed.

Theorem declaration fuel i v s values last :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "install_decl_step" [i;v] s = Ok (values,last) ->
  Effect (heap s) (heap last) i v (Deferred fuel i v s values last).
Proof.
  intro Call.
  destruct (checker_install_decl_guard _ _ _ _ _ _ Call)
    as (k & guardStart & checked & middle & actionStart & returned & done &
        Fuel & Start & Guard & Passed & Middle & Install & Values & Final & _).
  assert (Frame : Same (heap s) (heap actionStart)).
  { rewrite Middle, <- Start. exact (unchanged_call "and_pin_ok" _ _ _ _ _ eq_refl Guard). }
  pose proof (step_effect _ _ _ _ _ _ Install) as Step.
  rewrite <- Final in Step.
  apply (before _ _ _ _ _ _ _ Frame Step).
  intros g Saved.
  exists k,guardStart,checked,middle,actionStart,returned,done.
  split; [exact Fuel|]. split; [exact Start|]. split; [exact Guard|].
  split; [exact Passed|]. split; [exact Middle|]. split; [exact Install|].
  split; [exact Values|]. split; [exact Final|]. exact (conj Frame Saved).
Qed.

End AguaLPendingOriginStep.
Print Assumptions AguaLPendingOriginStep.declaration.
