(** For every UTF-8 arm the checked source offset subtracts the
    full tier base. Work modulo 2^64 first, so a wrap at the final
    byte does not alter the lower bound. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaHandleBitOps AguaLArenaMemory
  AguaLFrontUtf8Code AguaLFrontUtf8ReadResult AguaLFrontUtf8PoolCursor
  AguaLPendingMissScope AguaLPendingSliceSingle AguaLPendingTempListAfterFrontierOffsets
  AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaHandleBitOps AguaLArenaMemory
  AguaLFrontUtf8Code AguaLFrontUtf8ReadResult AguaLFrontUtf8PoolCursor
  AguaLPendingTempListAfterFrontierOffsets.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterFrontierUtf8.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U add sub exec invoke set64.
Definition Ready s := exists top count,
  top = poolTop (heap s) /\ locals s 3 = add top count /\
  locals s 4 = poolTier top /\ locals s 5 = utf8Base top /\
  U (poolIndex top) + U count < 1099511627776.
Lemma byte_position s i : 0 <= i <= 3 -> Ready s -> Position (Var 4) (utf8Index i) s.
Proof.
  intros Limit (top & amount & Top & Addr & Tier & Shift & Sum) u x Tag Index _.
  change (Ok (locals s 4) = Ok u) in Tag. injection Tag as A. subst u.
  assert (Eq : sub (add (locals s 3) (W i)) (locals s 5) = x).
  { unfold utf8Index in Index. destruct (Z.eqb i 0) eqn:Zero.
    - apply Z.eqb_eq in Zero. subst i. rewrite add_zero.
      change (Ok (sub (locals s 3) (locals s 5)) = Ok x) in Index. now injection Index.
    - change (Ok (sub (add (locals s 3) (W i)) (locals s 5)) = Ok x) in Index.
      now injection Index. }
  subst x. rewrite <- Top,Tier,Addr,Shift. split;[reflexivity|].
  pose proof (pool_index_bound top). pose proof (U_range amount).
  rewrite sub_unsigned,add_unsigned,Zminus_mod_idemp_l,(pool_slice_add_unsigned _ _ Sum),
    utf8_pool_base,(word_constant_value i) by (unfold wordModulus;lia).
  rewrite Z.mod_small by (unfold wordModulus;lia). lia.
Qed.
Lemma one_byte k i v tail s : 0 <= i <= 3 ->
  (forall t, Ready t -> Scope k tail t) -> Ready s -> Scope k (Seq (utf8Byte i v) tail) s.
Proof.
  intros Limit Next Start. split;[exact (byte_position _ _ Limit Start)|]. intros t Run.
  apply Next. destruct Start as (top & amount & Top & Addr & Tier & Shift & Sum).
  cbn [utf8Byte step] in Run.
  destruct (bind_ok Run) as [u [_ A]]. destruct (bind_ok A) as [x [_ B]].
  destruct (bind_ok B) as [data [_ Store]].
  destruct (bound x (words (heap s) (tierA 0 u))) eqn:Room;[|discriminate Store].
  injection Store as E. subst t. exists top,amount. split.
  - unfold poolTop. cbn [setHeap heap]. rewrite read_word_set64_other by discriminate. exact Top.
  - exact (conj Addr (conj Tier (conj Shift Sum))).
Qed.
Lemma guard k i tail s : (forall t, Ready t -> Scope k tail t) ->
  Ready s -> Scope k (Seq (utf8Guard i) tail) s.
Proof.
  intros Next Start. split;[apply quiet;reflexivity|]. intros t Run.
  unfold utf8Guard in Run. rewrite (AguaLPendingSliceSingle.stopped _ _ _ _ _ Run).
  exact (Next _ Start).
Qed.
Lemma arm k test yes tail s : AguaLPendingMissScope.exits yes = true ->
  (forall t, Ready t -> Scope k yes t) ->
  (forall t, Ready t -> Scope k tail t) ->
  Ready s -> Scope k (Seq (Ite test yes Skip) tail) s.
Proof.
  intros Done Head Next Start. split;[split;[exact (Head _ Start)|exact I]|].
  intros t Run. cbn [step] in Run. destruct (bind_ok Run) as [b [_ Chosen]]. destruct b.
  - exact (False_rect _ (AguaLPendingMissScope.no_normal _ _ _ _ Done Chosen)).
  - injection Chosen as Eq. subst t. exact (Next _ Start).
Qed.
Lemma arm1 k s : Ready s -> Scope k utf8Arm1 s.
Proof.
  intro Start. unfold utf8Arm1. apply guard;[|exact Start]. intros a A.
  apply one_byte;[lia| |exact A]. intros b B.
  exact I.
Qed.
Lemma arm2 k s : Ready s -> Scope k utf8Arm2 s.
Proof.
  intro Start. unfold utf8Arm2. apply guard;[|exact Start]. intros a A.
  apply one_byte;[lia| |exact A]. intros b B.
  apply one_byte;[lia| |exact B]. intros c C.
  exact I.
Qed.
Lemma arm3 k s : Ready s -> Scope k utf8Arm3 s.
Proof.
  intro Start. unfold utf8Arm3. apply guard;[|exact Start]. intros a A.
  apply one_byte;[lia| |exact A]. intros b B.
  apply one_byte;[lia| |exact B]. intros c C.
  apply one_byte;[lia| |exact C]. intros d D.
  exact I.
Qed.
Lemma arm4 k s : Ready s -> Scope k utf8Arm4 s.
Proof.
  intro Start. unfold utf8Arm4. apply guard;[|exact Start]. intros a A.
  apply one_byte;[lia| |exact A]. intros b B.
  apply one_byte;[lia| |exact B]. intros c C.
  apply one_byte;[lia| |exact C]. intros d D.
  apply one_byte;[lia| |exact D]. intros e E.
  exact I.
Qed.
Theorem emitter k s : Base s -> Scope k (body exactUtf8Put) s.
Proof.
  intros [Top Space]. cbn [body exactUtf8Put utf8PutBody].
  split;[exact I|]. intros a A. cbn [step evalE bind] in A. injection A as E. subst a.
  split;[exact I|]. intros b B. cbn [step evalE bind] in B. injection B as F. subst b.
  split;[exact I|]. intros c C. cbn [step evalE bind] in C. injection C as G. subst c.
  apply arm;[reflexivity|exact (arm1 k)| |].
  - intros t Start. apply arm;[reflexivity|exact (arm2 k)| |exact Start].
    intros u Again. apply arm;[reflexivity|exact (arm3 k)|exact (arm4 k)|exact Again].
  - exists (locals s 0),(locals s 1).
    exact (conj Top (conj eq_refl (conj eq_refl (conj eq_refl Space)))).
Qed.
End AguaLPendingTempListAfterFrontierUtf8.
Print Assumptions AguaLPendingTempListAfterFrontierUtf8.byte_position
  AguaLPendingTempListAfterFrontierUtf8.emitter.
