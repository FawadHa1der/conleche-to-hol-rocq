(** Both shift paths publish register 5, including the early zero cases.
    Keep the machine return length together with the final cursor. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaPool AguaLArenaSlots AguaLFrontIdGet AguaLRuntimeSequenceControl
  AguaLPendingScratchPool AguaLPendingPoolShift
  AguaCheckerSourceProgram AguaLEnvPromoteCv AguaLPendingPoolLoop
  AguaLPendingPoolTrim AguaLPendingPoolMul AguaLPendingWorkerLimb AguaLPendingTailMul
  AguaCheckerSourcePart034.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaPool AguaLArenaSlots AguaLFrontIdGet AguaLRuntimeSequenceControl
  AguaLPendingScratchPool AguaLPendingPoolShift.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTailShift.
Local Notation P := AguaCheckerSourceProgram.

Local Notation Exact := AguaLPendingTailMul.Exact.
Local Opaque AguaCheckerSourceProgram exec run invoke ld64 W U add sub set64 len64 bound X64Words.eqb.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs bind heap locals localsInit nth
       setHeap setLocs setLoc Nat.eqb hd tl negb] in H.
Lemma published k s sig t :
  locals s 4 = poolTop (heap s) ->
  U (poolIndex (poolTop (heap s))) + U (locals s 5) <= capacity (heap s) ->
  step P (exec P k) publish s = Ok (sig,t) -> Upper (heap s) -> Exact (heap s) (retVal sig) (heap t).
Proof.
  intros Base Fits Run Small. unfold publish in Run. reduce_body Run.
  destruct (bound (W 0) (words (heap s) (tier0 1))) eqn:Slot; reduce_body Run; [|discriminate].
  injection Run as Signal Final. subst sig t. cbn [retVal heap setHeap]. rewrite Base.
  change (capacity (heap s) < 1099511627776) in Small.
  exact (proj2 (AguaLPendingWorkerLimb.release (heap s) (locals s 5) ltac:(lia) Slot)).
Qed.
Lemma trimmed k left s sig t :
  locals s 4 = poolTop (heap s) ->
  U (poolIndex (poolTop (heap s))) + U (lengthOf left s) <= capacity (heap s) ->
  step P (exec P k) (Seq (trimCall left) publish) s = Ok (sig,t) ->
  Upper (heap s) -> Exact (heap s) (retVal sig) (heap t).
Proof.
  intros Base Fits Run.
  assert (Size : evalE (total left) s = Ok (lengthOf left s)) by (destruct left;reflexivity).
  unfold trimCall in Run. cbn [step evalArgs evalE bind] in Run.
  rewrite Size in Run. cbn [bind] in Run.
  destruct (invoke P (exec P k) "nat_trim" [locals s 4;lengthOf left s] s)
    as [[vs mid]|err] eqn:Trim; cbn [bind] in Run; [|discriminate].
  destruct (AguaLPendingPoolTrim.trim _ _ _ _ _ _ Trim) as [Same Short]. subst mid.
  refine (published k (setLoc s 5 (hd (W 0) vs)) sig t Base _ Run).
  cbn [heap locals setLoc Nat.eqb]. lia.
Qed.
Lemma writeLoop k left work s sig t :
  AguaLPendingPoolLoop.compatible 11 saved work = true ->
  locals s 11 = W 1 -> locals s 4 = poolTop (heap s) ->
  U (poolIndex (poolTop (heap s))) + U (lengthOf left s) <= capacity (heap s) ->
  step P (exec P k) (Seq work (Seq (trimCall left) publish)) s = Ok (sig,t) ->
  Upper (heap s) -> Exact (heap s) (retVal sig) (heap t).
Proof.
  intros Clean Tier Base Fits Run Small. cbn [step] in Run.
  destruct (bind_ok Run) as [[out mid] [Loop Tail]].
  destruct (AguaLPendingPoolLoop.loop k 11 saved work s out mid Loop Clean Tier)
    as (Signal & Loc & Top & Cap & Low). subst out.
  unfold AguaLPendingTailMul.Exact. rewrite <- Top.
  refine (trimmed k left mid sig t _ _ Tail _).
  - rewrite (Loc 4%nat ltac:(unfold saved;cbn;auto)),Top. exact Base.
  - rewrite Top,Cap. unfold lengthOf.
      rewrite (Loc 6%nat ltac:(unfold saved;cbn;auto 6)),
        (Loc 1%nat ltac:(unfold saved;cbn;auto)),(Loc 5%nat ltac:(unfold saved;cbn;auto)).
      exact Fits.
  - change (capacity (heap mid) < 1099511627776). rewrite Cap. exact Small.
Qed.
Local Lemma reorder p k a b c d e f s :
  step p k (Seq (Seq a (Seq b (Seq c (Seq d e)))) f) s =
  step p k (Seq (Seq (Seq (Seq a b) c) d) (Seq e f)) s.
Proof.
  cbn [step].
  destruct (step p k a s) as [[sa u]|err]; [destruct sa; cbn [bind]; try reflexivity|reflexivity].
  destruct (step p k b u) as [[sb v]|err]; [destruct sb; cbn [bind]; try reflexivity|reflexivity].
  destruct (step p k c v) as [[sc w]|err]; [destruct sc; cbn [bind]; try reflexivity|reflexivity].
  destruct (step p k d w) as [[sd t]|err]; [destruct sd; reflexivity|reflexivity].
Qed.
Lemma writeLeft k a b c s sig t :
  AguaLPendingPoolLoop.compatible 11 saved (Seq (Seq (Seq a (Assign 8 (Const (W 0)))) b) c) = true ->
  locals s 11 = W 1 -> locals s 4 = poolTop (heap s) ->
  U (poolIndex (poolTop (heap s))) + U (lengthOf true s) <= capacity (heap s) ->
  step P (exec P k) (Seq (leftLoop a b c) publish) s = Ok (sig,t) ->
  Upper (heap s) -> Exact (heap s) (retVal sig) (heap t).
Proof.
  intros Clean Tier Base Fits Run. unfold leftLoop in Run.
  rewrite reorder in Run.
  exact (writeLoop k true _ s sig t Clean Tier Base Fits Run).
Qed.
Lemma writeRight k a s sig t :
  AguaLPendingPoolLoop.compatible 11 saved a = true ->
  locals s 11 = W 1 -> locals s 4 = poolTop (heap s) ->
  U (poolIndex (poolTop (heap s))) + U (lengthOf false s) <= capacity (heap s) ->
  step P (exec P k) (Seq (rightLoop a) publish) s = Ok (sig,t) ->
  Upper (heap s) -> Exact (heap s) (retVal sig) (heap t).
Proof.
  intros Clean Tier Base Fits Run. unfold rightLoop in Run.
  rewrite runtime_sequence_associate in Run.
  exact (writeLoop k false a s sig t Clean Tier Base Fits Run).
Qed.
Local Opaque leftLoop rightLoop publish.
Local Ltac begin_shift m H :=
  unfold init,amount,guard,room in H; reduce_body H;
  let Read := fresh "Read" in let base := fresh "base" in let At := fresh "At" in
  destruct (ld64 m (tier0 1) (W 0)) as [base|err] eqn:Read; reduce_body H; [|discriminate H];
  pose proof (front_id_ld64 _ _ _ _ Read) as At;
  change (poolTop m = base) in At; subst base.
Local Ltac get_amount m c d H :=
  destruct (X64Words.eqb d (W 1)); reduce_body H;
  [lazymatch type of H with
   | context[ld64 m ?arr ?off] =>
      destruct (ld64 m arr off) as [w|err]; reduce_body H; [|discriminate H]
   end|].
Local Ltac zero_case k m r last H Small Hot :=
  match type of H with
  | step _ _ publish ?s = _ =>
    let Fits := fresh "Fits" in
    assert (Fits : U (poolIndex (poolTop m)) + U (W 0) <= capacity m)
      by (rewrite zero_unsigned,Z.add_0_r; exact (proj2 Hot));
    exact (published k s r last eq_refl Fits H Small)
  end.
Local Ltac left_case k m r last H Small Hot Clean :=
  let First := fresh "First" in let Second := fresh "Second" in let Fits := fresh "Fits" in
  lazymatch type of H with
  | context[U ?available <=? U ?n] =>
    destruct (U available <=? U n) eqn:First; reduce_body H; [discriminate H|];
    apply Z.leb_gt in First;
    lazymatch type of H with
    | context[U ?remaining <? U ?p] =>
      destruct (U remaining <? U p) eqn:Second;
      reduce_body H; [discriminate H|]; apply Z.ltb_ge in Second;
      pose proof (leftRoom m n p Small Hot First Second) as Fits
    end
  end;
  lazymatch type of H with
  | context[step _ _ (leftLoop ?a ?b ?c) ?s] =>
    exact (writeLeft k a b c s r last Clean (proj1 Hot) eq_refl Fits H Small)
  end.
Theorem shl k a b c d m vs t : run P k "nat_shl" [a;b;c;d] m = Ok (vs,t) -> Upper m -> High m -> Exact m vs t.
Proof.
  intros Run Small Hot.
  destruct (@invoke_body _ _ _ _ _ _ _ _ leftCodeAt (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run))
    as (r & last & Body & Values & Last). destruct k as [|k]; [rewrite exec_zero in Body;discriminate Body|].
  injection Last as Eq. subst t vs.
  destruct leftShape as (u & v & w0 & Layout & Clean).
  rewrite Layout,exec_unroll in Body. unfold leftCode in Body. begin_shift m Body.
  destruct (X64Words.eqb b (W 0)); reduce_body Body; [zero_case k m r last Body Small Hot|].
  destruct (U (W 1) <? U d); reduce_body Body; [discriminate Body|].
  get_amount m c d Body; left_case k m r last Body Small Hot Clean.
Qed.
Local Ltac right_case k m r last H Small Hot Clean :=
  let Space := fresh "Space" in let Fits := fresh "Fits" in
  lazymatch type of H with
  | context[U ?p <? U ?n] => destruct (U p <? U n)
  end; reduce_body H; [|zero_case k m r last H Small Hot];
  lazymatch type of H with
  | context[U ?available <? U ?n] =>
    destruct (U available <? U n) eqn:Space; reduce_body H; [discriminate H|];
    apply Z.ltb_ge in Space; pose proof (AguaLPendingPoolMul.room m n Small Hot Space) as Fits
  end;
  lazymatch type of H with
  | context[ld64 m ?arr ?off] =>
    destruct (ld64 m arr off) as [val|err]; reduce_body H; [|discriminate H]
  end;
  lazymatch type of H with
  | context[step _ _ (rightLoop ?a) ?s] =>
    exact (writeRight k a s r last Clean (proj1 Hot) eq_refl Fits H Small)
  end.
Theorem shr k a b c d m vs t : run P k "nat_shr" [a;b;c;d] m = Ok (vs,t) -> Upper m -> High m -> Exact m vs t.
Proof.
  intros Run Small Hot.
  destruct (@invoke_body _ _ _ _ _ _ _ _ rightCodeAt (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run))
    as (r & last & Body & Values & Last). destruct k as [|k]; [rewrite exec_zero in Body;discriminate Body|].
  injection Last as Eq. subst t vs.
  destruct rightShape as (u & Layout & Clean).
  rewrite Layout,exec_unroll in Body. unfold rightCode in Body. begin_shift m Body.
  destruct (U d <? U (W 2)); reduce_body Body.
  - get_amount m c d Body; right_case k m r last Body Small Hot Clean.
  - destruct (U (W 144115188075855872) <=? U b); reduce_body Body; [discriminate Body|].
    zero_case k m r last Body Small Hot.
Qed.
End AguaLPendingTailShift.
