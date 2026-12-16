(** Follow the actual shift padding, sweep, carry, trim and publication.
    Even when a shift skips all data stores, publishing the new cursor
    preserves the prior pool contents. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaSlots AguaLArenaPoolAddress
  AguaLFrontIdGet AguaLEnvPromoteCv AguaLRuntimeSequenceControl
  AguaLPendingScratchPool AguaLPendingPoolLoop AguaLPendingPoolTrim AguaLPendingPoolShift
  AguaLPendingWorkerLimbLoop AguaLPendingWorkerLimbFill AguaLPendingWorkerLimbMac
  AguaLPendingWorkerLimbSweep AguaLPendingWorkerPoolPrefix
  AguaCheckerSourceProgram AguaCheckerSourcePart034.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaSlots AguaLArenaPoolAddress
  AguaLFrontIdGet AguaLRuntimeSequenceControl AguaLPendingScratchPool
  AguaLPendingPoolShift AguaLPendingWorkerLimbFill AguaLPendingWorkerLimbSweep.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerLimbShift.
Local Notation P := AguaCheckerSourceProgram.
Definition pad := cycle 8 6 (clearCell 11 8).
Definition carry := AguaLPendingWorkerLimbMac.write 11 6 1 (Var 10).
Definition leftBody a v b := cycle 8 1 (block true a v b).
Definition rightBody a v b := cycle 8 5 (block false a v b).
Lemma layout_left : exists a v b, body AguaCheckerSourceFn1114 =
  leftCode pad (leftBody a v b) carry /\ Clean true a v b.
Proof.
  cbn [body AguaCheckerSourceFn1114]. unfold leftCode,init,amount,guard,room,
    leftLoop,trimCall,total,publish,pad,leftBody,carry,cycle,block,destination,inc,clearCell,
    AguaLPendingWorkerLimbMac.write.
  do 3 eexists. split; [reflexivity|]. repeat split;reflexivity.
Qed.
Lemma layout_right : exists a v b, body AguaCheckerSourceFn1116 =
  rightCode (rightBody a v b) /\ Clean false a v b.
Proof.
  cbn [body AguaCheckerSourceFn1116]. unfold rightCode,init,amount,guard,room,
    rightLoop,trimCall,total,publish,rightBody,cycle,block,destination,inc.
  do 3 eexists. split; [reflexivity|]. repeat split;reflexivity.
Qed.

Local Opaque AguaCheckerSourceProgram exec run invoke ld64 W U add sub set64 len64 bound X64Words.eqb.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs bind heap locals localsInit nth
       setHeap setLocs setLoc Nat.eqb hd tl negb] in H.
Lemma release k s sig t base :
  step P (exec P k) publish s = Ok (sig,t) -> PoolPrefixAgree (heap s) (heap t) base.
Proof.
  intro Run. unfold publish in Run. reduce_body Run.
  destruct (bound (W 0) (words (heap s) (tier0 1))); reduce_body Run; [|discriminate].
  injection Run as Signal Final. subst t. exact (AguaLPendingWorkerPoolPrefix.publish _ _ _).
Qed.

Lemma finish k left s sig t base :
  step P (exec P k) (Seq (trimCall left) publish) s = Ok (sig,t) ->
  PoolPrefixAgree (heap s) (heap t) base.
Proof.
  intro Run.
  assert (Size : evalE (total left) s = Ok (lengthOf left s)) by (destruct left;reflexivity).
  unfold trimCall in Run. cbn [step evalArgs evalE bind] in Run.
  rewrite Size in Run. cbn [bind] in Run.
  destruct (invoke P (exec P k) "nat_trim" [locals s 4;lengthOf left s] s)
    as [[vs mid]|err] eqn:Trim; cbn [bind] in Run; [|discriminate].
  destruct (AguaLPendingPoolTrim.trim _ _ _ _ _ _ Trim) as [Same Short]. subst mid.
  exact (release k (setLoc s 5 (hd (W 0) vs)) sig t base Run).
Qed.

Lemma writeRight k a v b s sig t base :
  Clean false a v b -> poolTier base = W 1 -> Pointer base 11 s ->
  locals s 8 = W 0 ->
  step P (exec P k) (Seq (rightLoop (rightBody a v b)) publish) s = Ok (sig,t) ->
  PoolPrefixAgree (heap s) (heap t) base.
Proof.
  intros Form Hot Ptr Zero Run. unfold rightLoop in Run. rewrite runtime_sequence_associate in Run.
  destruct (AguaLPendingWorkerLimbLoop.sequential _ _ _ _ _ _ Run) as (out & u & Loop & Tail).
  assert (Ready : Safe base false s).
  { split;[exact Ptr|]. cbn [extra]. rewrite Zero,zero_unsigned,!Z.add_0_r.
    exact (proj2 (pool_index_bound _)). }
  destruct (sweep base false a v b 5 k s out u Hot Form Ready Loop) as (N & _ & _ & Agree).
  exact (pool_prefix_transitive _ _ _ _ Agree (finish _ _ _ _ _ _ (Tail N))).
Qed.

Lemma writeLeft k a v b s sig t base :
  Clean true a v b -> poolTier base = W 1 -> Pointer base 11 s ->
  locals s 8 = W 0 ->
  step P (exec P k) (Seq (leftLoop pad (leftBody a v b) carry) publish) s = Ok (sig,t) ->
  PoolPrefixAgree (heap s) (heap t) base.
Proof.
  intros Form Hot Ptr Zero Run. unfold leftLoop in Run.
  rewrite runtime_sequence_associate in Run.
  destruct (AguaLPendingWorkerLimbLoop.sequential _ _ _ _ _ _ Run) as (st & u & Fill & Tail).
  destruct (fill base 11 8 6 k s st u Hot eq_refl Ptr Zero Fill) as (Done & Here & Limit & First).
  specialize (Tail Done). rewrite runtime_sequence_associate in Tail.
  destruct (AguaLPendingWorkerLimbLoop.sequential _ _ _ _ _ _ Tail) as (r & w & Reset & More).
  cbn [step evalE bind] in Reset. injection Reset as N Eq. subst r w.
  assert (Start : Safe base true (setLoc u 8 (W 0))).
  { split;[exact Here|]. change (U (poolIndex base) + U (locals u 6) + U (W 0) < 1099511627776).
    rewrite zero_unsigned. lia. }
  specialize (More eq_refl). rewrite runtime_sequence_associate in More.
  destruct (AguaLPendingWorkerLimbLoop.sequential _ _ _ _ _ _ More)
    as (sr & h & Work & Later).
  destruct (sweep base true a v b 1 k _ sr h Hot Form Start Work) as (Done2 & Saved & Fits & Second).
  specialize (Later Done2). rewrite runtime_sequence_associate in Later.
  destruct (AguaLPendingWorkerLimbLoop.sequential _ _ _ _ _ _ Later)
    as (q & y & Store & End).
  destruct (AguaLPendingWorkerLimbMac.store_two base 11 6 1 (Var 10) k h q y Hot
    (conj Saved Fits) Store) as [Done3 [Third _]].
  exact (pool_prefix_transitive _ _ _ _ First
    (pool_prefix_transitive _ _ _ _ Second
      (pool_prefix_transitive _ _ _ _ Third (finish _ _ _ _ _ _ (End Done3))))).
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
    exact (release k s r last (poolTop m) H)
  end.
Local Ltac left_case k m r last H Small Hot Clean :=
  lazymatch type of H with
  | context[U ?available <=? U ?n] =>
    destruct (U available <=? U n); reduce_body H; [discriminate H|];
    lazymatch type of H with
    | context[U ?remaining <? U ?p] =>
      destruct (U remaining <? U p); reduce_body H; [discriminate H|]
    end
  end;
  lazymatch type of H with
  | context[step _ _ (leftLoop pad (leftBody ?x ?v ?y) carry) ?s] =>
    exact (writeLeft k x v y s r last (poolTop m) Clean (proj1 Hot)
      (conj (proj1 Hot) (conj eq_refl Small)) eq_refl H)
  end.
Theorem shl k a b c d m vs t : run P k "nat_shl" [a;b;c;d] m = Ok (vs,t) ->
  Upper m -> High m -> PoolPrefixAgree m t (poolTop m).
Proof.
  intros Run Small Hot.
  destruct (@invoke_body _ _ _ _ _ _ _ _ leftCodeAt (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run))
    as (r & last & Body & _ & Last). destruct k as [|k]; [rewrite exec_zero in Body;discriminate Body|].
  injection Last as Eq. subst t.
  destruct layout_left as (x & value & y & Layout & Clean).
  rewrite Layout,exec_unroll in Body. unfold leftCode in Body. begin_shift m Body.
  destruct (X64Words.eqb b (W 0)); reduce_body Body; [zero_case k m r last Body Small Hot|].
  destruct (U (W 1) <? U d); reduce_body Body; [discriminate Body|].
  get_amount m c d Body; left_case k m r last Body Small Hot Clean.
Qed.
Local Ltac right_case k m r last H Small Hot Clean :=
  lazymatch type of H with
  | context[U ?p <? U ?n] => destruct (U p <? U n)
  end; reduce_body H; [|zero_case k m r last H Small Hot];
  lazymatch type of H with
  | context[U ?available <? U ?n] =>
    destruct (U available <? U n); reduce_body H; [discriminate H|]
  end;
  lazymatch type of H with
  | context[ld64 m ?arr ?off] =>
    destruct (ld64 m arr off) as [val|err]; reduce_body H; [|discriminate H]
  end;
  lazymatch type of H with
  | context[step _ _ (rightLoop (rightBody ?x ?v ?y)) ?s] =>
    exact (writeRight k x v y s r last (poolTop m) Clean (proj1 Hot)
      (conj (proj1 Hot) (conj eq_refl Small)) eq_refl H)
  end.
Theorem shr k a b c d m vs t : run P k "nat_shr" [a;b;c;d] m = Ok (vs,t) ->
  Upper m -> High m -> PoolPrefixAgree m t (poolTop m).
Proof.
  intros Run Small Hot.
  destruct (@invoke_body _ _ _ _ _ _ _ _ rightCodeAt (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run))
    as (r & last & Body & _ & Last). destruct k as [|k]; [rewrite exec_zero in Body;discriminate Body|].
  injection Last as Eq. subst t.
  destruct layout_right as (x & value & y & Layout & Clean).
  rewrite Layout,exec_unroll in Body. unfold rightCode in Body. begin_shift m Body.
  destruct (U d <? U (W 2)); reduce_body Body.
  - get_amount m c d Body; right_case k m r last Body Small Hot Clean.
  - destruct (U (W 144115188075855872) <=? U b); reduce_body Body; [discriminate Body|].
    zero_case k m r last Body Small Hot.
Qed.
End AguaLPendingWorkerLimbShift.
