(** Match every observed phase B argument pair to the pending record in
    phase A's output heap. The PEND array remains unchanged at the call.
    The phase B footprint also preserves the live EREC pool. The group
    therefore decodes at the actual call site. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLEnvRec
  AguaLPendingDecode AguaLPendingReads AguaLPendingPhaseB AguaLPendingPool AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLEnvRec
  AguaLPendingDecode AguaLPendingReads AguaLPendingPhaseB.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingDecodedCalls.

Local Opaque AguaCheckerSourceProgram exec invoke U W decVG.

Definition DecodedCall m j pc :=
  exists g i v k s values after,
    nth_error (records m) (3*j) = Some g /\
    nth_error (records m) (3*j+1) = Some i /\
    nth_error (records m) (3*j+2) = Some v /\
    decVG (erecP m) (Z.to_nat (U g)) = Some (vg pc) /\
    Z.to_nat (U i) = pos pc /\ Z.to_nat (U v) = vis pc /\
    records (heap s) = records m /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "check_value_group" [v;g] s = Ok (values,after) /\
    erecP (heap s) = erecP m /\ erecP (heap after) = erecP m /\
    decVG (erecP (heap s)) (Z.to_nat (U g)) = Some (vg pc).

Lemma observed_call m j pc :
  decPend m j = Some pc -> ReadAt m j -> DecodedCall m j pc.
Proof.
  intros Decode (g & v & k & s & values & after & Handle & Visible & Frame & Pool & Call).
  destruct (proj1 (decPend_spec _ _ _) Decode) as (g' & i & v' & G & I & V & VG & Pos & Vis).
  unfold records in Handle, Visible. rewrite Handle in G. rewrite Visible in V.
  injection G as SameG. injection V as SameV. subst g' v'.
  exists g,i,v,k,s,values,after.
  split; [exact Handle|]. split; [exact I|]. split; [exact Visible|].
  split; [exact VG|]. split; [exact Pos|]. split; [exact Vis|].
  split; [exact Frame|]. split; [exact Call|].
  split; [exact Pool|]. split; [|rewrite Pool; exact VG].
  exact (eq_trans (AguaLPendingPool.pool _ _ _ _ _ _ AguaLPendingPool.value Call) Pool).
Qed.

Theorem decoded_calls m queue n final :
  PendR m queue ->
  ld64 m (tier0 1) (W 130) = Ok n ->
  PendingRun m n final ->
  records final = records m /\ erecP final = erecP m /\
  forall j, j < List.length queue -> DecodedCall m j (nth j queue defaultPending).
Proof.
  intros [Count Recs Bound] Load Run.
  assert (Read : readWord m (tier0 1) (W 130) = n).
  { unfold readWord, getD. unfold ld64 in Load.
    destruct (getZ (words m (tier0 1)) (U (W 130))) as [w|]; [|discriminate].
    injection Load as Same. exact Same. }
  unfold pendCount in Count. rewrite Read in Count.
  destruct (pending_reads _ _ _ Run) as [Frame [Pool Calls]].
  split; [exact Frame|]. split; [exact Pool|]. intros j Inside.
  apply observed_call; [apply Recs, Inside|].
  apply Calls. rewrite Count. exact Inside.
Qed.

End AguaLPendingDecodedCalls.
Print Assumptions AguaLPendingDecodedCalls.decoded_calls.
