(** The branch in CheckerL.lean stores the promoted group's pointer,
    the current fold index and the old visibility. Identify the group
    at enqueue time and preserve the live prefix through promote_new.
    Fits still requires bounds on the promoted words. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLErecAllocMeaning
  AguaLEnvRec AguaLEnvRecReadback AguaLEnvPromoteVg AguaLEnvPromoteNew AguaLPendingDecode
  AguaLPendingReads AguaLPendingSome AguaLPendingSomeFrame AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLErecAllocMeaning
  AguaLEnvRec AguaLEnvPromoteVg AguaLPendingDecode AguaLPendingSome.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPromoted.

Local Opaque AguaCheckerSourceProgram W U exec invoke decVG.

Definition group old c x ws :=
  promotedGroup (vgKind old) (map (@decode NameKind) ws) c x.

Theorem some_promoted fuel i v next nt g s values t old queue :
  PoolSmall (heap s) ->
  PendR (heap s) queue ->
  decVG (erecP (heap s)) (Z.to_nat (U g)) = Some old ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "is_some" [i;v;next;nt;g] s = Ok (values,t) ->
  pendCount (heap t) = Datatypes.S (pendCount (heap s)) /\
  exists k before ptrs promoted tables copyStart results copied c x ws,
    fuel = Datatypes.S k /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "promote_vg" [g;next] before = Ok (ptrs,promoted) /\
    ReturnedWords k g (heap before) old c x ws /\
    PoolSmall (heap copyStart) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "promote_new" [growth v next;hd (W 0) tables;next;W 0] copyStart = Ok (results,copied) /\
    erecP (heap copyStart) = erecP (heap promoted) /\
    erecP (heap t) = erecP (heap copied) /\
    ArrExt (erecP (heap s)) (erecP (heap promoted)) /\
    ArrExt (erecP (heap copyStart)) (erecP (heap copied)) /\
    (Fits c x ws ->
      decVG (erecP (heap copyStart)) (Z.to_nat (U (hd (W 0) ptrs))) = Some (group old c x ws) /\
      PendR (heap t) (queue ++ [Pending (group old c x ws) (Z.to_nat (U i)) (Z.to_nat (U v))])%list /\
      decVG (erecP (heap t)) (Z.to_nat (U (hd (W 0) ptrs))) = Some (group old c x ws)).
Proof.
  intros Small Related Input Call.
  destruct (AguaLPendingSomeFrame.some_call _ _ _ _ _ _ _ _ _ Call)
    as [Count (k & before & ptrs & promoted & copyStart & tables & results & copied &
      Fuel & Bounds & Promote & Start & _ & _ & _ & Copy & Frame & Final & Append)].
  destruct (Bounds Small) as [First Last].
  rewrite <- Start in Input.
  destruct (decoded_words _ _ _ _ _ _ _ First Input Promote)
    as [Grow (c & x & ws & Words & Decode)].
  split; [exact Count|].
  exists k,before,ptrs,promoted,tables,copyStart,results,copied,c,x,ws.
  split; [exact Fuel|]. split; [exact Promote|]. split; [exact Words|].
  split; [exact Last|]. split; [exact Copy|]. split; [exact Frame|].
  split; [exact Final|]. split; [rewrite <- Start; exact Grow|].
  pose proof (AguaLEnvPromoteNew.promote_new _ _ _ _ _ _ _ _ Last Copy) as More.
  split; [exact More|].
  intro Fit. specialize (Decode Fit). split; [rewrite Frame; exact Decode|].
  split.
  - exact (Append queue (group old c x ws) Related Grow Decode More).
  - rewrite Final. eapply (decVG_ext (erecP (heap copyStart))); [exact More|].
    rewrite Frame. exact Decode.
Qed.

End AguaLPendingPromoted.
Print Assumptions AguaLPendingPromoted.some_promoted.
