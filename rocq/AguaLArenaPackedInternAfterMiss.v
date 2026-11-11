(** The actual branch after a persistent miss or a source skip. A persistent
    probe result is needed only on the closed-scratch insertion path. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaRelation
  AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts
  AguaLArenaPackKey AguaLArenaGrowHash AguaLArenaPackedPushInvoke AguaLArenaPackedInternCode
  AguaLArenaPackedInternControl AguaLArenaPackedInternPush AguaLArenaPackedInternScratch AguaLArenaPackedInternOutcome.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaRelation
  AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts
  AguaLArenaPackKey AguaLArenaGrowHash AguaLArenaPackedPushInvoke AguaLArenaPackedInternCode
  AguaLArenaPackedInternControl AguaLArenaPackedInternPush AguaLArenaPackedInternScratch AguaLArenaPackedInternOutcome.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPackedInternAfterMiss.
Local Opaque U W keyedProbe.
Theorem packed_after_miss D kind schema p fuel findName pushName pb sb s on persistent scratch r final dd :
  SchemaWF schema -> recordWidth schema=W 1 -> locals s 2=fnvPair (locals s 0) (locals s 1) ->
  U (locals s 0)<4294967296 -> U (locals s 1)<4294967296 ->
  PairStore D kind schema (packedFieldLow schema) (packedFieldHigh schema) fnvPair (heap s) on persistent scratch ->
  lookup p findName=Some (exactKeyedFind (slotArray schema) 2) -> lookup p pushName=Some (completePackedPush schema) ->
  packedChoice D kind on persistent (locals s 0,locals s 1)=None ->
  (on=false -> exists d,keyedProbe (slotArray schema) (heap s) (W 0)
    (fnvPair (locals s 0) (locals s 1)) (packKey (locals s 0) (locals s 1))=[W 0;W 0;locals s 6;d]) ->
  step p (exec p fuel) (Seq (Ite packedOpen (packedScratch findName pushName sb) Skip)
    (Seq (packedPushCall pushName (W 0)) (packedReturn pb))) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ PackedInternOutcome D kind schema pb sb (locals s 0,locals s 1) dd
    (heap s) on persistent scratch value (heap final).
Proof.
  intros WF Width Hash A B Rel FindLookup PushLookup Missing Probe Run.
  pose proof Rel as [_ [Open Rest]].
  cbn [step] in Run; destruct (evalC packedOpen s) as [opened|err] eqn:Opened; cbn [bind] in Run; [|discriminate].
  assert (On:opened=on) by (apply packed_open_read with (s:=s); assumption).
  subst opened; destruct on.
  - destruct (step p (exec p fuel) (packedScratch findName pushName sb) s) as [[signal after]|err] eqn:Branch;
      cbn [bind] in Run; [|discriminate].
    destruct (packed_scratch_body D kind schema p fuel findName pushName sb s true persistent scratch signal after dd
      WF Width Hash A B Rel FindLookup PushLookup Branch) as [value [Signal [Hit|Push]]].
    + subst signal; injection Run as Signal Output; subst r final.
      exists value; split; [reflexivity|right; left; exact (conj Missing (conj eq_refl Hit))].
    + subst signal; injection Run as Signal Output; subst r final.
      exists value; split; [reflexivity|right; right; right].
      destruct Push as [Value [Miss Updated]]; exact (conj Missing (conj eq_refl (conj Miss (conj Value Updated)))).
  - cbn [step bind] in Run.
    destruct (step p (exec p fuel) (packedPushCall pushName (W 0)) s) as [[signal after]|err] eqn:Push;
      cbn [bind] in Run; [|discriminate].
    destruct (Probe eq_refl) as [d MissProbe].
    destruct (packed_push_call_persistent D kind schema p fuel pushName s persistent scratch d signal after dd
      WF Width A B Rel MissProbe PushLookup Push) as [Signal [Index Updated]].
    subst signal; rewrite packed_return in Run; rewrite Index in Run.
    injection Run as Signal Output; subst r final.
    exists (add pb (count schema (heap s) (W 0))); split; [reflexivity|right; right; left].
    exact (conj Missing (conj eq_refl (conj eq_refl Updated))).
Qed.
Print Assumptions packed_after_miss.
End AguaLArenaPackedInternAfterMiss.
