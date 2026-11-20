(** Complete packed-pair interning through the original conditional
    persistent probe, scratch lookup, checked append and growth. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaRelation
  AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts
  AguaLArenaPackKey AguaLArenaGrowHash AguaLArenaPackedPushInvoke AguaLArenaPackedInternCode
  AguaLArenaPackedInternControl AguaLArenaPackedInternFind AguaLArenaPackedInternOutcome
  AguaLArenaPackedInternPrepare AguaLArenaPackedInternAfterMiss AguaLArenaSchemas AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaPackedAfterMissProtected.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaRelation
  AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts
  AguaLArenaPackKey AguaLArenaGrowHash AguaLArenaPackedPushInvoke AguaLArenaPackedInternCode
  AguaLArenaPackedInternControl AguaLArenaPackedInternFind AguaLArenaPackedInternOutcome
  AguaLArenaPackedInternPrepare AguaLArenaPackedInternAfterMiss AguaLArenaSchemas AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaPackedAfterMissProtected.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPackedInternProtected.
Local Opaque U W keyedProbe eqb.
Theorem packed_intern_tail_protected D kind c p fuel findName pushName pb sb s (on:bool) persistent scratch r final :
  recordWidth (constructorSchema c)=W 1 -> locals s 2=fnvPair (locals s 0) (locals s 1) ->
  U (locals s 0)<4294967296 -> U (locals s 1)<4294967296 ->
  locals s 3=(if on then packedSkip (locals s 0) (locals s 1) else W 0) ->
  PairStore D kind (constructorSchema c) (packedFieldLow (constructorSchema c)) (packedFieldHigh (constructorSchema c)) fnvPair (heap s) on persistent scratch ->
  lookup p findName=Some (exactKeyedFind (slotArray (constructorSchema c)) 2) -> lookup p pushName=Some (completePackedPush (constructorSchema c)) ->
  step p (exec p fuel) (packedInternTail findName pushName pb sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ ConstructorFrame c(heap s)(heap final).
Proof.
  intros Width Hash A B Skip Rel FindLookup PushLookup Run.
  pose proof Rel as [_ [_ [Persistent [Scratch [Layout0 Layout1]]]]].
  unfold packedInternTail in Run; cbn [step evalC evalCmp evalE bind] in Run.
  destruct (eqb (locals s 3) (W 0)) eqn:Select; cbn [step bind] in Run.
  - assert (Choice:packedChoice D kind on persistent (locals s 0,locals s 1)=find pairEq persistent (locals s 0,locals s 1)).
    { unfold packedChoice; cbn [fst snd]; rewrite <-Skip,Select; reflexivity. }
    destruct (step p (exec p fuel) (packedFindCall findName (W 0)) s) as [[signal mid]|err] eqn:Call;
      cbn [bind] in Run; [|discriminate].
    destruct (packed_find_call D kind (constructorSchema c) p fuel findName (W 0) s persistent signal mid
      Hash A B FindLookup Persistent Layout0 Call) as [values [Signal [Output [Probe Result]]]].
    subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
    + rewrite packed_hit_one in Run by reflexivity; cbn [bind] in Run.
      injection Run as Signal Output; subst r final.
      exists (add pb i); split; [reflexivity|apply store_frame_refl].
    + rewrite packed_hit_zero in Run by reflexivity; cbn [bind] in Run.
      set (ready:=setLocs s [4%nat;5%nat;6%nat;7%nat] [W 0;W 0;j;d]) in *.
      apply (packed_after_miss_protected D kind c p fuel findName pushName pb sb ready on persistent scratch r final
        Width Hash A B Rel FindLookup PushLookup).
      * intro Closed; exists d; symmetry; exact Probe.
      * exact Run.
  - apply (packed_after_miss_protected D kind c p fuel findName pushName pb sb s on persistent scratch r final
      Width Hash A B Rel FindLookup PushLookup).
    + intro Closed; subst on; rewrite Skip,X64Words.eqb_refl in Select; discriminate.
    + exact Run.
Qed.
Theorem packed_intern_body_protected D kind c p fuel findName pushName pb sb s on persistent scratch r final :
  recordWidth (constructorSchema c)=W 1 ->
  PairStore D kind (constructorSchema c) (packedFieldLow (constructorSchema c)) (packedFieldHigh (constructorSchema c)) fnvPair (heap s) on persistent scratch ->
  lookup p findName=Some (exactKeyedFind (slotArray (constructorSchema c)) 2) -> lookup p pushName=Some (completePackedPush (constructorSchema c)) ->
  step p (exec p fuel) (packedInternBody findName pushName pb sb) s=Ok (r,final) ->
  U (locals s 0)<4294967296 /\ U (locals s 1)<4294967296 /\
  exists value,r=Returned [value] /\ ConstructorFrame c(heap s)(heap final).
Proof.
  intros Width Rel Find Push Run; pose proof Rel as [_ [Open Rest]].
  destruct (packed_intern_prepare p (exec p fuel) findName pushName pb sb s on r final Open Run) as [A [B Tail]].
  split; [exact A|split; [exact B|]].
  destruct on.
  - exact (packed_intern_tail_protected D kind c p fuel findName pushName pb sb (packedPrepared s true) true persistent scratch r final
      Width eq_refl A B eq_refl Rel Find Push Tail).
  - exact (packed_intern_tail_protected D kind c p fuel findName pushName pb sb (packedPrepared s false) false persistent scratch r final
      Width eq_refl A B eq_refl Rel Find Push Tail).
Qed.
Print Assumptions packed_intern_body_protected.
End AguaLArenaPackedInternProtected.
