(** The real full-width numeric-name finder returns exactly the logical
    table hit/miss result while restoring the caller and preserving memory. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaProbe AguaLArenaProbeOutcome AguaLArenaStoreProbe
  AguaLArenaPairFind AguaLArenaGrowHash AguaLArenaNameNumberRelation AguaLArenaNumberFindCode
  AguaLArenaNumberFindReady AguaLArenaNumberFindInvoke.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaProbe AguaLArenaProbeOutcome AguaLArenaStoreProbe
  AguaLArenaPairFind AguaLArenaGrowHash AguaLArenaNameNumberRelation AguaLArenaNumberFindCode
  AguaLArenaNumberFindReady AguaLArenaNumberFindInvoke.
Unset Implicit Arguments.
Module AguaLArenaNumberFindLogical.
Local Opaque U W probe fnvPair.
Theorem number_find_correct p name fuel state tier tb pre num values final :
  lookup p name=Some exactNumberFind -> NameNumberTier (heap state) tier tb ->
  TierLayout (constructorSchema CNum) (heap state) tier ->
  invoke p (exec p fuel) name [tier;pre;num;fnvPair pre num] state=Ok (values,final) ->
  final=state /\ PairFindResult word NameKind (constructorSchema CNum) tier tb (pre,num) values.
Proof.
  intros Lookup Rel Layout Run.
  destruct (number_find_invoke p name fuel state tier pre num (fnvPair pre num) values final Lookup Run)
    as [Values [State Nonempty]]; split; [exact State|].
  change (values=nameNumberProbe (heap state) tier pre num) in Values.
  pose proof (probe_outcome (words (heap state) (tierA 38 tier)) (nameNumberMatch (heap state) tier pre num)
    false (fnvPair pre num) (slotBase (heap state) tier) (slotCount 38 (heap state) tier)
    (slotStart 38 (heap state) tier) (home (fnvPair pre num) (slotCount 38 (heap state) tier)) (W 0)) as Outcome.
  pose proof Values as Expanded; unfold nameNumberProbe,storeProbe in Expanded; cbn [constructorSchema slotArray] in Expanded.
  rewrite <-Expanded in Outcome; destruct Outcome as [Empty|[j [d [Step [Miss|Hit]]]]]; [contradiction| |].
  - destruct Miss as [Miss Free]; right; exists j,d; split; [exact Miss|].
    eapply name_number_probe_miss; [exact Rel|exact Layout|rewrite <-Values; exact Miss].
  - destruct Hit as [Hit Rest]; left; eexists; exists j,d; split; [exact Hit|].
    eapply name_number_probe_hit; [exact Rel|exact Layout|rewrite <-Values; exact Hit].
Qed.
Print Assumptions number_find_correct.
End AguaLArenaNumberFindLogical.
