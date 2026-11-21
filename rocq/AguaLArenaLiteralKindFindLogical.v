(** The original natural literal finder returns the logical shared-store
    result. String records remain present and are distinguished by kind. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
 AguaLArenaRelation AguaLArenaSlots AguaLArenaProbe AguaLArenaProbeOutcome AguaLArenaStoreProbe
 AguaLArenaPoolReadback AguaLArenaLiteralMatch AguaLArenaLiteralReadCode AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaLiteralRawFindLogical
 AguaLArenaStringReadCode AguaLArenaLiteralFindCode AguaLArenaLiteralKindFindReady AguaLArenaLiteralKindFindInvoke.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
 AguaLArenaRelation AguaLArenaSlots AguaLArenaProbe AguaLArenaProbeOutcome AguaLArenaStoreProbe
 AguaLArenaPoolReadback AguaLArenaLiteralMatch AguaLArenaLiteralReadCode AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaLiteralRawFindLogical
 AguaLArenaStringReadCode AguaLArenaLiteralFindCode AguaLArenaLiteralKindFindReady AguaLArenaLiteralKindFindInvoke.
Unset Implicit Arguments.
Module AguaLArenaLiteralKindFindLogical.
Local Opaque U W literalRawHash.
Theorem literal_kind_find_correct kind p name matchName eqName fuel state tier tb o l values final :
  lookup p eqName=Some exactLimbsEq -> lookup p matchName=Some (exactLiteralMatch kind eqName) ->
  lookup p name=Some (exactLiteralFind matchName) -> LiteralRawTier (heap state) tier tb ->
  TierLayout (constructorSchema CLit) (heap state) tier ->
  invoke p (exec p fuel) name [tier;o;l;literalRawHash (kind,poolWords (heap state) o l)] state=Ok (values,final) ->
  final=state /\ LiteralRawFindResult tier tb (kind,poolWords (heap state) o l) values.
Proof.
  intros Eq Match Lookup Rel Layout Run.
  destruct (literal_kind_find_invoke kind p name matchName eqName fuel state tier o l
    (literalRawHash (kind,poolWords (heap state) o l)) values final Eq Match Lookup Run) as [Values [State Nonempty]].
  split; [exact State|].
  pose proof (probe_outcome (words (heap state) (tierA 3 tier))
    (fun i=>literalMatchValue kind (heap state) tier i o l (literalRawHash (kind,poolWords (heap state) o l)))
    false (literalRawHash (kind,poolWords (heap state) o l)) (slotBase (heap state) tier) (slotCount 3 (heap state) tier)
    (slotStart 3 (heap state) tier) (home (literalRawHash (kind,poolWords (heap state) o l)) (slotCount 3 (heap state) tier)) (W 0)) as Outcome.
  pose proof Values as Expanded; unfold literalKindFindProbe,storeProbe in Expanded; cbn [constructorSchema slotArray] in Expanded.
  change(values=literalRawProbe kind(heap state)tier o l)in Values.
  rewrite <-Expanded in Outcome; destruct Outcome as [Empty|[j [d [Step [Miss|Hit]]]]]; [contradiction| |].
  - destruct Miss as [Miss Free]; right; exists j,d; split; [exact Miss|].
    eapply literal_raw_probe_miss; [exact Rel|exact Layout|rewrite <-Values;exact Miss].
  - destruct Hit as [Hit Rest]; left; eexists; exists j,d; split; [exact Hit|].
    eapply literal_raw_probe_hit; [exact Rel|exact Layout|rewrite <-Values;exact Hit].
Qed.
Print Assumptions literal_kind_find_correct.
End AguaLArenaLiteralKindFindLogical.
