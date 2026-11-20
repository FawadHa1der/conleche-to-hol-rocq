(** The complete actual universe-list finder returns the logical cons-table
    hit or miss for the whole word sequence, including fingerprint collisions. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
  AguaLArenaRelation AguaLArenaSlots AguaLArenaProbe AguaLArenaProbeOutcome AguaLArenaStoreProbe
  AguaLArenaUniverseListGraph AguaLArenaPoolReadback AguaLArenaUniverseListRecord AguaLArenaUniverseListMatch AguaLArenaUniverseListMatchCode
  AguaLArenaUniverseListRelation AguaLArenaStringReadCode AguaLArenaUniverseListFindCode AguaLArenaUniverseListFindReady AguaLArenaUniverseListFindInvoke.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
  AguaLArenaRelation AguaLArenaSlots AguaLArenaProbe AguaLArenaProbeOutcome AguaLArenaStoreProbe
  AguaLArenaUniverseListGraph AguaLArenaPoolReadback AguaLArenaUniverseListRecord AguaLArenaUniverseListMatch AguaLArenaUniverseListMatchCode
  AguaLArenaUniverseListRelation AguaLArenaStringReadCode AguaLArenaUniverseListFindCode AguaLArenaUniverseListFindReady AguaLArenaUniverseListFindInvoke.
Unset Implicit Arguments.
Module AguaLArenaUniverseListFindLogical.
Definition UniverseListFindResult tier (tb:table (list word) (handle LevelsKind) word) key values :=
  (exists i j d,values=[W 1;i;j;d] /\ find universeListEq tb key=Some (decode (makeHandle (constructorSchema CLevels) tier i))) \/
  (exists j d,values=[W 0;W 0;j;d] /\ find universeListEq tb key=None).
Local Opaque U W universeListHash.
Theorem universe_list_find_correct p name matchName eqName fuel state tier tb o l values final :
  lookup p eqName=Some exactLimbsEq -> lookup p matchName=Some (exactUniverseListMatch eqName) ->
  lookup p name=Some (exactUniverseListFind matchName) -> UniverseListTier (heap state) tier tb ->
  TierLayout (constructorSchema CLevels) (heap state) tier ->
  invoke p (exec p fuel) name [tier;o;l;universeListHash (poolWords (heap state) o l)] state=Ok (values,final) ->
  final=state /\ UniverseListFindResult tier tb (poolWords (heap state) o l) values.
Proof.
  intros Eq Match Lookup Rel Layout Run.
  destruct (universe_list_find_invoke p name matchName eqName fuel state tier o l
    (universeListHash (poolWords (heap state) o l)) values final Eq Match Lookup Run) as [Values [State Nonempty]].
  rewrite universe_list_find_probe_hash in Values; split; [exact State|].
  pose proof (probe_outcome (words (heap state) (tierA 40 tier))
    (fun i=>universeListMatchValue (heap state) tier i o l (universeListHash (poolWords (heap state) o l)))
    false (universeListHash (poolWords (heap state) o l)) (slotBase (heap state) tier) (slotCount 40 (heap state) tier)
    (slotStart 40 (heap state) tier) (home (universeListHash (poolWords (heap state) o l)) (slotCount 40 (heap state) tier)) (W 0)) as Outcome.
  pose proof Values as Expanded; unfold universeListProbe,storeProbe in Expanded; cbn [constructorSchema slotArray] in Expanded.
  rewrite <-Expanded in Outcome; destruct Outcome as [Empty|[j [d [Step [Miss|Hit]]]]]; [contradiction| |].
  - destruct Miss as [Miss Free]; right; exists j,d; split; [exact Miss|].
    eapply universe_list_probe_miss; [exact Rel|exact Layout|rewrite <-Values;exact Miss].
  - destruct Hit as [Hit Rest]; left; eexists; exists j,d; split; [exact Hit|].
    eapply universe_list_probe_hit; [exact Rel|exact Layout|rewrite <-Values;exact Hit].
Qed.
Print Assumptions universe_list_find_correct.
End AguaLArenaUniverseListFindLogical.
