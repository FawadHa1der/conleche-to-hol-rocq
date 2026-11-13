(** Real scratch max/imax interning handles exact packed probes and complete
    allocation/growth while retaining recursive meaning and physical storage. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPackKey AguaLArenaKeyedProbe AguaLArenaFindRenaming
  AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnPackedRelation AguaLArenaPairColumnPushInvoke
  AguaLArenaPackedInternCode AguaLArenaPackedInternControl AguaLArenaPackedInternFind AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction AguaLArenaLevelDenotationBounds
  AguaLArenaBinaryLevelObservation AguaLArenaBinaryProbeDenotation AguaLArenaBinarySemanticPost AguaLArenaLevelStores AguaLArenaBinaryFullPost AguaLArenaBinaryPushFull.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPackKey AguaLArenaKeyedProbe AguaLArenaFindRenaming
  AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnPackedRelation AguaLArenaPairColumnPushInvoke
  AguaLArenaPackedInternCode AguaLArenaPackedInternControl AguaLArenaPackedInternFind AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction AguaLArenaLevelDenotationBounds
  AguaLArenaBinaryLevelObservation AguaLArenaBinaryProbeDenotation AguaLArenaBinarySemanticPost AguaLArenaLevelStores AguaLArenaBinaryFullPost AguaLArenaBinaryPushFull.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaBinaryScratchFull.
Local Opaque U W keyedProbe.
Theorem binary_scratch_full N names graph imax p fuel findName pushName sb s left right r final :
  LevelStores graph (heap s) -> LevelConstructed graph -> LevelObserved graph (heap s) ->
  LevelDenotes N names graph (locals s 0) left -> LevelDenotes N names graph (locals s 1) right ->
  locals s 2=fnvPair (locals s 0) (locals s 1) -> sb=makeHandle (constructorSchema (binaryConstructor imax)) (W 1) (W 0) ->
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x) fnvPair
    (heap s) true (binaryRows (persistentLevels graph) imax) (binaryRows (scratchLevels graph) imax) ->
  lookup p findName=Some (exactKeyedFind (slotArray (constructorSchema (binaryConstructor imax))) 2) ->
  lookup p pushName=Some (completePairColumnPush (constructorSchema (binaryConstructor imax)) (binaryColumn imax) arenaTagTable) ->
  step p (exec p fuel) (packedScratch findName pushName sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ BinaryFullPost N names imax graph left right value (heap final).
Proof.
  intros Stores Built Obs A B Hash Base Store Find Push Run.
  pose proof (proj1 Store) as [_ [Flag [Persistent [Scratch [Layout0 Layout1]]]]].
  assert (Open:levelScratchOpen graph=true) by (rewrite <-(proj1 Obs); exact Flag).
  unfold packedScratch in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (packedFindCall findName (W 1)) s) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (packed_find_call word LevelKind (constructorSchema (binaryConstructor imax)) p fuel findName (W 1) s
    (binaryRows (scratchLevels graph) imax) signal mid Hash
    (level_denotes_bound N names graph (locals s 0) left A) (level_denotes_bound N names graph (locals s 1) right B)
    Find Scratch Layout1 Call) as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite packed_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add sb i); split; [reflexivity|].
    change (BinaryFullPost N names imax graph left right (add sb i) (heap s)).
    rewrite Base,<-handle_from_base; eapply binary_full_post_hit; [exact Built|exact Stores|].
    exact (binary_probe_denotes N names graph imax (heap s) (W 1) i (locals s 0) (locals s 1) left right j d eq_refl
      Scratch Layout1 (eq_sym Probe) Found Open A B).
  - rewrite packed_hit_zero in Run by reflexivity; cbn [bind] in Run.
    set (ready:=setLocs s [4%nat;5%nat;6%nat;7%nat] [W 0;W 0;j;d]) in *.
    destruct (step p (exec p fuel) (packedPushCall pushName (W 1)) ready) as [[signal after]|err] eqn:Allocated;
      cbn [bind] in Run; [|discriminate].
    assert (MissProbe:keyedProbe (slotArray (constructorSchema (binaryConstructor imax))) (heap ready) (W 1)
      (fnvPair (locals ready 0) (locals ready 1)) (packKey (locals ready 0) (locals ready 1))=
      [W 0;W 0;locals ready 6;d]) by (symmetry; exact Probe).
    destruct (binary_push_full N names graph imax p pushName fuel ready left right (locals ready 6) d signal after true sb
      Stores Built Obs A B Store eq_refl Base MissProbe Push Allocated) as [Signal Post].
    subst signal; rewrite packed_return in Run; injection Run as Signal Output; subst r final.
    exists (add sb (locals after 5)); exact (conj eq_refl Post).
Qed.
Print Assumptions binary_scratch_full.
End AguaLArenaBinaryScratchFull.
