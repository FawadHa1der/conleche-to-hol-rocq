(** Complete actual max/imax intern control preserves recursive binary
    meaning through persistent hits, scratch hits and either allocation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPackKey AguaLArenaKeyedProbe AguaLArenaFindRenaming
  AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnPackedRelation AguaLArenaPairColumnPushInvoke
  AguaLArenaPackedInternCode AguaLArenaPairLevelInternCode AguaLArenaPairLevelInternPrepare
  AguaLArenaPackedInternControl AguaLArenaPackedInternFind AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction AguaLArenaLevelDenotationBounds
  AguaLArenaBinaryLevelObservation AguaLArenaBinaryProbeDenotation AguaLArenaBinarySemanticPost AguaLArenaLevelStores AguaLArenaBinaryFullPost
  AguaLArenaBinaryPushFull AguaLArenaBinaryScratchFull.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPackKey AguaLArenaKeyedProbe AguaLArenaFindRenaming
  AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnPackedRelation AguaLArenaPairColumnPushInvoke
  AguaLArenaPackedInternCode AguaLArenaPairLevelInternCode AguaLArenaPairLevelInternPrepare
  AguaLArenaPackedInternControl AguaLArenaPackedInternFind AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction AguaLArenaLevelDenotationBounds
  AguaLArenaBinaryLevelObservation AguaLArenaBinaryProbeDenotation AguaLArenaBinarySemanticPost AguaLArenaLevelStores AguaLArenaBinaryFullPost
  AguaLArenaBinaryPushFull AguaLArenaBinaryScratchFull.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaBinaryInternFull.
Local Opaque U W keyedProbe.
Theorem binary_intern_full_tail N names graph imax p fuel findName pushName pb sb s left right on r final :
  LevelStores graph (heap s) -> LevelConstructed graph -> LevelObserved graph (heap s) ->
  LevelDenotes N names graph (locals s 0) left -> LevelDenotes N names graph (locals s 1) right ->
  locals s 2=fnvPair (locals s 0) (locals s 1) -> WordBases (constructorSchema (binaryConstructor imax)) pb sb ->
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x) fnvPair
    (heap s) on (binaryRows (persistentLevels graph) imax) (binaryRows (scratchLevels graph) imax) ->
  lookup p findName=Some (exactKeyedFind (slotArray (constructorSchema (binaryConstructor imax))) 2) ->
  lookup p pushName=Some (completePairColumnPush (constructorSchema (binaryConstructor imax)) (binaryColumn imax) arenaTagTable) ->
  step p (exec p fuel) (pairLevelInternTail findName pushName pb sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ BinaryFullPost N names imax graph left right value (heap final).
Proof.
  intros Stores Built Obs A B Hash [PB SB] Store Find Push Run.
  pose proof (proj1 Store) as [_ [Open [Persistent [Scratch [Layout0 Layout1]]]]].
  unfold pairLevelInternTail in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (packedFindCall findName (W 0)) s) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (packed_find_call word LevelKind (constructorSchema (binaryConstructor imax)) p fuel findName (W 0) s
    (binaryRows (persistentLevels graph) imax) signal mid Hash
    (level_denotes_bound N names graph (locals s 0) left A) (level_denotes_bound N names graph (locals s 1) right B)
    Find Persistent Layout0 Call) as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite packed_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add pb i); split; [reflexivity|].
    change (BinaryFullPost N names imax graph left right (add pb i) (heap s)).
    rewrite PB,<-handle_from_base; eapply binary_full_post_hit; [exact Built|exact Stores|].
    exact (binary_probe_denotes N names graph imax (heap s) (W 0) i (locals s 0) (locals s 1) left right j d eq_refl
      Persistent Layout0 (eq_sym Probe) Found eq_refl A B).
  - rewrite packed_hit_zero in Run by reflexivity; cbn [bind step] in Run.
    set (ready:=setLocs s [4%nat;5%nat;6%nat;7%nat] [W 0;W 0;j;d]) in *.
    destruct (evalC packedOpen ready) as [opened|err] eqn:Opened; cbn [bind] in Run; [|discriminate].
    assert (On:opened=on) by (apply packed_open_read with (s:=ready); assumption).
    subst opened; destruct on.
    + destruct (step p (exec p fuel) (packedScratch findName pushName sb) ready) as [[signal after]|err] eqn:Branch;
        cbn [bind] in Run; [|discriminate].
      destruct (binary_scratch_full N names graph imax p fuel findName pushName sb ready left right signal after
        Stores Built Obs A B Hash SB Store Find Push Branch) as [value [Signal Post]].
      subst signal; injection Run as Signal Output; subst r final; exists value; exact (conj eq_refl Post).
    + cbn [step bind] in Run.
      destruct (step p (exec p fuel) (packedPushCall pushName (W 0)) ready) as [[signal after]|err] eqn:Allocated;
        cbn [bind] in Run; [|discriminate].
      assert (MissProbe:keyedProbe (slotArray (constructorSchema (binaryConstructor imax))) (heap ready) (W 0)
        (fnvPair (locals ready 0) (locals ready 1)) (packKey (locals ready 0) (locals ready 1))=
        [W 0;W 0;locals ready 6;d]) by (symmetry; exact Probe).
      destruct (binary_push_full N names graph imax p pushName fuel ready left right (locals ready 6) d signal after false pb
        Stores Built Obs A B Store eq_refl PB MissProbe Push Allocated) as [Signal Post].
      subst signal; rewrite packed_return in Run; injection Run as Signal Output; subst r final.
      exists (add pb (locals after 5)); exact (conj eq_refl Post).
Qed.
Theorem binary_intern_full_body N names graph imax p fuel findName pushName pb sb s left right on r final :
  LevelStores graph (heap s) -> LevelConstructed graph -> LevelObserved graph (heap s) ->
  LevelDenotes N names graph (locals s 0) left -> LevelDenotes N names graph (locals s 1) right ->
  WordBases (constructorSchema (binaryConstructor imax)) pb sb ->
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x) fnvPair
    (heap s) on (binaryRows (persistentLevels graph) imax) (binaryRows (scratchLevels graph) imax) ->
  lookup p findName=Some (exactKeyedFind (slotArray (constructorSchema (binaryConstructor imax))) 2) ->
  lookup p pushName=Some (completePairColumnPush (constructorSchema (binaryConstructor imax)) (binaryColumn imax) arenaTagTable) ->
  step p (exec p fuel) (pairLevelInternBody findName pushName pb sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ BinaryFullPost N names imax graph left right value (heap final).
Proof.
  intros Stores Built Obs A B Bases Store Find Push Run.
  destruct (pair_level_intern_prepare p (exec p fuel) findName pushName pb sb s r final Run) as [GuardA [GuardB Tail]].
  exact (binary_intern_full_tail N names graph imax p fuel findName pushName pb sb
    (setLoc s 2 (fnvPair (locals s 0) (locals s 1))) left right on r final
    Stores Built Obs A B eq_refl Bases Store Find Push Tail).
Qed.
Print Assumptions binary_intern_full_body.
End AguaLArenaBinaryInternFull.
