(** The actual binary intern push instruction preserves the graph and full
    packed store and assigns the index of the recursively denoting result. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaKeyedProbe AguaLArenaPackKey AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnPackedRelation
  AguaLArenaPairColumnPushInvoke AguaLArenaPackedInternCode AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction
  AguaLArenaLevelFreshView AguaLArenaBinaryLevelObservation AguaLArenaBinarySemanticPost AguaLArenaLevelStores AguaLArenaBinaryFullPost AguaLArenaBinaryCallFull.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaKeyedProbe AguaLArenaPackKey AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnPackedRelation
  AguaLArenaPairColumnPushInvoke AguaLArenaPackedInternCode AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction
  AguaLArenaLevelFreshView AguaLArenaBinaryLevelObservation AguaLArenaBinarySemanticPost AguaLArenaLevelStores AguaLArenaBinaryFullPost AguaLArenaBinaryCallFull.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaBinaryPushFull.
Local Opaque U W.
Theorem binary_push_full N names graph imax p name fuel state left right j d r final scratch base :
  LevelStores graph (heap state) -> LevelConstructed graph -> LevelObserved graph (heap state) ->
  LevelDenotes N names graph (locals state 0) left -> LevelDenotes N names graph (locals state 1) right ->
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x) fnvPair
    (heap state) scratch (binaryRows (persistentLevels graph) imax) (binaryRows (scratchLevels graph) imax) ->
  locals state 6=j -> base=makeHandle (constructorSchema (binaryConstructor imax)) (levelTierWord scratch) (W 0) ->
  keyedProbe (slotArray (constructorSchema (binaryConstructor imax))) (heap state) (levelTierWord scratch)
    (fnvPair (locals state 0) (locals state 1)) (packKey (locals state 0) (locals state 1))=[W 0;W 0;j;d] ->
  lookup p name=Some (completePairColumnPush (constructorSchema (binaryConstructor imax)) (binaryColumn imax) arenaTagTable) ->
  step p (exec p fuel) (packedPushCall name (levelTierWord scratch)) state=Ok (r,final) ->
  r=Normal /\ BinaryFullPost N names imax graph left right (add base (locals final 5)) (heap final).
Proof.
  intros Stores Built Obs A B Store J Base Probe Lookup; cbn [packedPushCall step evalArgs evalE bind]; rewrite J.
  destruct (invoke p (exec p fuel) name [levelTierWord scratch;locals state 0;locals state 1;j] state)
    as [[values mid]|err] eqn:Call; cbn [bind]; [|discriminate].
  destruct scratch.
  - destruct (binary_call_full_scratch N names graph imax p name fuel state (locals state 0) (locals state 1)
      left right j d values mid Stores Built Obs A B Store Probe Lookup Call) as [i [Values [Locals Post]]].
    subst values; intro Run; injection Run as Signal Output; subst r final; split; [reflexivity|].
    change (BinaryFullPost N names imax graph left right (add base i) (heap mid)).
    rewrite Base,<-handle_from_base; exact Post.
  - destruct (binary_call_full_persistent N names graph imax p name fuel state (locals state 0) (locals state 1)
      left right j d values mid Stores Built Obs A B Store Probe Lookup Call) as [i [Values [Locals Post]]].
    subst values; intro Run; injection Run as Signal Output; subst r final; split; [reflexivity|].
    change (BinaryFullPost N names imax graph left right (add base i) (heap mid)).
    rewrite Base,<-handle_from_base; exact Post.
Qed.
Print Assumptions binary_push_full.
End AguaLArenaBinaryPushFull.
