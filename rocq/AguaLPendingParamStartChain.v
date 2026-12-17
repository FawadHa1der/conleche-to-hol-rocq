(** Persistent name readability only needs a finite chain of
    parent links. Every step checks tag, tier, index and width.
    String bytes and numeric payloads may vary. This suffices for
    the worker's existential syntax-name result. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLArenaHandle AguaLArenaNameGraph AguaLArenaNamePhysical
  AguaLArenaNamePhysicalView AguaLArenaNameMemoryReadback AguaLArenaNameMemorySyntax
  AguaLPendingKeyValues AguaLPendingPoolHistory AguaLPendingWorkerPushRows
  AguaLPendingParamRows AguaLPendingParamFlow AguaLFrontIdGet.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLArenaHandle AguaLArenaNameGraph AguaLArenaNamePhysical
  AguaLArenaNamePhysicalView AguaLArenaNameMemoryReadback AguaLArenaNameMemorySyntax.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingParamStartChain.
Local Notation P := AguaCheckerSourceProgram.

Definition N c m := U (count (constructorSchema c) m (W 0)).
Definition Head c m i := field (constructorSchema c) m (W 0) i (W 0).
Definition Grows c m t := N c m <= N c t /\
  forall i, U i < N c m -> Head c t i = Head c m i.
Definition Names m t := Grows CAnon m t /\ Grows CStr m t /\ Grows CNum m t.
Definition Node m h c g i :=
  U h < hmodulus /\ isWide (@decode NameKind h) = false /\
  tier (@decode NameKind h) = 0 /\ tag (@decode NameKind h) = g /\
  W (index (@decode NameKind h)) = i /\ U i < N c m.
Inductive Chain (m : mem) : word -> Prop :=
| anonymous h i : Node m h CAnon 0 i -> Chain m h
| string_node h i : Node m h CStr 1 i -> Chain m (Head CStr m i) -> Chain m h
| number_node h i : Node m h CNum 2 i -> Chain m (Head CNum m i) -> Chain m h.
Definition Good m := forall i, U i < N CParam m -> Chain m (Head CParam m i).
Local Opaque W U add mul ld64 decode.
Lemma live m h c g i t : Grows c m t -> Node m h c g i ->
  Node t h c g i /\ Head c t i = Head c m i.
Proof.
  intros [More Kept] (A & B & C & D & E & F).
  split;[|exact (Kept _ F)].
  exact (conj A (conj B (conj C (conj D (conj E (Z.lt_le_trans _ _ _ F More)))))).
Qed.
Lemma extend m t h : Names m t -> Chain m h -> Chain t h.
Proof.
  intros (A & S & N0) Before. induction Before as [h i At|h i At _ IH|h i At _ IH].
  - exact (anonymous t h i (proj1 (live _ _ _ _ _ _ A At))).
  - destruct (live _ _ _ _ _ _ S At) as [New Kept].
    apply (string_node t h i New). now rewrite Kept.
  - destruct (live _ _ _ _ _ _ N0 At) as [New Kept].
    apply (number_node t h i New). now rewrite Kept.
Qed.
Lemma view m h c g i :
  Node m h c g i -> physicalNameView m h = physicalNameNode m (W 0) g i.
Proof.
  intros (A & B & C & D & E & F). unfold physicalNameView. cbv zeta.
  rewrite (proj2 (Z.ltb_lt _ _) A),B,C,D,E. reflexivity.
Qed.
Lemma tree m h : Chain m h -> exists k n, denoteMemoryName m k h = Some n.
Proof.
  intro Path. induction Path as [h i At|h i At _ IH|h i At _ IH].
  - pose proof (view _ _ _ _ _ At) as Here.
    destruct At as (_ & _ & _ & _ & _ & Live). unfold N in Live.
    exists 1%nat. cbn [denoteMemoryName]. rewrite Here.
    unfold physicalNameNode. rewrite (proj2 (Z.ltb_lt _ _) Live). eexists;reflexivity.
  - pose proof (view _ _ _ _ _ At) as Here.
    destruct At as (_ & _ & _ & _ & _ & Live). unfold N in Live.
    destruct IH as (k & n & Read). unfold Head in Read.
    exists (Datatypes.S k). cbn [denoteMemoryName]. rewrite Here.
    unfold physicalNameNode. rewrite (proj2 (Z.ltb_lt _ _) Live).
    cbn [Z.eqb Pos.eqb]. rewrite Read. eexists;reflexivity.
  - pose proof (view _ _ _ _ _ At) as Here.
    destruct At as (_ & _ & _ & _ & _ & Live). unfold N in Live.
    destruct IH as (k & n & Read). unfold Head in Read.
    exists (Datatypes.S k). cbn [denoteMemoryName]. rewrite Here.
    unfold physicalNameNode. rewrite (proj2 (Z.ltb_lt _ _) Live).
    cbn [Z.eqb Pos.eqb]. rewrite Read. eexists;reflexivity.
Qed.
Theorem named m h : Chain m h -> AguaLPendingKeyValues.Named m h.
Proof.
  intro Path. destruct (tree _ _ Path) as (k & n & Read).
  exists k. unfold denoteMemorySyntaxName. rewrite Read. eexists;reflexivity.
Qed.
Lemma fixed c m t :
  count (constructorSchema c) t (W 0) = count (constructorSchema c) m (W 0) ->
  (forall i, Head c t i = Head c m i) ->
  Grows c m t /\ N c t = N c m.
Proof.
  intros Same Fields. unfold Grows,N. rewrite Same. split;[split;[apply Z.le_refl|intros;apply Fields]|reflexivity].
Qed.
Lemma carry m t :
  Names m t -> Grows CParam m t -> N CParam t = N CParam m -> Good m -> Good t.
Proof.
  intros More [_ Fields] Count Before i Live. rewrite Count in Live.
  rewrite (Fields i Live). exact (extend _ _ _ More (Before i Live)).
Qed.
Lemma frame m t : AguaLPendingPoolHistory.Preserved m t -> Good m -> Good t.
Proof.
  intros [Count Fields].
  assert (All : forall c, Grows c m t /\ N c t = N c m).
  { intro c. exact (fixed _ _ _ (Count c) (fun i => Fields c i (W 0))). }
  exact (carry m t (conj (proj1 (All CAnon)) (conj (proj1 (All CStr)) (proj1 (All CNum))))
    (proj1 (All CParam)) (proj2 (All CParam))).
Qed.
Theorem table m : count (constructorSchema CParam) m (W 1) = W 0 ->
  Good m -> AguaLPendingParamFlow.Table m.
Proof.
  intros Empty Valid u i x (Tier & Open & Count & Read).
  change (U i < U (count (constructorSchema CParam) m u)) in Count.
  destruct (tier_small_cases _ Tier) as [->| ->].
  - apply named. pose proof (Valid i Count) as Chain0. unfold Head in Chain0.
    rewrite AguaLPendingParamRows.scalar,(AguaLFrontIdGet.front_id_ld64 _ _ _ _ Read) in Chain0.
    exact Chain0.
  - rewrite Empty,zero_unsigned in Count. pose proof (U_range i). lia.
Qed.
End AguaLPendingParamStartChain.
