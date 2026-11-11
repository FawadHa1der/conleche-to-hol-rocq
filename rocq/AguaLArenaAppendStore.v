(** Both complete tables, the scratch flag, controls and layouts after append. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaStoreProbeFree
  AguaLArenaAppend AguaLArenaAppendControl AguaLArenaAppendLayout AguaLArenaAppendContracts
  AguaLArenaProbeAppend AguaLArenaAppendOtherTier.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaStoreProbeFree
  AguaLArenaAppend AguaLArenaAppendControl AguaLArenaAppendLayout AguaLArenaAppendContracts
  AguaLArenaProbeAppend AguaLArenaAppendOtherTier.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaAppendStore.
Lemma zero_small : U (W 0)<2.
Proof. reflexivity. Qed.
Lemma one_small : U (W 1)<2.
Proof. reflexivity. Qed.
Lemma zero_one_distinct : W 0<>W 1.
Proof. discriminate. Qed.
Local Opaque U W add mul sub eqb.
Theorem append_store_persistent A D k s eq R hash KP m persistent scratch mt ex q qhash key j d vs dd :
  SchemaWF s -> EqbLaw eq -> StoreRelation A D k s eq R hash KP m false persistent scratch ->
  RecordFrame A s R hash -> KeyFrame s hash KP -> NewRecord A s R hash KP m vs key qhash q ->
  RecordMatch A R mt m (W 0) key -> QueryKey KP mt m (W 0) ex q ->
  (forall i,mt i=true -> hash m (W 0) i=qhash) ->
  storeProbe s m (W 0) mt ex q qhash=[W 0;W 0;j;d] ->
  PushRoom s m (W 0) -> Z.of_nat (List.length vs)=U (recordWidth s) ->
  StoreRelation A D k s eq R hash KP (appendRecord s m (W 0) vs j (count s m (W 0)) q) false
    (push eq persistent key dd (decode (makeHandle s (W 0) (count s m (W 0))))) scratch.
Proof.
  intros WF Law [[Ctl Base] [Open [Persistent [Scratch Grow]]]] RF KF New Match Query Hash Probe Room Length.
  destruct Grow as [Layout0 Layout1].
  pose proof (proj1 (store_probe_free_slot s m (W 0) mt ex q qhash j d Layout0 Probe)) as J.
  assert (Closed:readWord m (tier0 1) (W 1)=W 0).
  { apply Bool.negb_false_iff in Open; apply eqb_spec in Open; exact Open. }
  unfold StoreRelation; split.
  - rewrite append_size,append_generation by (try assumption; exact zero_small); split; assumption.
  - rewrite append_open by (try assumption; exact zero_small); split; [exact Open|split].
    + apply probe_append_tier with (mt:=mt) (ex:=ex) (qhash:=qhash) (d:=d); try assumption;
        [exact zero_small|intros; exact Closed].
    + split.
      * apply append_other_tier; try assumption; try exact zero_small; try exact one_small;
          [exact zero_one_distinct|exact (proj1 Room)].
      * apply append_grow_relation; try assumption; [exact zero_small|split; assumption].
Qed.
Theorem append_store_scratch A D k s eq R hash KP m on persistent scratch mt ex q qhash key j d vs dd :
  SchemaWF s -> EqbLaw eq -> StoreRelation A D k s eq R hash KP m on persistent scratch ->
  RecordFrame A s R hash -> KeyFrame s hash KP -> NewRecord A s R hash KP m vs key qhash q ->
  RecordMatch A R mt m (W 1) key -> QueryKey KP mt m (W 1) ex q ->
  (forall i,mt i=true -> hash m (W 1) i=qhash) ->
  storeProbe s m (W 1) mt ex q qhash=[W 0;W 0;j;d] ->
  PushRoom s m (W 1) -> Z.of_nat (List.length vs)=U (recordWidth s) ->
  StoreRelation A D k s eq R hash KP (appendRecord s m (W 1) vs j (count s m (W 1)) q) on
    persistent (push eq scratch key dd (decode (makeHandle s (W 1) (count s m (W 1))))).
Proof.
  intros WF Law [[Ctl Base] [Open [Persistent [Scratch Grow]]]] RF KF New Match Query Hash Probe Room Length.
  destruct Grow as [Layout0 Layout1].
  pose proof (proj1 (store_probe_free_slot s m (W 1) mt ex q qhash j d Layout1 Probe)) as J.
  unfold StoreRelation; split.
  - rewrite append_size,append_generation by (try assumption; exact one_small); split; assumption.
  - rewrite append_open by (try assumption; exact one_small); split; [exact Open|split].
    + apply append_other_tier; try assumption; try exact zero_small; try exact one_small.
      * intro Bad; apply zero_one_distinct; symmetry; exact Bad.
      * exact (proj1 Room).
    + split.
      * apply probe_append_tier with (mt:=mt) (ex:=ex) (qhash:=qhash) (d:=d); try assumption;
          [exact one_small|intros Bad; exfalso; apply zero_one_distinct; symmetry; exact Bad].
      * apply append_grow_relation; try assumption; [exact one_small|split; assumption].
Qed.
Print Assumptions append_store_persistent.
Print Assumptions append_store_scratch.
End AguaLArenaAppendStore.
