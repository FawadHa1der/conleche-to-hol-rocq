(** Discharged logical lookup proof for a single-word record/key, with its
    constructor-specific hash supplied as a pure word function. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaProbe AguaLArenaProbeOutcome
  AguaLArenaStoreProbe AguaLArenaStoreMiss AguaLArenaExactProbe AguaLArenaFindRenaming
  AguaLArenaKeyedProbe AguaLArenaKeyedFindCall AguaLArenaNullaryFind.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaProbe AguaLArenaProbeOutcome
  AguaLArenaStoreProbe AguaLArenaStoreMiss AguaLArenaExactProbe AguaLArenaFindRenaming
  AguaLArenaKeyedProbe AguaLArenaKeyedFindCall AguaLArenaNullaryFind.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaWordFind.
Definition WordTier D kind schema hashKey m t tb :=
  TierRelation word D kind schema eqb (fun m t i key=>field schema m t i (W 0)=key)
    (fun m t i=>hashKey (field schema m t i (W 0)))
    (fun m t i key=>key=field schema m t i (W 0)) m t tb.
Definition WordFindResult D kind schema tier (tb:table word (handle kind) D) key values :=
  (exists i j d,values=[W 1;i;j;d] /\ find eqb tb key=Some (decode (makeHandle schema tier i))) \/
  (exists j d,values=[W 0;W 0;j;d] /\ find eqb tb key=None).
Local Opaque U W probe.
Theorem word_find_correct D kind schema hashKey key p name fuel state tier tb values final :
  lookup p name=Some (exactKeyedFind (slotArray schema) 1) ->
  WordTier D kind schema hashKey (heap state) tier tb -> TierLayout schema (heap state) tier ->
  invoke p (exec p fuel) name [tier;key;hashKey key] state=Ok (values,final) ->
  final=state /\ WordFindResult D kind schema tier tb key values.
Proof.
  intros Lookup Rel Layout Run.
  destruct (keyed_find_invoke p name (slotArray schema) 1 fuel state tier [key] (hashKey key) values final eq_refl Lookup Run)
    as [Values [State Nonempty]]; split; [exact State|].
  set (mt:=fun i=>eqb (field schema (heap state) tier i (W 0)) key).
  assert (Match:RecordMatch word (fun m t i key=>field schema m t i (W 0)=key) mt (heap state) tier key).
  { intros i a Record; unfold mt; rewrite Record; apply eqb_spec. }
  assert (Query:QueryKey (fun m t i key=>key=field schema m t i (W 0)) mt (heap state) tier true key).
  { intros i K Record; unfold mt; split; [intro Same; apply eqb_spec in Same; congruence|intros Exact Same; apply eqb_spec; congruence]. }
  assert (Hash:forall i,mt i=true -> hashKey (field schema (heap state) tier i (W 0))=hashKey key).
  { intros i Same; unfold mt in Same; apply eqb_spec in Same; rewrite Same; reflexivity. }
  change (values=storeProbe schema (heap state) tier (fun _=>true) true key (hashKey key)) in Values.
  assert (Equal:storeProbe schema (heap state) tier (fun _=>true) true key (hashKey key)=
    storeProbe schema (heap state) tier mt true key (hashKey key)) by (apply exact_probe).
  rewrite Equal in Values.
  pose proof (probe_outcome (words (heap state) (tierA (slotArray schema) tier)) mt true key
    (slotBase (heap state) tier) (slotCount (slotArray schema) (heap state) tier)
    (slotStart (slotArray schema) (heap state) tier)
    (home (hashKey key) (slotCount (slotArray schema) (heap state) tier)) (W 0)) as Outcome.
  fold (storeProbe schema (heap state) tier mt true key (hashKey key)) in Outcome.
  rewrite <-Values in Outcome; destruct Outcome as [Empty|[j [d [Step [Miss|Hit]]]]]; [contradiction| |].
  - destruct Miss as [Miss Free]; right; exists j,d; split; [exact Miss|].
    apply store_probe_miss with (s:=schema) (R:=fun m t i key=>field schema m t i (W 0)=key)
      (hash:=fun m t i=>hashKey (field schema m t i (W 0)))
      (KP:=fun m t i key=>key=field schema m t i (W 0)) (m:=heap state) (t:=tier)
      (mt:=mt) (ex:=true) (q:=key) (qhash:=hashKey key) (j:=j) (d:=d);
      [exact Rel|exact Layout|exact Match|exact Query|exact Hash|rewrite <-Values; exact Miss].
  - destruct Hit as [Hit Rest]; left; eexists; exists j,d; split; [exact Hit|].
    eapply store_probe_hit; [exact Rel|exact Layout|exact Match|exact Query|rewrite <-Values; exact Hit].
Qed.
Print Assumptions word_find_correct.
End AguaLArenaWordFind.
