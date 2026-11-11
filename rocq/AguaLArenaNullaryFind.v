(** Fully discharged query obligations for the one-element zero/anonymous
    node types.  The actual nullary find function refines their logical map. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaSlots AguaLArenaProbe AguaLArenaProbeOutcome
  AguaLArenaStoreProbe AguaLArenaStoreMiss AguaLArenaFindCode AguaLArenaFindReady AguaLArenaFindFunction.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaSlots AguaLArenaProbe AguaLArenaProbeOutcome
  AguaLArenaStoreProbe AguaLArenaStoreMiss AguaLArenaFindCode AguaLArenaFindReady AguaLArenaFindFunction.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNullaryFind.
Inductive zeroNode := ZeroNode.
Inductive anonNode := AnonNode.
Definition nullaryHash := W 14695981039346656037.
Definition NullaryTier A D k s m tier tb := TierRelation A D k s (fun _ _=>true)
  (fun _ _ _ _=>True) (fun _ _ _=>nullaryHash) (fun _ _ _ key=>key=W 0) m tier tb.
Definition NullaryFindResult A D k s tier (tb:table A (handle k) D) key values :=
  (exists i j d,values=[W 1;i;j;d] /\ find (fun _ _=>true) tb key=Some (decode (makeHandle s tier i))) \/
  (exists j d,values=[W 0;W 0;j;d] /\ find (fun _ _=>true) tb key=None).
Local Opaque U W probe.
Theorem nullary_find_correct A D k s key : (forall a:A,a=key) ->
  forall p name fuel m tier tb state values final,
  heap state=m -> lookup p name=Some (exactNullaryFind (slotArray s)) ->
  NullaryTier A D k s m tier tb -> TierLayout s m tier ->
  invoke p (exec p fuel) name [tier;nullaryHash] state=Ok (values,final) ->
  final=state /\ NullaryFindResult A D k s tier tb key values.
Proof.
  intros Unique p name fuel m tier tb state values final Heap Lookup Rel Layout Run.
  destruct (exact_find_invoke p name (slotArray s) fuel state tier nullaryHash values final Lookup Run)
    as [Values [State Nonempty]]; split; [exact State|].
  assert (Match:RecordMatch A (fun _ _ _ _=>True) (fun _=>true) m tier key).
  { intros i a _; split; [intro; apply Unique|intro; reflexivity]. }
  assert (Query:QueryKey (fun _ _ _ key=>key=W 0) (fun _=>true) m tier true (W 0)).
  { intros i K Eq; split; [intro; exact Eq|intros; reflexivity]. }
  rewrite Heap in Values; change (values=storeProbe s m tier (fun _=>true) true (W 0) nullaryHash) in Values.
  pose proof (probe_outcome (words m (tierA (slotArray s) tier)) (fun _=>true) true (W 0)
    (slotBase m tier) (slotCount (slotArray s) m tier) (slotStart (slotArray s) m tier)
    (home nullaryHash (slotCount (slotArray s) m tier)) (W 0)) as Outcome.
  fold (storeProbe s m tier (fun _=>true) true (W 0) nullaryHash) in Outcome.
  rewrite <-Values in Outcome; destruct Outcome as [Empty|[j [d [Step [Miss|Hit]]]]]; [contradiction| |].
  - destruct Miss as [Miss Free]; right; exists j,d; split; [exact Miss|].
    apply store_probe_miss with (s:=s) (R:=fun _ _ _ _=>True) (hash:=fun _ _ _=>nullaryHash)
      (KP:=fun _ _ _ key=>key=W 0) (m:=m) (t:=tier) (mt:=fun _=>true) (ex:=true) (q:=W 0)
      (qhash:=nullaryHash) (j:=j) (d:=d); try assumption; [intros; reflexivity|rewrite <-Values; exact Miss].
  - destruct Hit as [Hit Rest]; left; eexists; exists j,d; split; [exact Hit|].
    eapply store_probe_hit; [exact Rel|exact Layout|exact Match|exact Query|rewrite <-Values; exact Hit].
Qed.
Theorem zero_node_unique (a:zeroNode) : a=ZeroNode. Proof. destruct a; reflexivity. Qed.
Theorem anon_node_unique (a:anonNode) : a=AnonNode. Proof. destruct a; reflexivity. Qed.
Print Assumptions nullary_find_correct.
End AguaLArenaNullaryFind.
