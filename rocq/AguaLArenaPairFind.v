(** Fully discharged logical lookup for two bounded word fields. Accessors
    instantiate either packed halves or separate record words. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaProbe AguaLArenaProbeOutcome
  AguaLArenaStoreProbe AguaLArenaStoreMiss AguaLArenaExactProbe AguaLArenaFindRenaming
  AguaLArenaKeyedProbe AguaLArenaKeyedFindCall AguaLArenaPackKey.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaProbe AguaLArenaProbeOutcome
  AguaLArenaStoreProbe AguaLArenaStoreMiss AguaLArenaExactProbe AguaLArenaFindRenaming
  AguaLArenaKeyedProbe AguaLArenaKeyedFindCall AguaLArenaPackKey.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPairFind.
Definition pairEq (a b:word*word) := eqb (fst a) (fst b) && eqb (snd a) (snd b).
Definition PairTier D kind schema (lo hi:mem->word->word->word) hashKey m t tb :=
  TierRelation (word*word) D kind schema pairEq
    (fun m t i key=>lo m t i=fst key /\ hi m t i=snd key)
    (fun m t i=>hashKey (lo m t i) (hi m t i))
    (fun m t i key=>U (lo m t i)<4294967296 /\ U (hi m t i)<4294967296 /\ key=packKey (lo m t i) (hi m t i)) m t tb.
Definition PairFindResult D kind schema tier (tb:table (word*word) (handle kind) D) key values :=
  (exists i j d,values=[W 1;i;j;d] /\ find pairEq tb key=Some (decode (makeHandle schema tier i))) \/
  (exists j d,values=[W 0;W 0;j;d] /\ find pairEq tb key=None).
Local Opaque U W probe packKey.
Theorem pair_find_correct D kind schema lo hi hashKey a b p name fuel state tier tb values final :
  U a<4294967296 -> U b<4294967296 ->
  lookup p name=Some (exactKeyedFind (slotArray schema) 2) ->
  PairTier D kind schema lo hi hashKey (heap state) tier tb -> TierLayout schema (heap state) tier ->
  invoke p (exec p fuel) name [tier;a;b;hashKey a b] state=Ok (values,final) ->
  final=state /\ PairFindResult D kind schema tier tb (a,b) values.
Proof.
  intros A B Lookup Rel Layout Run.
  destruct (keyed_find_invoke p name (slotArray schema) 2 fuel state tier [a;b] (hashKey a b) values final eq_refl Lookup Run)
    as [Values [State Nonempty]]; split; [exact State|].
  set (mt:=fun i=>eqb (lo (heap state) tier i) a && eqb (hi (heap state) tier i) b).
  assert (Match:RecordMatch (word*word) (fun m t i key=>lo m t i=fst key /\ hi m t i=snd key) mt (heap state) tier (a,b)).
  { intros i [x y] [Low High]; unfold mt; cbn [fst snd] in Low,High; rewrite Low,High,andb_true_iff,!eqb_spec.
    split; [intros [-> ->]; reflexivity|intro Same; inversion Same; auto]. }
  assert (Query:QueryKey (fun m t i key=>U (lo m t i)<4294967296 /\ U (hi m t i)<4294967296 /\ key=packKey (lo m t i) (hi m t i))
    mt (heap state) tier true (packKey a b)).
  { intros i K [Low [High Key]]; unfold mt; rewrite andb_true_iff,!eqb_spec; split.
    - intros [L H]; rewrite L,H in Key; exact Key.
    - intros Exact Same; apply pack_key_injective; try assumption; congruence. }
  assert (Hash:forall i,mt i=true -> hashKey (lo (heap state) tier i) (hi (heap state) tier i)=hashKey a b).
  { intros i Same; unfold mt in Same; apply andb_true_iff in Same as [Low High]; apply eqb_spec in Low,High; rewrite Low,High; reflexivity. }
  change (values=storeProbe schema (heap state) tier (fun _=>true) true (packKey a b) (hashKey a b)) in Values.
  assert (Equal:storeProbe schema (heap state) tier (fun _=>true) true (packKey a b) (hashKey a b)=
    storeProbe schema (heap state) tier mt true (packKey a b) (hashKey a b)) by apply exact_probe.
  rewrite Equal in Values.
  pose proof (probe_outcome (words (heap state) (tierA (slotArray schema) tier)) mt true (packKey a b)
    (slotBase (heap state) tier) (slotCount (slotArray schema) (heap state) tier)
    (slotStart (slotArray schema) (heap state) tier)
    (home (hashKey a b) (slotCount (slotArray schema) (heap state) tier)) (W 0)) as Outcome.
  fold (storeProbe schema (heap state) tier mt true (packKey a b) (hashKey a b)) in Outcome.
  rewrite <-Values in Outcome; destruct Outcome as [Empty|[j [d [Step [Miss|Hit]]]]]; [contradiction| |].
  - destruct Miss as [Miss Free]; right; exists j,d; split; [exact Miss|].
    apply store_probe_miss with (s:=schema) (R:=fun m t i key=>lo m t i=fst key /\ hi m t i=snd key)
      (hash:=fun m t i=>hashKey (lo m t i) (hi m t i))
      (KP:=fun m t i key=>U (lo m t i)<4294967296 /\ U (hi m t i)<4294967296 /\ key=packKey (lo m t i) (hi m t i))
      (m:=heap state) (t:=tier) (mt:=mt) (ex:=true) (q:=packKey a b) (qhash:=hashKey a b) (j:=j) (d:=d);
      [exact Rel|exact Layout|exact Match|exact Query|exact Hash|rewrite <-Values; exact Miss].
  - destruct Hit as [Hit Rest]; left; eexists; exists j,d; split; [exact Hit|].
    eapply store_probe_hit; [exact Rel|exact Layout|exact Match|exact Query|rewrite <-Values; exact Hit].
Qed.
Print Assumptions pair_find_correct.
End AguaLArenaPairFind.
