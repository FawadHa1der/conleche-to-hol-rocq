(** Retain real probe-index bounds and successful push capacity through
    the exact persistent/scratch control flow. This closes the gap between
    equality of decoded handles and equality of returned 64-bit words.
    Source branches and original physical-store outcomes remain unchanged.
    No totality, post-store premise or ghost/physical hash equality is used. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaTable
 AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaProbeIndexBounds
 AguaLArenaWordFind AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaPackKey
 AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaGrowHash
 AguaLArenaWordAppend AguaLArenaWordPushInvoke AguaLArenaWordInternCode AguaLArenaWordInternControl
 AguaLArenaWordInternFind AguaLArenaWordInternPush AguaLArenaWordInternOutcome AguaLArenaWordInternModel
 AguaLArenaLevelColumnPushInvoke AguaLArenaColumnWordRelation AguaLArenaLevelColumnCode
 AguaLArenaLevelInternPush AguaLArenaLevelInternOutcome
 AguaLArenaPairColumnPushInvoke AguaLArenaColumnPackedRelation AguaLArenaPairColumnCode
 AguaLArenaPackedInternCode AguaLArenaPairLevelInternCode AguaLArenaPairLevelInternPrepare
 AguaLArenaPackedInternControl AguaLArenaPackedInternFind AguaLArenaPairLevelInternPush
 AguaLArenaPairLevelInternOutcome AguaLTypedLevelInternCapacity.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaTable
 AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaProbeIndexBounds
 AguaLArenaWordFind AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaPackKey
 AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaGrowHash
 AguaLArenaWordAppend AguaLArenaWordPushInvoke AguaLArenaWordInternCode AguaLArenaWordInternControl
 AguaLArenaWordInternFind AguaLArenaWordInternPush AguaLArenaWordInternOutcome AguaLArenaWordInternModel
 AguaLArenaLevelColumnPushInvoke AguaLArenaColumnWordRelation AguaLArenaLevelColumnCode
 AguaLArenaLevelInternPush AguaLArenaLevelInternOutcome
 AguaLArenaPairColumnPushInvoke AguaLArenaColumnPackedRelation AguaLArenaPairColumnCode
 AguaLArenaPackedInternCode AguaLArenaPairLevelInternCode AguaLArenaPairLevelInternPrepare
 AguaLArenaPackedInternControl AguaLArenaPackedInternFind AguaLArenaPairLevelInternPush
 AguaLArenaPairLevelInternOutcome AguaLTypedLevelInternCapacity.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLTypedLevelInternExecution.
Local Opaque U W.

Lemma typed_word_probe_fit D kind schema m tr tb key i j d base :
 SchemaWF schema -> U tr<2 -> base=makeHandle schema tr(W 0) ->
 WordTier D kind schema fnvWord m tr tb -> TierLayout schema m tr ->
 keyedProbe(slotArray schema)m tr(fnvWord key)key=[W 1;i;j;d] ->
 U(add base i)<hmodulus.
Proof.
 intros WF Tier Base Rel Layout Probe.
 change(storeProbe schema m tr(fun _=>true)true key(fnvWord key)=[W 1;i;j;d])in Probe.
 pose proof(proj2(store_probe_hit_index_bounds word D kind schema eqb
  (fun m t i key=>field schema m t i(W 0)=key)
  (fun m t i=>fnvWord(field schema m t i(W 0)))
  (fun m t i key=>key=field schema m t i(W 0))m tr tb
  (fun _=>true)true key(fnvWord key)i j d Rel Layout Probe))as Bound.
 rewrite Base,<-(handle_from_base schema tr i);apply schema_handle_fit;assumption.
Qed.

Lemma typed_pair_probe_fit kind schema m tr tb a b i j d base :
 SchemaWF schema -> U tr<2 -> base=makeHandle schema tr(W 0) ->
 PairTier word kind schema(packedFieldLow schema)(packedFieldHigh schema)fnvPair m tr tb ->
 TierLayout schema m tr ->
 keyedProbe(slotArray schema)m tr(fnvPair a b)(packKey a b)=[W 1;i;j;d] ->
 U(add base i)<hmodulus.
Proof.
 intros WF Tier Base Rel Layout Probe.
 change(storeProbe schema m tr(fun _=>true)true(packKey a b)(fnvPair a b)=[W 1;i;j;d])in Probe.
 pose proof(proj2(store_probe_hit_index_bounds(word*word)word kind schema pairEq
  (fun m t i key=>packedFieldLow schema m t i=fst key /\ packedFieldHigh schema m t i=snd key)
  (fun m t i=>fnvPair(packedFieldLow schema m t i)(packedFieldHigh schema m t i))
  (fun m t i key=>U(packedFieldLow schema m t i)<4294967296 /\
   U(packedFieldHigh schema m t i)<4294967296 /\
   key=packKey(packedFieldLow schema m t i)(packedFieldHigh schema m t i))
  m tr tb(fun _=>true)true(packKey a b)(fnvPair a b)i j d Rel Layout Probe))as Bound.
 rewrite Base,<-(handle_from_base schema tr i);apply schema_handle_fit;assumption.
Qed.

Lemma typed_pushed_count_fit A D kind schema eq R hash KP m mf tr tb key dd h base :
 SchemaWF schema -> U tr<2 -> base=makeHandle schema tr(W 0) ->
 TierRelation A D kind schema eq R hash KP m tr tb ->
 TierRelation A D kind schema eq R hash KP mf tr(push eq tb key dd h) ->
 U(add base(count schema m tr))<hmodulus.
Proof.
 intros WF Tier Base Before After;rewrite Base,<-(handle_from_base schema tr(count schema m tr)).
 apply schema_handle_fit;[exact WF|exact Tier|].
 rewrite(proj1 Before);eapply pushed_tier_capacity;exact After.
Qed.

Local Opaque keyedProbe.

Theorem typed_word_scratch_body D kind schema p fuel findName pushName sb s on persistent scratch r final dd :
  sb=makeHandle schema(W 1)(W 0) -> SchemaWF schema -> recordWidth schema=W 1 -> locals s 1=fnvWord (locals s 0) ->
  WordStore D kind schema fnvWord (heap s) on persistent scratch ->
  lookup p findName=Some (exactKeyedFind (slotArray schema) 1) -> lookup p pushName=Some (completeWordPush schema) ->
  step p (exec p fuel) (wordScratch findName pushName sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ U value<hmodulus /\
    ((exists i,value=add sb i /\ find eqb scratch (locals s 0)=Some (decode (makeHandle schema (W 1) i)) /\ heap final=heap s) \/
    (value=add sb (count schema (heap s) (W 1)) /\ find eqb scratch (locals s 0)=None /\
      WordStore D kind schema fnvWord (heap final) on persistent
        (push eqb scratch (locals s 0) dd (decode (makeHandle schema (W 1) (count schema (heap s) (W 1))))))).
Proof.
  intros SB WF Width Hash Rel FindLookup PushLookup Run.
  pose proof Rel as [_ [_ [Persistent [Scratch [Layout0 Layout1]]]]].
  unfold wordScratch in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (wordFindCall findName (W 1)) s) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (word_find_call D kind schema p fuel findName (W 1) s scratch signal mid
    Hash FindLookup Scratch Layout1 Call) as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite word_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists(add sb i);split;[reflexivity|split].
    + exact(typed_word_probe_fit D kind schema(heap s)(W 1)scratch(locals s 0)i j d sb WF ltac:(reflexivity) SB Scratch Layout1(eq_sym Probe)).
    + left;exists i;exact(conj eq_refl(conj Found eq_refl)).
  - rewrite word_hit_zero in Run by reflexivity; cbn [bind] in Run.
    set (ready:=setLocs s [3%nat;4%nat;5%nat;6%nat] [W 0;W 0;j;d]) in *.
    destruct (step p (exec p fuel) (wordPushCall pushName (W 1)) ready) as [[signal after]|err] eqn:Push;
      cbn [bind] in Run; [|discriminate].
    assert (MissProbe:keyedProbe (slotArray schema) (heap ready) (W 1) (fnvWord (locals ready 0)) (locals ready 0)=
      [W 0;W 0;locals ready 5;d]) by (symmetry; exact Probe).
    destruct (word_push_call_scratch D kind schema p fuel pushName ready on persistent scratch d signal after dd
      WF Width Rel MissProbe PushLookup Push) as [Signal [Index Updated]].
    subst signal; rewrite word_return in Run; rewrite Index in Run.
    injection Run as Signal Output; subst r final.
    exists(add sb(count schema(heap s)(W 1)));split;[reflexivity|split].
    + eapply typed_pushed_count_fit;[exact WF|reflexivity|exact SB|exact Scratch|].
      exact(proj1(proj2(proj2(proj2 Updated)))).
    + right;exact(conj eq_refl(conj Missing Updated)).
Qed.
Print Assumptions typed_word_scratch_body.

Theorem typed_word_intern_body D kind schema p fuel findName pushName pb sb s on persistent scratch r final dd :
  WordBases schema pb sb -> SchemaWF schema -> recordWidth schema=W 1 -> WordStore D kind schema fnvWord (heap s) on persistent scratch ->
  lookup p findName=Some (exactKeyedFind (slotArray schema) 1) -> lookup p pushName=Some (completeWordPush schema) ->
  step p (exec p fuel) (wordInternBody findName pushName pb sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ U value<hmodulus /\ WordInternOutcome D kind schema pb sb (locals s 0) dd (heap s) on persistent scratch value (heap final).
Proof.
  intros [PB SB] WF Width Rel FindLookup PushLookup Run.
  pose proof Rel as [_ [Open [Persistent [Scratch [Layout0 Layout1]]]]].
  change (step p (exec p fuel) (Seq (wordFindCall findName (W 0)) (Seq (wordHit pb)
    (Seq (Ite wordOpen (wordScratch findName pushName sb) Skip) (Seq (wordPushCall pushName (W 0)) (wordReturn pb)))))
    (setLoc s 1 (fnvWord (locals s 0)))=Ok (r,final)) in Run.
  set (start:=setLoc s 1 (fnvWord (locals s 0))) in *.
  cbn [step] in Run.
  destruct (step p (exec p fuel) (wordFindCall findName (W 0)) start) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (word_find_call D kind schema p fuel findName (W 0) start persistent signal mid
    eq_refl FindLookup Persistent Layout0 Call) as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite word_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists(add pb i);split;[reflexivity|split].
    + exact(typed_word_probe_fit D kind schema(heap s)(W 0)persistent(locals s 0)i j d pb WF ltac:(reflexivity) PB Persistent Layout0(eq_sym Probe)).
    + left;exists i;exact(conj eq_refl(conj Found eq_refl)).
  - rewrite word_hit_zero in Run by reflexivity; cbn [bind step] in Run.
    set (ready:=setLocs start [3%nat;4%nat;5%nat;6%nat] [W 0;W 0;j;d]) in *.
    destruct (evalC wordOpen ready) as [opened|err] eqn:Opened; cbn [bind] in Run; [|discriminate].
    assert (On:opened=on) by (apply word_open_read with (s:=ready); assumption).
    subst opened; destruct on.
    + destruct (step p (exec p fuel) (wordScratch findName pushName sb) ready) as [[signal after]|err] eqn:Branch;
        cbn [bind] in Run; [|discriminate].
      destruct (typed_word_scratch_body D kind schema p fuel findName pushName sb ready true persistent scratch signal after dd
        SB WF Width eq_refl Rel FindLookup PushLookup Branch) as [value [Signal [Fit [Hit|Push]]]].
      * subst signal; injection Run as Signal Output; subst r final.
        exists value;split;[reflexivity|split;[exact Fit|right;left;exact(conj Missing(conj eq_refl Hit))]].
      * subst signal; injection Run as Signal Output; subst r final.
        exists value;split;[reflexivity|split;[exact Fit|right;right;right]].
        destruct Push as [Value [Miss Updated]]; exact (conj Missing (conj eq_refl (conj Miss (conj Value Updated)))).
    + cbn [step bind] in Run.
      destruct (step p (exec p fuel) (wordPushCall pushName (W 0)) ready) as [[signal after]|err] eqn:Push;
        cbn [bind] in Run; [|discriminate].
      assert (MissProbe:keyedProbe (slotArray schema) (heap ready) (W 0) (fnvWord (locals ready 0)) (locals ready 0)=
        [W 0;W 0;locals ready 5;d]) by (symmetry; exact Probe).
      destruct (word_push_call_persistent D kind schema p fuel pushName ready persistent scratch d signal after dd
        WF Width Rel MissProbe PushLookup Push) as [Signal [Index Updated]].
      subst signal; rewrite word_return in Run; rewrite Index in Run.
      injection Run as Signal Output; subst r final.
      exists(add pb(count schema(heap s)(W 0)));split;[reflexivity|split].
      * eapply typed_pushed_count_fit;[exact WF|reflexivity|exact PB|exact Persistent|].
        exact(proj1(proj2(proj2 Updated))).
      * right;right;left;exact(conj Missing(conj eq_refl(conj eq_refl Updated))).
Qed.
Print Assumptions typed_word_intern_body.

Theorem typed_word_intern_invoke D kind schema p fuel name findName pushName pb sb state key values final on persistent scratch dd :
  WordBases schema pb sb -> SchemaWF schema -> recordWidth schema=W 1 -> WordStore D kind schema fnvWord (heap state) on persistent scratch ->
  lookup p findName=Some (exactKeyedFind (slotArray schema) 1) -> lookup p pushName=Some (completeWordPush schema) ->
  lookup p name=Some (exactWordIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [key] state=Ok (values,final) ->
  exists value,values=[value] /\ locals final=locals state /\ U value<hmodulus /\
    WordInternOutcome D kind schema pb sb key dd (heap state) on persistent scratch value (heap final).
Proof.
  intros Bases WF Width Rel Find Push Lookup Run; apply invoke_body with (fd:=exactWordIntern findName pushName pb sb) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (wordInternBody findName pushName pb sb)
    (State (heap state) (localsInit [key]))=Ok (r,last)) in Body.
  destruct (typed_word_intern_body D kind schema p fuel findName pushName pb sb (State (heap state) (localsInit [key]))
    on persistent scratch r last dd Bases WF Width Rel Find Push Body) as [value [Signal Post]].
  subst r; cbn [retVal] in Values; exists value; split; [exact Values|]; subst final; split; [reflexivity|exact Post].
Qed.
Print Assumptions typed_word_intern_invoke.

Theorem typed_level_scratch_body kind schema col table p fuel findName pushName sb s on persistent scratch r final dd :
  sb=makeHandle schema(W 1)(W 0) -> SchemaWF schema -> recordWidth schema=W 1 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema -> locals s 1=fnvWord (locals s 0) ->
  WordColumnStore word kind schema col (W 0) (fun x=>x) fnvWord (heap s) on persistent scratch ->
  dd=levelHasParam table (heap s) (locals s 0) ->
  lookup p findName=Some (exactKeyedFind (slotArray schema) 1) -> lookup p pushName=Some (completeLevelColumnPush schema col table) ->
  step p (exec p fuel) (wordScratch findName pushName sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ U value<hmodulus /\
    ((exists i,value=add sb i /\ find eqb scratch (locals s 0)=Some (decode (makeHandle schema (W 1) i)) /\ heap final=heap s) \/
    (value=add sb (count schema (heap s) (W 1)) /\ find eqb scratch (locals s 0)=None /\
      WordColumnStore word kind schema col (W 0) (fun x=>x) fnvWord (heap final) on persistent
        (push eqb scratch (locals s 0) dd (decode (makeHandle schema (W 1) (count schema (heap s) (W 1))))))).
Proof.
  intros SB WF Width C R S Hash Rel Derived FindLookup PushLookup Run.
  pose proof (proj1 Rel) as [_ [_ [Persistent [Scratch [Layout0 Layout1]]]]].
  unfold wordScratch in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (wordFindCall findName (W 1)) s) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (word_find_call word kind schema p fuel findName (W 1) s scratch signal mid
    Hash FindLookup Scratch Layout1 Call) as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite word_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists(add sb i);split;[reflexivity|split].
    + exact(typed_word_probe_fit word kind schema(heap s)(W 1)scratch(locals s 0)i j d sb WF ltac:(reflexivity) SB Scratch Layout1(eq_sym Probe)).
    + left;exists i;exact(conj eq_refl(conj Found eq_refl)).
  - rewrite word_hit_zero in Run by reflexivity; cbn [bind] in Run.
    set (ready:=setLocs s [3%nat;4%nat;5%nat;6%nat] [W 0;W 0;j;d]) in *.
    destruct (step p (exec p fuel) (wordPushCall pushName (W 1)) ready) as [[signal after]|err] eqn:Push;
      cbn [bind] in Run; [|discriminate].
    assert (MissProbe:keyedProbe (slotArray schema) (heap ready) (W 1) (fnvWord (locals ready 0)) (locals ready 0)=
      [W 0;W 0;locals ready 5;d]) by (symmetry; exact Probe).
    destruct (level_push_call_scratch kind schema col table p fuel pushName ready on persistent scratch d signal after dd
      WF Width C R S Rel MissProbe Derived PushLookup Push) as [Signal [Index Updated]].
    subst signal; rewrite word_return in Run; rewrite Index in Run.
    injection Run as Signal Output; subst r final.
    exists(add sb(count schema(heap s)(W 1)));split;[reflexivity|split].
    + eapply typed_pushed_count_fit;[exact WF|reflexivity|exact SB|exact Scratch|].
      exact(proj1(proj2(proj2(proj2 (proj1 Updated))))).
    + right;exact(conj eq_refl(conj Missing Updated)).
Qed.
Print Assumptions typed_level_scratch_body.

Theorem typed_level_intern_body kind schema col table p fuel findName pushName pb sb s on persistent scratch r final dd :
  WordBases schema pb sb -> SchemaWF schema -> recordWidth schema=W 1 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema -> WordColumnStore word kind schema col (W 0) (fun x=>x) fnvWord (heap s) on persistent scratch ->
  dd=levelHasParam table (heap s) (locals s 0) ->
  lookup p findName=Some (exactKeyedFind (slotArray schema) 1) -> lookup p pushName=Some (completeLevelColumnPush schema col table) ->
  step p (exec p fuel) (wordInternBody findName pushName pb sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ U value<hmodulus /\ LevelInternOutcome kind schema col pb sb (locals s 0) dd (heap s) on persistent scratch value (heap final).
Proof.
  intros [PB SB] WF Width C R S Rel Derived FindLookup PushLookup Run.
  pose proof (proj1 Rel) as [_ [Open [Persistent [Scratch [Layout0 Layout1]]]]].
  change (step p (exec p fuel) (Seq (wordFindCall findName (W 0)) (Seq (wordHit pb)
    (Seq (Ite wordOpen (wordScratch findName pushName sb) Skip) (Seq (wordPushCall pushName (W 0)) (wordReturn pb)))))
    (setLoc s 1 (fnvWord (locals s 0)))=Ok (r,final)) in Run.
  set (start:=setLoc s 1 (fnvWord (locals s 0))) in *.
  cbn [step] in Run.
  destruct (step p (exec p fuel) (wordFindCall findName (W 0)) start) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (word_find_call word kind schema p fuel findName (W 0) start persistent signal mid
    eq_refl FindLookup Persistent Layout0 Call) as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite word_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists(add pb i);split;[reflexivity|split].
    + exact(typed_word_probe_fit word kind schema(heap s)(W 0)persistent(locals s 0)i j d pb WF ltac:(reflexivity) PB Persistent Layout0(eq_sym Probe)).
    + left;exists i;exact(conj eq_refl(conj Found eq_refl)).
  - rewrite word_hit_zero in Run by reflexivity; cbn [bind step] in Run.
    set (ready:=setLocs start [3%nat;4%nat;5%nat;6%nat] [W 0;W 0;j;d]) in *.
    destruct (evalC wordOpen ready) as [opened|err] eqn:Opened; cbn [bind] in Run; [|discriminate].
    assert (On:opened=on) by (apply word_open_read with (s:=ready); assumption).
    subst opened; destruct on.
    + destruct (step p (exec p fuel) (wordScratch findName pushName sb) ready) as [[signal after]|err] eqn:Branch;
        cbn [bind] in Run; [|discriminate].
      destruct (typed_level_scratch_body kind schema col table p fuel findName pushName sb ready true persistent scratch signal after dd
        SB WF Width C R S eq_refl Rel Derived FindLookup PushLookup Branch) as [value [Signal [Fit [Hit|Push]]]].
      * subst signal; injection Run as Signal Output; subst r final.
        exists value;split;[reflexivity|split;[exact Fit|right;left;exact(conj Missing(conj eq_refl Hit))]].
      * subst signal; injection Run as Signal Output; subst r final.
        exists value;split;[reflexivity|split;[exact Fit|right;right;right]].
        destruct Push as [Value [Miss Updated]]; exact (conj Missing (conj eq_refl (conj Miss (conj Value Updated)))).
    + cbn [step bind] in Run.
      destruct (step p (exec p fuel) (wordPushCall pushName (W 0)) ready) as [[signal after]|err] eqn:Push;
        cbn [bind] in Run; [|discriminate].
      assert (MissProbe:keyedProbe (slotArray schema) (heap ready) (W 0) (fnvWord (locals ready 0)) (locals ready 0)=
        [W 0;W 0;locals ready 5;d]) by (symmetry; exact Probe).
      destruct (level_push_call_persistent kind schema col table p fuel pushName ready persistent scratch d signal after dd
        WF Width C R S Rel MissProbe Derived PushLookup Push) as [Signal [Index Updated]].
      subst signal; rewrite word_return in Run; rewrite Index in Run.
      injection Run as Signal Output; subst r final.
      exists(add pb(count schema(heap s)(W 0)));split;[reflexivity|split].
      * eapply typed_pushed_count_fit;[exact WF|reflexivity|exact PB|exact Persistent|].
        exact(proj1(proj2(proj2 (proj1 Updated)))).
      * right;right;left;exact(conj Missing(conj eq_refl(conj eq_refl Updated))).
Qed.
Print Assumptions typed_level_intern_body.

Theorem typed_level_intern_invoke kind schema col table p fuel name findName pushName pb sb state key values final on persistent scratch dd :
  WordBases schema pb sb -> SchemaWF schema -> recordWidth schema=W 1 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema -> WordColumnStore word kind schema col (W 0) (fun x=>x) fnvWord (heap state) on persistent scratch ->
  dd=levelHasParam table (heap state) key ->
  lookup p findName=Some (exactKeyedFind (slotArray schema) 1) -> lookup p pushName=Some (completeLevelColumnPush schema col table) ->
  lookup p name=Some (exactWordIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [key] state=Ok (values,final) ->
  exists value,values=[value] /\ locals final=locals state /\ U value<hmodulus /\
    LevelInternOutcome kind schema col pb sb key dd (heap state) on persistent scratch value (heap final).
Proof.
  intros Bases WF Width C R S Rel Derived Find Push Lookup Run; apply invoke_body with (fd:=exactWordIntern findName pushName pb sb) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (wordInternBody findName pushName pb sb)
    (State (heap state) (localsInit [key]))=Ok (r,last)) in Body.
  destruct (typed_level_intern_body kind schema col table p fuel findName pushName pb sb (State (heap state) (localsInit [key]))
    on persistent scratch r last dd Bases WF Width C R S Rel Derived Find Push Body) as [value [Signal Post]].
  subst r; cbn [retVal] in Values; exists value; split; [exact Values|]; subst final; split; [reflexivity|exact Post].
Qed.
Print Assumptions typed_level_intern_invoke.

Theorem typed_pair_level_scratch_body kind schema col table p fuel findName pushName sb s on persistent scratch r final dd :
  sb=makeHandle schema(W 1)(W 0) -> SchemaWF schema -> recordWidth schema=W 1 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema -> locals s 2=fnvPair (locals s 0) (locals s 1) ->
  U (locals s 0)<4294967296 -> U (locals s 1)<4294967296 ->
  PackedColumnStore word kind schema col (W 0) (fun x=>x) fnvPair (heap s) on persistent scratch ->
  dd=pairHasParam table (heap s) (locals s 0) (locals s 1) ->
  lookup p findName=Some (exactKeyedFind (slotArray schema) 2) -> lookup p pushName=Some (completePairColumnPush schema col table) ->
  step p (exec p fuel) (packedScratch findName pushName sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ U value<hmodulus /\
    ((exists i,value=add sb i /\ find pairEq scratch (locals s 0,locals s 1)=Some (decode (makeHandle schema (W 1) i)) /\ heap final=heap s) \/
    (value=add sb (count schema (heap s) (W 1)) /\ find pairEq scratch (locals s 0,locals s 1)=None /\
      PackedColumnStore word kind schema col (W 0) (fun x=>x) fnvPair (heap final) on persistent
        (push pairEq scratch (locals s 0,locals s 1) dd (decode (makeHandle schema (W 1) (count schema (heap s) (W 1))))))).
Proof.
  intros SB WF Width C R S Hash A B Rel Derived FindLookup PushLookup Run.
  pose proof (proj1 Rel) as [_ [_ [Persistent [Scratch [Layout0 Layout1]]]]].
  unfold packedScratch in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (packedFindCall findName (W 1)) s) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (packed_find_call word kind schema p fuel findName (W 1) s scratch signal mid
    Hash A B FindLookup Scratch Layout1 Call) as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite packed_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists(add sb i);split;[reflexivity|split].
    + exact(typed_pair_probe_fit kind schema(heap s)(W 1)scratch(locals s 0)(locals s 1)i j d sb WF ltac:(reflexivity) SB Scratch Layout1(eq_sym Probe)).
    + left;exists i;exact(conj eq_refl(conj Found eq_refl)).
  - rewrite packed_hit_zero in Run by reflexivity; cbn [bind] in Run.
    set (ready:=setLocs s [4%nat;5%nat;6%nat;7%nat] [W 0;W 0;j;d]) in *.
    destruct (step p (exec p fuel) (packedPushCall pushName (W 1)) ready) as [[signal after]|err] eqn:Push;
      cbn [bind] in Run; [|discriminate].
    assert (MissProbe:keyedProbe (slotArray schema) (heap ready) (W 1) (fnvPair (locals ready 0) (locals ready 1)) (packKey (locals ready 0) (locals ready 1))=
      [W 0;W 0;locals ready 6;d]) by (symmetry; exact Probe).
    destruct (pair_level_push_call_scratch kind schema col table p fuel pushName ready on persistent scratch d signal after dd
      WF Width C R S A B Rel MissProbe Derived PushLookup Push) as [Signal [Index Updated]].
    subst signal; rewrite packed_return in Run; rewrite Index in Run.
    injection Run as Signal Output; subst r final.
    exists(add sb(count schema(heap s)(W 1)));split;[reflexivity|split].
    + eapply typed_pushed_count_fit;[exact WF|reflexivity|exact SB|exact Scratch|].
      exact(proj1(proj2(proj2(proj2 (proj1 Updated))))).
    + right;exact(conj eq_refl(conj Missing Updated)).
Qed.
Print Assumptions typed_pair_level_scratch_body.

Theorem typed_pair_level_intern_tail kind schema col table p fuel findName pushName pb sb s on persistent scratch r final dd :
  WordBases schema pb sb -> SchemaWF schema -> recordWidth schema=W 1 -> locals s 2=fnvPair (locals s 0) (locals s 1) ->
  U (locals s 0)<4294967296 -> U (locals s 1)<4294967296 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema -> PackedColumnStore word kind schema col (W 0) (fun x=>x) fnvPair (heap s) on persistent scratch ->
  dd=pairHasParam table (heap s) (locals s 0) (locals s 1) ->
  lookup p findName=Some (exactKeyedFind (slotArray schema) 2) -> lookup p pushName=Some (completePairColumnPush schema col table) ->
  step p (exec p fuel) (pairLevelInternTail findName pushName pb sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ U value<hmodulus /\ PairLevelInternOutcome kind schema col pb sb (locals s 0,locals s 1) dd (heap s) on persistent scratch value (heap final).
Proof.
  intros [PB SB] WF Width Hash A B C R S Rel Derived FindLookup PushLookup Run.
  pose proof (proj1 Rel) as [_ [Open [Persistent [Scratch [Layout0 Layout1]]]]].
  set (start:=s) in *; unfold pairLevelInternTail in Run.
  cbn [step] in Run.
  destruct (step p (exec p fuel) (packedFindCall findName (W 0)) start) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (packed_find_call word kind schema p fuel findName (W 0) start persistent signal mid
    Hash A B FindLookup Persistent Layout0 Call) as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite packed_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists(add pb i);split;[reflexivity|split].
    + exact(typed_pair_probe_fit kind schema(heap s)(W 0)persistent(locals s 0)(locals s 1)i j d pb WF ltac:(reflexivity) PB Persistent Layout0(eq_sym Probe)).
    + left;exists i;exact(conj eq_refl(conj Found eq_refl)).
  - rewrite packed_hit_zero in Run by reflexivity; cbn [bind step] in Run.
    set (ready:=setLocs start [4%nat;5%nat;6%nat;7%nat] [W 0;W 0;j;d]) in *.
    destruct (evalC packedOpen ready) as [opened|err] eqn:Opened; cbn [bind] in Run; [|discriminate].
    assert (On:opened=on) by (apply packed_open_read with (s:=ready); assumption).
    subst opened; destruct on.
    + destruct (step p (exec p fuel) (packedScratch findName pushName sb) ready) as [[signal after]|err] eqn:Branch;
        cbn [bind] in Run; [|discriminate].
      destruct (typed_pair_level_scratch_body kind schema col table p fuel findName pushName sb ready true persistent scratch signal after dd
        SB WF Width C R S Hash A B Rel Derived FindLookup PushLookup Branch) as [value [Signal [Fit [Hit|Push]]]].
      * subst signal; injection Run as Signal Output; subst r final.
        exists value;split;[reflexivity|split;[exact Fit|right;left;exact(conj Missing(conj eq_refl Hit))]].
      * subst signal; injection Run as Signal Output; subst r final.
        exists value;split;[reflexivity|split;[exact Fit|right;right;right]].
        destruct Push as [Value [Miss Updated]]; exact (conj Missing (conj eq_refl (conj Miss (conj Value Updated)))).
    + cbn [step bind] in Run.
      destruct (step p (exec p fuel) (packedPushCall pushName (W 0)) ready) as [[signal after]|err] eqn:Push;
        cbn [bind] in Run; [|discriminate].
      assert (MissProbe:keyedProbe (slotArray schema) (heap ready) (W 0) (fnvPair (locals ready 0) (locals ready 1)) (packKey (locals ready 0) (locals ready 1))=
        [W 0;W 0;locals ready 6;d]) by (symmetry; exact Probe).
      destruct (pair_level_push_call_persistent kind schema col table p fuel pushName ready persistent scratch d signal after dd
        WF Width C R S A B Rel MissProbe Derived PushLookup Push) as [Signal [Index Updated]].
      subst signal; rewrite packed_return in Run; rewrite Index in Run.
      injection Run as Signal Output; subst r final.
      exists(add pb(count schema(heap s)(W 0)));split;[reflexivity|split].
      * eapply typed_pushed_count_fit;[exact WF|reflexivity|exact PB|exact Persistent|].
        exact(proj1(proj2(proj2 (proj1 Updated)))).
      * right;right;left;exact(conj Missing(conj eq_refl(conj eq_refl Updated))).
Qed.
Print Assumptions typed_pair_level_intern_tail.
Theorem typed_pair_level_intern_body kind schema col table p fuel findName pushName pb sb s on persistent scratch r final dd :
  WordBases schema pb sb -> SchemaWF schema -> recordWidth schema=W 1 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema ->
  PackedColumnStore word kind schema col (W 0) (fun x=>x) fnvPair (heap s) on persistent scratch ->
  dd=pairHasParam table (heap s) (locals s 0) (locals s 1) ->
  lookup p findName=Some (exactKeyedFind (slotArray schema) 2) -> lookup p pushName=Some (completePairColumnPush schema col table) ->
  step p (exec p fuel) (pairLevelInternBody findName pushName pb sb) s=Ok (r,final) ->
  U (locals s 0)<4294967296 /\ U (locals s 1)<4294967296 /\
  exists value,r=Returned [value] /\ U value<hmodulus /\ PairLevelInternOutcome kind schema col pb sb (locals s 0,locals s 1) dd
    (heap s) on persistent scratch value (heap final).
Proof.
  intros [PB SB] WF Width C R S Rel Derived Find Push Run.
  destruct (pair_level_intern_prepare p (exec p fuel) findName pushName pb sb s r final Run) as [A [B Tail]].
  split; [exact A|split; [exact B|]].
  exact (typed_pair_level_intern_tail kind schema col table p fuel findName pushName pb sb
    (setLoc s 2 (fnvPair (locals s 0) (locals s 1))) on persistent scratch r final dd
    (conj PB SB) WF Width eq_refl A B C R S Rel Derived Find Push Tail).
Qed.
Print Assumptions typed_pair_level_intern_body.

Theorem typed_pair_level_intern_invoke kind schema col table p fuel name findName pushName pb sb state a b values final on persistent scratch dd :
  WordBases schema pb sb -> SchemaWF schema -> recordWidth schema=W 1 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema -> PackedColumnStore word kind schema col (W 0) (fun x=>x) fnvPair (heap state) on persistent scratch ->
  dd=pairHasParam table (heap state) a b ->
  lookup p findName=Some (exactKeyedFind (slotArray schema) 2) -> lookup p pushName=Some (completePairColumnPush schema col table) ->
  lookup p name=Some (exactPairLevelIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [a;b] state=Ok (values,final) ->
  U a<4294967296 /\ U b<4294967296 /\ exists value,values=[value] /\ locals final=locals state /\ U value<hmodulus /\
    PairLevelInternOutcome kind schema col pb sb (a,b) dd (heap state) on persistent scratch value (heap final).
Proof.
  intros Bases WF Width C R S Rel Derived Find Push Lookup Run; apply invoke_body with (fd:=exactPairLevelIntern findName pushName pb sb) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (pairLevelInternBody findName pushName pb sb)
    (State (heap state) (localsInit [a;b]))=Ok (r,last)) in Body.
  destruct (typed_pair_level_intern_body kind schema col table p fuel findName pushName pb sb (State (heap state) (localsInit [a;b]))
    on persistent scratch r last dd Bases WF Width C R S Rel Derived Find Push Body) as [A [B [value [Signal Post]]]].
  subst r; cbn [retVal] in Values; split; [exact A|split; [exact B|]]; exists value; split; [exact Values|]; subst final; split; [reflexivity|exact Post].
Qed.
Print Assumptions typed_pair_level_intern_invoke.

End AguaLTypedLevelInternExecution.
