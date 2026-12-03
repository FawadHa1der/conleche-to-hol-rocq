(** Strengthening of the existing exact nullary call proofs. The real
    probe index bound is retained on hits; decoding alone cannot rule out
    a returned word above 2^32. Pushes still invoke the actual checked push
    and growth code. All four source branches retain their original store
    outcomes. No physical post-store or successful readback is assumed. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaProbe AguaLArenaProbeIndexBounds
 AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaFindReady
 AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaNullaryInternControl
 AguaLArenaNullaryInternFind AguaLArenaNullaryInternPush AguaLArenaNullaryInternScratch
 AguaLArenaNullaryInternModel AguaLArenaNullaryInternOutcome AguaLArenaNullaryInternBody
 AguaLArenaNullaryInternFrame AguaLArenaProtectedObservations.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaProbe AguaLArenaProbeIndexBounds
 AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaFindReady
 AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaNullaryInternControl
 AguaLArenaNullaryInternFind AguaLArenaNullaryInternPush AguaLArenaNullaryInternScratch
 AguaLArenaNullaryInternModel AguaLArenaNullaryInternOutcome AguaLArenaNullaryInternBody
 AguaLArenaNullaryInternFrame AguaLArenaProtectedObservations.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLTypedNullaryInternExecution.
Local Opaque U W probe.

Lemma nullary_probe_fit A D kind schema m tb (scratch:bool) i j d :
 SchemaWF schema -> NullaryShape schema ->
 NullaryTier A D kind schema m (if scratch then W 1 else W 0)tb ->
 TierLayout schema m (if scratch then W 1 else W 0) ->
 storeProbe schema m (if scratch then W 1 else W 0)(fun _=>true)true(W 0)nullaryHash=[W 1;i;j;d] ->
 U(add(if scratch then W 2147483648 else W 0)i)<hmodulus.
Proof.
 intros WF Shape Rel Layout Probe.
 pose proof(proj2(store_probe_hit_index_bounds A D kind schema(fun _ _=>true)
  (fun _ _ _ _=>True)(fun _ _ _=>nullaryHash)(fun _ _ _ key=>key=W 0)m
  (if scratch then W 1 else W 0)tb(fun _=>true)true(W 0)nullaryHash i j d Rel Layout Probe))as Bound.
 destruct scratch.
 - rewrite <-(nullary_handle_one schema i Shape);apply schema_handle_fit;assumption||reflexivity.
 - rewrite <-(nullary_handle_zero schema i Shape);apply schema_handle_fit;assumption||reflexivity.
Qed.

Theorem typed_nullary_scratch_body A D kind schema (key:A) p fuel findName pushName growth s on persistent scratch r final dd :
  (forall a,a=key) -> SchemaWF schema -> NullaryShape schema -> recordWidth schema=W 1 -> locals s 0=nullaryHash ->
  NullaryStore A D kind schema (heap s) on persistent scratch ->
  lookup p findName=Some (exactNullaryFind (slotArray schema)) ->
  lookup p pushName=Some (exactNullaryPush (recordArray schema) (slotArray schema) (countAddress schema) growth) ->
  step p (exec p fuel) (nullaryScratch findName pushName) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ U value<hmodulus /\
    ((exists i,value=add (W 2147483648) i /\
      find (fun _ _=>true) scratch key=Some (decode (makeHandle schema (W 1) i)) /\ heap final=heap s) \/
    (value=W 2147483648 /\ find (fun _ _=>true) scratch key=None /\
      NullaryStore A D kind schema (heap final) on persistent
        (push (fun _ _=>true) scratch key dd (decode (makeHandle schema (W 1) (W 0)))))).
Proof.
  intros Unique WF Shape Width Hash Rel FindLookup PushLookup Run.
  pose proof Rel as [_ [_ [Persistent [Scratch [Layout0 Layout1]]]]].
  unfold nullaryScratch in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (nullaryFindCall findName (W 1)) s) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (nullary_find_call A D kind schema key p fuel findName (W 1) s scratch signal mid
    Unique Hash FindLookup Scratch Layout1 Call) as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]];
    rewrite Values in Run,Probe.
  - rewrite nullary_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add (W 2147483648) i);split;[reflexivity|split].
    + exact(nullary_probe_fit A D kind schema (heap s)scratch true i j d WF Shape Scratch Layout1(eq_sym Probe)).
    + left;exists i;repeat split;assumption||reflexivity.
  - rewrite nullary_hit_zero in Run by reflexivity; cbn [bind step] in Run.
    set (ready:=setLocs s [2%nat;3%nat;4%nat;5%nat] [W 0;W 0;j;d]) in *.
    destruct (step p (exec p fuel) (nullaryPushCall pushName (W 1)) ready) as [[signal after]|err] eqn:Push;
      cbn [bind] in Run; [|discriminate].
    assert (MissProbe:storeProbe schema (heap ready) (W 1) (fun _=>true) true (W 0) nullaryHash=
      [W 0;W 0;locals ready 4;d]).
    { unfold storeProbe; unfold nullaryProbe in Probe; symmetry; exact Probe. }
    destruct (nullary_push_call_scratch A D kind schema key p fuel pushName growth ready persistent scratch on d signal after dd
      Unique WF Width Rel MissProbe PushLookup Push) as [Signal [Index Updated]].
    subst signal; rewrite nullary_return in Run; rewrite Index,add_zero in Run.
    injection Run as Signal Output; subst r final.
    exists (W 2147483648);split;[reflexivity|split;[reflexivity|]].
    right;split;[reflexivity|split;[exact Missing|exact Updated]].
Qed.

Theorem typed_nullary_intern_body A D kind schema (key:A) p fuel findName pushName growth s on persistent scratch r final dd :
  (forall a,a=key) -> SchemaWF schema -> NullaryShape schema -> recordWidth schema=W 1 ->
  NullaryStore A D kind schema (heap s) on persistent scratch ->
  lookup p findName=Some (exactNullaryFind (slotArray schema)) ->
  lookup p pushName=Some (exactNullaryPush (recordArray schema) (slotArray schema) (countAddress schema) growth) ->
  step p (exec p fuel) (nullaryInternBody findName pushName) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ U value<hmodulus /\
    NullaryInternOutcome A D kind schema key dd (heap s) on persistent scratch value (heap final).
Proof.
  intros Unique WF Shape Width Rel FindLookup PushLookup Run.
  pose proof Rel as [_ [Open [Persistent [Scratch [Layout0 Layout1]]]]].
  unfold nullaryInternBody in Run; cbn [step evalE bind] in Run.
  set (start:=setLoc s 0 nullaryHash) in *.
  destruct (step p (exec p fuel) (nullaryFindCall findName (W 0)) start) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (nullary_find_call A D kind schema key p fuel findName (W 0) start persistent signal mid
    Unique eq_refl FindLookup Persistent Layout0 Call) as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]];
    rewrite Values in Run,Probe.
  - rewrite nullary_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add (W 0) i);split;[reflexivity|split].
    + exact(nullary_probe_fit A D kind schema(heap s)persistent false i j d WF Shape Persistent Layout0(eq_sym Probe)).
    + left;exists i;repeat split;assumption||reflexivity.
  - rewrite nullary_hit_zero in Run by reflexivity; cbn [bind step] in Run.
    set (ready:=setLocs start [2%nat;3%nat;4%nat;5%nat] [W 0;W 0;j;d]) in *.
    destruct (evalC nullaryOpen ready) as [opened|err] eqn:Opened; cbn [bind] in Run; [|discriminate].
    assert (On:opened=on) by (apply nullary_open_read with (s:=ready); assumption).
    subst opened; destruct on.
    + destruct (step p (exec p fuel) (nullaryScratch findName pushName) ready) as [[signal after]|err] eqn:Branch;
        cbn [bind] in Run; [|discriminate].
      destruct (typed_nullary_scratch_body A D kind schema key p fuel findName pushName growth ready true persistent scratch signal after dd
        Unique WF Shape Width eq_refl Rel FindLookup PushLookup Branch) as [value [Signal [Fit [Hit|Push]]]].
      * subst signal; injection Run as Signal Output; subst r final.
        exists value; split; [reflexivity|split;[exact Fit|right;left;split; [exact Missing|split; [reflexivity|exact Hit]]]].
      * subst signal; injection Run as Signal Output; subst r final.
        exists value; split;[reflexivity|split;[exact Fit|right;right;right]].
        destruct Push as [Value [Miss Updated]].
        split; [exact Missing|split; [reflexivity|split; [exact Miss|split; assumption]]].
    + cbn [step bind] in Run.
      destruct (step p (exec p fuel) (nullaryPushCall pushName (W 0)) ready) as [[signal after]|err] eqn:Push;
        cbn [bind] in Run; [|discriminate].
      assert (MissProbe:storeProbe schema (heap ready) (W 0) (fun _=>true) true (W 0) nullaryHash=
        [W 0;W 0;locals ready 4;d]).
      { unfold storeProbe; unfold nullaryProbe in Probe; symmetry; exact Probe. }
      destruct (nullary_push_call_persistent A D kind schema key p fuel pushName growth ready persistent scratch d signal after dd
        Unique WF Width Rel MissProbe PushLookup Push) as [Signal [Index Updated]].
      subst signal; rewrite nullary_return in Run; rewrite Index,add_zero in Run.
      injection Run as Signal Output; subst r final.
      exists (W 0);split;[reflexivity|split;[reflexivity|right;right;left]].
      split; [exact Missing|split; [reflexivity|split; [reflexivity|exact Updated]]].
Qed.

Theorem typed_nullary_invoke A D kind schema (key:A) p fuel name findName pushName growth s on persistent scratch values final dd :
 (forall a,a=key) -> SchemaWF schema -> NullaryShape schema -> recordWidth schema=W 1 ->
 NullaryStore A D kind schema(heap s)on persistent scratch ->
 lookup p findName=Some(exactNullaryFind(slotArray schema)) ->
 lookup p pushName=Some(exactNullaryPush(recordArray schema)(slotArray schema)(countAddress schema)growth) ->
 lookup p name=Some(exactNullaryIntern findName pushName) ->
 invoke p(exec p fuel)name[]s=Ok(values,final) ->
 locals final=locals s /\ exists value,values=[value] /\ U value<hmodulus /\
 NullaryInternOutcome A D kind schema key dd(heap s)on persistent scratch value(heap final).
Proof.
 intros Unique WF Shape Width Rel Find Push Lookup Run.
 apply invoke_body with(fd:=exactNullaryIntern findName pushName)in Run;[|exact Lookup].
 destruct Run as[r[last[Body[Values Output]]]];destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)(nullaryInternBody findName pushName)(State(heap s)(localsInit[]))=Ok(r,last))in Body.
 destruct(typed_nullary_intern_body A D kind schema key p fuel findName pushName growth
  (State(heap s)(localsInit[]))on persistent scratch r last dd Unique WF Shape Width Rel Find Push Body)
  as[value[Signal[Fit Outcome]]].
 subst r final;cbn[retVal]in Values;split;[reflexivity|exists value;split;[exact Values|split;assumption]].
Qed.

Theorem typed_nullary_call_frame A D kind c (key:A) p fuel name findName pushName growth s on persistent scratch values final :
 (forall a,a=key) -> recordWidth(constructorSchema c)=W 1 ->
 NullaryStore A D kind(constructorSchema c)(heap s)on persistent scratch ->
 lookup p findName=Some(exactNullaryFind(slotArray(constructorSchema c))) ->
 lookup p pushName=Some(exactNullaryPush(recordArray(constructorSchema c))(slotArray(constructorSchema c))(countAddress(constructorSchema c))growth) ->
 lookup p name=Some(exactNullaryIntern findName pushName) ->
 invoke p(exec p fuel)name[]s=Ok(values,final) -> ConstructorFrame c(heap s)(heap final).
Proof.
 intros Unique Width Rel Find Push Lookup Run.
 apply invoke_body with(fd:=exactNullaryIntern findName pushName)in Run;[|exact Lookup].
 destruct Run as[r[last[Body[Values Output]]]];destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)(nullaryInternBody findName pushName)(State(heap s)(localsInit[]))=Ok(r,last))in Body.
 destruct(nullary_intern_frame A D kind c key p fuel findName pushName growth
  (State(heap s)(localsInit[]))on persistent scratch r last Unique Width Rel Find Push Body)
  as[value[Signal Frame]].
 subst final;exact Frame.
Qed.
End AguaLTypedNullaryInternExecution.
Print Assumptions AguaLTypedNullaryInternExecution.typed_nullary_invoke.
Print Assumptions AguaLTypedNullaryInternExecution.typed_nullary_call_frame.
