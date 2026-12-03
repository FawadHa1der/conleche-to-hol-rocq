(** Real complete column-writing intern calls have the record-append
    footprint followed by writes confined to their own metadata and slot
    arrays. This is proved from the actual push and growth code; no full
    graph construction history or post-heap relation is a premise. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaRelation AguaLArenaWordFind AguaLArenaPairFind AguaLArenaPairFields
 AguaLArenaPairContracts AguaLArenaPackKey AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaGrowHash
 AguaLArenaWordAppend AguaLArenaWordPushInvoke AguaLArenaWordInternCode AguaLArenaWordInternControl AguaLArenaWordInternFind
 AguaLArenaLevelColumnPushInvoke AguaLArenaLevelColumnCallFrame AguaLArenaColumnPackedRelation
 AguaLArenaPairColumnPushInvoke AguaLArenaPairColumnCallFrame AguaLArenaBinaryLevelObservation
 AguaLArenaPackedInternCode AguaLArenaPackedInternControl AguaLArenaPackedInternFind
 AguaLArenaPairLevelInternCode AguaLArenaPairLevelInternPrepare
 AguaLArenaAppend AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaProtectedAppend.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaRelation AguaLArenaWordFind AguaLArenaPairFind AguaLArenaPairFields
 AguaLArenaPairContracts AguaLArenaPackKey AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaGrowHash
 AguaLArenaWordAppend AguaLArenaWordPushInvoke AguaLArenaWordInternCode AguaLArenaWordInternControl AguaLArenaWordInternFind
 AguaLArenaLevelColumnPushInvoke AguaLArenaLevelColumnCallFrame AguaLArenaColumnPackedRelation
 AguaLArenaPairColumnPushInvoke AguaLArenaPairColumnCallFrame AguaLArenaBinaryLevelObservation
 AguaLArenaPackedInternCode AguaLArenaPackedInternControl AguaLArenaPackedInternFind
 AguaLArenaPairLevelInternCode AguaLArenaPairLevelInternPrepare
 AguaLArenaAppend AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaProtectedAppend.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLTypedLevelInternFrame.

Definition ColumnConstructorFrame c col m mf := exists mid,
 ConstructorFrame c m mid /\
 forall a,arr a<>col -> arr a<>slotArray(constructorSchema c) -> words mf a=words mid a.
Lemma column_constructor_frame_refl c col m : ColumnConstructorFrame c col m m.
Proof. exists m;split;[apply store_frame_refl|intros;reflexivity]. Qed.
Local Opaque U W keyedProbe.

Theorem typed_succ_push_frame p name fuel table state tier d r final :
 U tier<2 -> TierLayout(constructorSchema CSucc)(heap state)tier ->
 keyedProbe 7(heap state)tier(fnvWord(locals state 0))(locals state 0)=[W 0;W 0;locals state 5;d] ->
 lookup p name=Some(completeLevelColumnPush(constructorSchema CSucc)55 table) ->
 step p(exec p fuel)(wordPushCall name tier)state=Ok(r,final) ->
 r=Normal /\ ColumnConstructorFrame CSucc 55(heap state)(heap final).
Proof.
 intros Tier Layout Probe Lookup;cbn[wordPushCall step evalArgs evalE bind].
 destruct(invoke p(exec p fuel)name[tier;locals state 0;locals state 5]state)
  as[[values mid]|err]eqn:Call;cbn[bind];[|discriminate].
 destruct(level_column_call_frame p name fuel(constructorSchema CSucc)55 table state tier
  (locals state 0)(locals state 5)d values mid(constructor_schema_wf CSucc)eq_refl
  ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Tier Layout Probe Lookup Call)as[Bound Frame].
 intro Run;injection Run as Signal Output;subst r final;split;[reflexivity|].
 exists(appendRecord(constructorSchema CSucc)(heap state)tier[locals state 0](locals state 5)
  (count(constructorSchema CSucc)(heap state)tier)(locals state 0)).
 split;[apply append_constructor_frame;exact Tier|exact Frame].
Qed.

Theorem typed_binary_push_frame imax p name fuel table state tier d r final :
 U tier<2 -> TierLayout(constructorSchema(binaryConstructor imax))(heap state)tier ->
 keyedProbe(slotArray(constructorSchema(binaryConstructor imax)))(heap state)tier
  (fnvPair(locals state 0)(locals state 1))(packKey(locals state 0)(locals state 1))=[W 0;W 0;locals state 6;d] ->
 lookup p name=Some(completePairColumnPush(constructorSchema(binaryConstructor imax))(binaryColumn imax)table) ->
 step p(exec p fuel)(packedPushCall name tier)state=Ok(r,final) ->
 r=Normal /\ ColumnConstructorFrame(binaryConstructor imax)(binaryColumn imax)(heap state)(heap final).
Proof.
 intros Tier Layout Probe Lookup;cbn[packedPushCall step evalArgs evalE bind].
 destruct(invoke p(exec p fuel)name[tier;locals state 0;locals state 1;locals state 6]state)
  as[[values mid]|err]eqn:Call;cbn[bind];[|discriminate].
 destruct(pair_column_call_frame p name fuel(constructorSchema(binaryConstructor imax))(binaryColumn imax)table
  state tier(locals state 0)(locals state 1)(locals state 6)d values mid
  (constructor_schema_wf(binaryConstructor imax))ltac:(destruct imax;reflexivity)
  ltac:(destruct imax;discriminate)ltac:(destruct imax;discriminate)ltac:(destruct imax;discriminate)
  Tier Layout Probe Lookup Call)as[Bound Frame].
 intro Run;injection Run as Signal Output;subst r final;split;[reflexivity|].
 exists(appendRecord(constructorSchema(binaryConstructor imax))(heap state)tier
  [packKey(locals state 0)(locals state 1)](locals state 6)
  (count(constructorSchema(binaryConstructor imax))(heap state)tier)(packKey(locals state 0)(locals state 1))).
 split;[apply append_constructor_frame;exact Tier|exact Frame].
Qed.

Theorem typed_succ_scratch_frame table p fuel findName pushName sb s persistent scratch r final :
  locals s 1=fnvWord (locals s 0) ->
  WordStore word LevelKind (constructorSchema CSucc) fnvWord (heap s) true persistent scratch ->
  lookup p findName=Some (exactKeyedFind 7 1) ->
  lookup p pushName=Some (completeLevelColumnPush (constructorSchema CSucc) 55 table) ->
  step p (exec p fuel) (wordScratch findName pushName sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ ColumnConstructorFrame CSucc 55(heap s)(heap final).
Proof.
  intros Hash Store Find Push Run.
  pose proof Store as [_ [Flag [Persistent [Scratch [Layout0 Layout1]]]]].
  unfold wordScratch in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (wordFindCall findName (W 1)) s) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (word_find_call word LevelKind (constructorSchema CSucc) p fuel findName (W 1) s
    scratch signal mid Hash Find Scratch Layout1 Call)
    as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite word_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add sb i); split; [reflexivity|apply column_constructor_frame_refl].
  - rewrite word_hit_zero in Run by reflexivity; cbn [bind] in Run.
    set (ready:=setLocs s [3%nat;4%nat;5%nat;6%nat] [W 0;W 0;j;d]) in *.
    destruct (step p (exec p fuel) (wordPushCall pushName (W 1)) ready) as [[signal after]|err] eqn:Allocated;
      cbn [bind] in Run; [|discriminate].
    assert (MissProbe:keyedProbe 7 (heap ready) (W 1) (fnvWord (locals ready 0)) (locals ready 0)=
      [W 0;W 0;locals ready 5;d]) by (symmetry; exact Probe).
    destruct (typed_succ_push_frame p pushName fuel table ready (W 1) d signal after
      ltac:(change (1<2); reflexivity) Layout1 MissProbe Push Allocated) as [Signal Frame].
    subst signal; rewrite word_return in Run; injection Run as Signal Output; subst r final.
    exists (add sb (locals after 4)); exact (conj eq_refl Frame).
Qed.
Print Assumptions typed_succ_scratch_frame.

Theorem typed_succ_intern_frame table p fuel findName pushName pb sb s on persistent scratch r final :
  WordStore word LevelKind (constructorSchema CSucc) fnvWord (heap s) on persistent scratch ->
  lookup p findName=Some (exactKeyedFind 7 1) ->
  lookup p pushName=Some (completeLevelColumnPush (constructorSchema CSucc) 55 table) ->
  step p (exec p fuel) (wordInternBody findName pushName pb sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ ColumnConstructorFrame CSucc 55(heap s)(heap final).
Proof.
  intros Store Find Push Run.
  pose proof Store as [_ [Open [Persistent [Scratch [Layout0 Layout1]]]]].
  change (step p (exec p fuel) (Seq (wordFindCall findName (W 0)) (Seq (wordHit pb)
    (Seq (Ite wordOpen (wordScratch findName pushName sb) Skip) (Seq (wordPushCall pushName (W 0)) (wordReturn pb)))))
    (setLoc s 1 (fnvWord (locals s 0)))=Ok (r,final)) in Run.
  set (start:=setLoc s 1 (fnvWord (locals s 0))) in *.
  cbn [step] in Run.
  destruct (step p (exec p fuel) (wordFindCall findName (W 0)) start) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (word_find_call word LevelKind (constructorSchema CSucc) p fuel findName (W 0) start
    persistent signal mid eq_refl Find Persistent Layout0 Call)
    as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite word_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add pb i); split; [reflexivity|apply column_constructor_frame_refl].
  - rewrite word_hit_zero in Run by reflexivity; cbn [bind step] in Run.
    set (ready:=setLocs start [3%nat;4%nat;5%nat;6%nat] [W 0;W 0;j;d]) in *.
    destruct (evalC wordOpen ready) as [opened|err] eqn:Opened; cbn [bind] in Run; [|discriminate].
    assert (On:opened=on) by (apply word_open_read with (s:=ready); assumption).
    subst opened; destruct on.
    + destruct (step p (exec p fuel) (wordScratch findName pushName sb) ready) as [[signal after]|err] eqn:Branch;
        cbn [bind] in Run; [|discriminate].
      destruct (typed_succ_scratch_frame table p fuel findName pushName sb ready persistent scratch signal after
        eq_refl Store Find Push Branch) as [value [Signal Frame]].
      subst signal; injection Run as Signal Output; subst r final.
      exists value; exact (conj eq_refl Frame).
    + cbn [step bind] in Run.
      destruct (step p (exec p fuel) (wordPushCall pushName (W 0)) ready) as [[signal after]|err] eqn:Allocated;
        cbn [bind] in Run; [|discriminate].
      assert (MissProbe:keyedProbe 7 (heap ready) (W 0) (fnvWord (locals ready 0)) (locals ready 0)=
        [W 0;W 0;locals ready 5;d]) by (symmetry; exact Probe).
      destruct (typed_succ_push_frame p pushName fuel table ready (W 0) d signal after
        ltac:(change (0<2);reflexivity) Layout0 MissProbe Push Allocated) as [Signal Frame].
      subst signal; rewrite word_return in Run; injection Run as Signal Output; subst r final.
      exists (add pb (locals after 4)); exact (conj eq_refl Frame).
Qed.
Print Assumptions typed_succ_intern_frame.

Theorem typed_binary_scratch_frame imax table p fuel findName pushName sb s persistent scratch r final :
  locals s 2=fnvPair (locals s 0) (locals s 1) ->
  U (locals s 0)<4294967296 -> U (locals s 1)<4294967296 ->
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x) fnvPair
    (heap s) true persistent scratch ->
  lookup p findName=Some (exactKeyedFind (slotArray (constructorSchema (binaryConstructor imax))) 2) ->
  lookup p pushName=Some (completePairColumnPush (constructorSchema (binaryConstructor imax)) (binaryColumn imax) table) ->
  step p (exec p fuel) (packedScratch findName pushName sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ ColumnConstructorFrame(binaryConstructor imax)(binaryColumn imax)(heap s)(heap final).
Proof.
  intros Hash A B Store Find Push Run.
  pose proof (proj1 Store) as [_ [Flag [Persistent [Scratch [Layout0 Layout1]]]]].
  unfold packedScratch in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (packedFindCall findName (W 1)) s) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (packed_find_call word LevelKind (constructorSchema (binaryConstructor imax)) p fuel findName (W 1) s
    scratch signal mid Hash A B Find Scratch Layout1 Call) as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite packed_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add sb i); split; [reflexivity|apply column_constructor_frame_refl].
  - rewrite packed_hit_zero in Run by reflexivity; cbn [bind] in Run.
    set (ready:=setLocs s [4%nat;5%nat;6%nat;7%nat] [W 0;W 0;j;d]) in *.
    destruct (step p (exec p fuel) (packedPushCall pushName (W 1)) ready) as [[signal after]|err] eqn:Allocated;
      cbn [bind] in Run; [|discriminate].
    assert (MissProbe:keyedProbe (slotArray (constructorSchema (binaryConstructor imax))) (heap ready) (W 1)
      (fnvPair (locals ready 0) (locals ready 1)) (packKey (locals ready 0) (locals ready 1))=
      [W 0;W 0;locals ready 6;d]) by (symmetry; exact Probe).
    destruct (typed_binary_push_frame imax p pushName fuel table ready (W 1) d signal after
      ltac:(change (1<2);reflexivity) Layout1 MissProbe Push Allocated) as [Signal All].
    subst signal; rewrite packed_return in Run; injection Run as Signal Output; subst r final.
    exists (add sb (locals after 5)); exact (conj eq_refl All).
Qed.
Print Assumptions typed_binary_scratch_frame.

Theorem typed_binary_intern_tail_frame imax table p fuel findName pushName pb sb s on persistent scratch r final :
  U (locals s 0)<4294967296 -> U (locals s 1)<4294967296 ->
  locals s 2=fnvPair (locals s 0) (locals s 1) ->
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x) fnvPair
    (heap s) on persistent scratch ->
  lookup p findName=Some (exactKeyedFind (slotArray (constructorSchema (binaryConstructor imax))) 2) ->
  lookup p pushName=Some (completePairColumnPush (constructorSchema (binaryConstructor imax)) (binaryColumn imax) table) ->
  step p (exec p fuel) (pairLevelInternTail findName pushName pb sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ ColumnConstructorFrame(binaryConstructor imax)(binaryColumn imax)(heap s)(heap final).
Proof.
  intros A B Hash Store Find Push Run.
  pose proof (proj1 Store) as [_ [Open [Persistent [Scratch [Layout0 Layout1]]]]].
  unfold pairLevelInternTail in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (packedFindCall findName (W 0)) s) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (packed_find_call word LevelKind (constructorSchema (binaryConstructor imax)) p fuel findName (W 0) s
    persistent signal mid Hash A B Find Persistent Layout0 Call) as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite packed_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add pb i); split; [reflexivity|apply column_constructor_frame_refl].
  - rewrite packed_hit_zero in Run by reflexivity; cbn [bind step] in Run.
    set (ready:=setLocs s [4%nat;5%nat;6%nat;7%nat] [W 0;W 0;j;d]) in *.
    destruct (evalC packedOpen ready) as [opened|err] eqn:Opened; cbn [bind] in Run; [|discriminate].
    assert (On:opened=on) by (apply packed_open_read with (s:=ready); assumption).
    subst opened; destruct on.
    + destruct (step p (exec p fuel) (packedScratch findName pushName sb) ready) as [[signal after]|err] eqn:Branch;
        cbn [bind] in Run; [|discriminate].
      destruct (typed_binary_scratch_frame imax table p fuel findName pushName sb ready persistent scratch signal after
        Hash A B Store Find Push Branch) as [value [Signal All]].
      subst signal; injection Run as Signal Output; subst r final; exists value; exact (conj eq_refl All).
    + cbn [step bind] in Run.
      destruct (step p (exec p fuel) (packedPushCall pushName (W 0)) ready) as [[signal after]|err] eqn:Allocated;
        cbn [bind] in Run; [|discriminate].
      assert (MissProbe:keyedProbe (slotArray (constructorSchema (binaryConstructor imax))) (heap ready) (W 0)
        (fnvPair (locals ready 0) (locals ready 1)) (packKey (locals ready 0) (locals ready 1))=
        [W 0;W 0;locals ready 6;d]) by (symmetry; exact Probe).
      destruct (typed_binary_push_frame imax p pushName fuel table ready (W 0) d signal after
        ltac:(change (0<2);reflexivity) Layout0 MissProbe Push Allocated) as [Signal All].
      subst signal; rewrite packed_return in Run; injection Run as Signal Output; subst r final.
      exists (add pb (locals after 5)); exact (conj eq_refl All).
Qed.
Theorem typed_binary_intern_body_frame imax table p fuel findName pushName pb sb s on persistent scratch r final :
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x) fnvPair
    (heap s) on persistent scratch ->
  lookup p findName=Some (exactKeyedFind (slotArray (constructorSchema (binaryConstructor imax))) 2) ->
  lookup p pushName=Some (completePairColumnPush (constructorSchema (binaryConstructor imax)) (binaryColumn imax) table) ->
  step p (exec p fuel) (pairLevelInternBody findName pushName pb sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ ColumnConstructorFrame(binaryConstructor imax)(binaryColumn imax)(heap s)(heap final).
Proof.
  intros Store Find Push Run.
  destruct (pair_level_intern_prepare p (exec p fuel) findName pushName pb sb s r final Run) as [A [B Tail]].
  exact (typed_binary_intern_tail_frame imax table p fuel findName pushName pb sb
    (setLoc s 2 (fnvPair (locals s 0) (locals s 1))) on persistent scratch r final
    A B eq_refl Store Find Push Tail).
Qed.
Print Assumptions typed_binary_intern_body_frame.

Theorem typed_succ_invoke_frame table p fuel name findName pushName pb sb state key on persistent scratch values final :
 WordStore word LevelKind(constructorSchema CSucc)fnvWord(heap state)on persistent scratch ->
 lookup p findName=Some(exactKeyedFind 7 1) ->
 lookup p pushName=Some(completeLevelColumnPush(constructorSchema CSucc)55 table) ->
 lookup p name=Some(exactWordIntern findName pushName pb sb) ->
 invoke p(exec p fuel)name[key]state=Ok(values,final) ->
 locals final=locals state /\ ColumnConstructorFrame CSucc 55(heap state)(heap final).
Proof.
 intros Store Find Push Lookup Run.
 apply invoke_body with(fd:=exactWordIntern findName pushName pb sb)in Run;[|exact Lookup].
 destruct Run as[r[last[Body[Values Output]]]];destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)(wordInternBody findName pushName pb sb)
  (State(heap state)(localsInit [key]))=Ok(r,last))in Body.
 destruct(typed_succ_intern_frame table p fuel findName pushName pb sb
  (State(heap state)(localsInit [key]))on persistent scratch r last Store Find Push Body)
  as[value[Signal Frame]].
 subst final;split;[reflexivity|exact Frame].
Qed.

Theorem typed_binary_invoke_frame imax table p fuel name findName pushName pb sb state a b on persistent scratch values final :
 PackedColumnStore word LevelKind(constructorSchema(binaryConstructor imax))(binaryColumn imax)(W 0)(fun x=>x)fnvPair(heap state)on persistent scratch ->
 lookup p findName=Some(exactKeyedFind(slotArray(constructorSchema(binaryConstructor imax)))2) ->
 lookup p pushName=Some(completePairColumnPush(constructorSchema(binaryConstructor imax))(binaryColumn imax)table) ->
 lookup p name=Some(exactPairLevelIntern findName pushName pb sb) ->
 invoke p(exec p fuel)name[a;b]state=Ok(values,final) ->
 locals final=locals state /\ ColumnConstructorFrame(binaryConstructor imax)(binaryColumn imax)(heap state)(heap final).
Proof.
 intros Store Find Push Lookup Run.
 apply invoke_body with(fd:=exactPairLevelIntern findName pushName pb sb)in Run;[|exact Lookup].
 destruct Run as[r[last[Body[Values Output]]]];destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)(pairLevelInternBody findName pushName pb sb)
  (State(heap state)(localsInit [a;b]))=Ok(r,last))in Body.
 destruct(typed_binary_intern_body_frame imax table p fuel findName pushName pb sb
  (State(heap state)(localsInit [a;b]))on persistent scratch r last Store Find Push Body)
  as[value[Signal Frame]].
 subst final;split;[reflexivity|exact Frame].
Qed.

End AguaLTypedLevelInternFrame.
Print Assumptions AguaLTypedLevelInternFrame.typed_succ_invoke_frame.
Print Assumptions AguaLTypedLevelInternFrame.typed_binary_invoke_frame.
