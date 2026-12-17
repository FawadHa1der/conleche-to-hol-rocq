(** Width of the actual returned parameter handle follows from the
    undecoded probe index or the successful push count. Storage and
    layout suffice, with no assumption on name denotation. Adapted
    from the parameter protected-call and probe readback proofs. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaWordFind
  AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaWordAppend
  AguaLArenaWordPushInvoke AguaLArenaWordInternCode AguaLArenaWordInternControl
  AguaLArenaWordInternFind AguaLArenaWordInternPush AguaLArenaStoreProbe AguaLArenaProbeIndexBounds
  AguaLPendingLevelParam AguaLPendingTempHandles AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaWordFind
  AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaWordAppend
  AguaLArenaWordPushInvoke AguaLArenaWordInternCode AguaLArenaWordInternControl
  AguaLArenaWordInternFind AguaLArenaWordInternPush AguaLArenaStoreProbe AguaLArenaProbeIndexBounds
  AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempParamBounds.
Local Notation P := AguaCheckerSourceProgram.
Module D := AguaLPendingLevelParam.
Local Opaque AguaCheckerSourceProgram U W.
Lemma probe_param m t key :
  keyedProbe 15 m t (fnvWord key) key =
  storeProbe (constructorSchema CParam) m t (fun _=>true) true key (fnvWord key).
Proof. unfold keyedProbe,storeProbe. reflexivity. Qed.
Local Opaque keyedProbe.
Lemma fits b i : U b <= 2415919104 -> U i <= 67108864 -> Low (add b i).
Proof.
  intros A B. unfold Low. rewrite add_unsigned. pose proof (U_range b). pose proof (U_range i).
  unfold wordModulus in *. rewrite Z.mod_small by lia. lia.
Qed.
Lemma count_bound m t tb :
  WordTier word LevelKind (constructorSchema CParam) fnvWord m t tb ->
  U (count (constructorSchema CParam) m t) <= 67108864.
Proof. intros [Count [Cap _]]. rewrite Count. exact Cap. Qed.
Lemma hit m t tb i key j d :
  WordTier word LevelKind (constructorSchema CParam) fnvWord m t tb ->
  TierLayout (constructorSchema CParam) m t ->
  [W 1;i;j;d] = keyedProbe 15 m t (fnvWord key) key ->
  U i <= 67108864.
Proof.
  intros Rel Layout Probe. symmetry in Probe.
  rewrite probe_param in Probe.
  assert (Index:U i<nodeCapacity (constructorSchema CParam)).
  { eapply (proj2 (store_probe_hit_index_bounds word word LevelKind (constructorSchema CParam) X64Words.eqb
      (fun m t i key=>field (constructorSchema CParam) m t i (W 0)=key)
      (fun m t i=>fnvWord (field (constructorSchema CParam) m t i (W 0)))
      (fun m t i key=>key=field (constructorSchema CParam) m t i (W 0)) m t
      tb (fun _=>true) true key (fnvWord key) i j d Rel Layout Probe)). }
  apply Z.lt_le_incl. exact Index.
Qed.
Theorem scratch_low p fuel findName pushName sb s persistent scratch r final :
  U sb <= 2415919104 -> locals s 1=fnvWord (locals s 0) ->
  WordStore word LevelKind (constructorSchema CParam) fnvWord (heap s) true persistent scratch ->
  lookup p findName=Some (exactKeyedFind 15 1) ->
  lookup p pushName=Some (completeWordPush (constructorSchema CParam)) ->
  step p (exec p fuel) (wordScratch findName pushName sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ Low value.
Proof.
  intros SB Hash Store Find Push Run.
  pose proof Store as [_ [Flag [Persistent [Scratch [Layout0 Layout1]]]]].
  unfold wordScratch in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (wordFindCall findName (W 1)) s) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (word_find_call word LevelKind (constructorSchema CParam) p fuel findName (W 1) s
    scratch signal mid Hash Find Scratch Layout1 Call)
    as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite word_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add sb i); split;[reflexivity|]. exact (fits _ _ SB (hit _ _ _ _ _ _ _ Scratch Layout1 Probe)).
  - rewrite word_hit_zero in Run by reflexivity; cbn [bind] in Run.
    set (ready:=setLocs s [3%nat;4%nat;5%nat;6%nat] [W 0;W 0;j;d]) in *.
    destruct (step p (exec p fuel) (wordPushCall pushName (W 1)) ready) as [[signal after]|err] eqn:Allocated;
      cbn [bind] in Run; [|discriminate].
    assert (MissProbe:keyedProbe 15 (heap ready) (W 1) (fnvWord (locals ready 0)) (locals ready 0)=
      [W 0;W 0;locals ready 5;d]) by (symmetry; exact Probe).
    destruct (word_push_call_scratch word LevelKind (constructorSchema CParam) p fuel pushName ready
      true persistent scratch d signal after (W 1) (constructor_schema_wf CParam) eq_refl
      Store MissProbe Push Allocated) as [Signal [Count _]].
    subst signal; rewrite word_return in Run; injection Run as Signal Output; subst r final.
    exists (add sb (locals after 4)); split;[reflexivity|]. rewrite Count. exact (fits _ _ SB (count_bound _ _ _ Scratch)).
Qed.
Theorem body_low p fuel findName pushName pb sb s on persistent scratch r final :
  U pb <= 2415919104 -> U sb <= 2415919104 ->
  WordStore word LevelKind (constructorSchema CParam) fnvWord (heap s) on persistent scratch ->
  lookup p findName=Some (exactKeyedFind 15 1) ->
  lookup p pushName=Some (completeWordPush (constructorSchema CParam)) ->
  step p (exec p fuel) (wordInternBody findName pushName pb sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ Low value.
Proof.
  intros PB SB Store Find Push Run.
  pose proof Store as [_ [Open [Persistent [Scratch [Layout0 Layout1]]]]].
  change (step p (exec p fuel) (Seq (wordFindCall findName (W 0)) (Seq (wordHit pb)
    (Seq (Ite wordOpen (wordScratch findName pushName sb) Skip) (Seq (wordPushCall pushName (W 0)) (wordReturn pb)))))
    (setLoc s 1 (fnvWord (locals s 0)))=Ok (r,final)) in Run.
  set (start:=setLoc s 1 (fnvWord (locals s 0))) in *.
  cbn [step] in Run.
  destruct (step p (exec p fuel) (wordFindCall findName (W 0)) start) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (word_find_call word LevelKind (constructorSchema CParam) p fuel findName (W 0) start
    persistent signal mid eq_refl Find Persistent Layout0 Call)
    as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite word_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add pb i); split;[reflexivity|]. exact (fits _ _ PB (hit _ _ _ _ _ _ _ Persistent Layout0 Probe)).
  - rewrite word_hit_zero in Run by reflexivity; cbn [bind step] in Run.
    set (ready:=setLocs start [3%nat;4%nat;5%nat;6%nat] [W 0;W 0;j;d]) in *.
    destruct (evalC wordOpen ready) as [opened|err] eqn:Opened; cbn [bind] in Run; [|discriminate].
    assert (On:opened=on) by (apply word_open_read with (s:=ready); assumption).
    subst opened; destruct on.
    + destruct (step p (exec p fuel) (wordScratch findName pushName sb) ready) as [[signal after]|err] eqn:Branch;
        cbn [bind] in Run; [|discriminate].
      destruct (scratch_low p fuel findName pushName sb ready persistent scratch signal after
        SB eq_refl Store Find Push Branch) as [value [Signal Frame]].
      subst signal; injection Run as Signal Output; subst r final.
      exists value; exact (conj eq_refl Frame).
    + cbn [step bind] in Run.
      destruct (step p (exec p fuel) (wordPushCall pushName (W 0)) ready) as [[signal after]|err] eqn:Allocated;
        cbn [bind] in Run; [|discriminate].
      assert (MissProbe:keyedProbe 15 (heap ready) (W 0) (fnvWord (locals ready 0)) (locals ready 0)=
        [W 0;W 0;locals ready 5;d]) by (symmetry; exact Probe).
      destruct (word_push_call_persistent word LevelKind (constructorSchema CParam) p fuel pushName ready
        persistent scratch d signal after (W 1) (constructor_schema_wf CParam) eq_refl
        Store MissProbe Push Allocated) as [Signal [Count _]].
      subst signal; rewrite word_return in Run; injection Run as Signal Output; subst r final.
      exists (add pb (locals after 4)); split;[reflexivity|]. rewrite Count. exact (fits _ _ PB (count_bound _ _ _ Persistent)).
Qed.
Definition Store m := exists on p q,
  WordStore word LevelKind (constructorSchema CParam) fnvWord m on p q.
Theorem low k s x vs t :
  Store (heap s) ->
  invoke P (exec P k) "intern_param" [x] s = Ok (vs,t) -> Low (hd (W 0) vs).
Proof.
  intros (on & p & q & Before) Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ D.intern_code Run) as (r & last & Body & Returns & _).
  destruct k as [|k];[rewrite exec_zero in Body;discriminate|]. rewrite exec_unroll in Body.
  destruct (body_low P k "param_find" "param_push" (W 268435456) (W 2415919104)
    (State (heap s) (localsInit [x])) on p q r last
    ltac:(change (268435456 <= 2415919104);lia) ltac:(change (2415919104 <= 2415919104);lia)
    Before D.find_code D.push_code Body) as (v & Eq & Fit).
  subst r vs. exact Fit.
Qed.
End AguaLPendingTempParamBounds.
Print Assumptions AguaLPendingTempParamBounds.low.
