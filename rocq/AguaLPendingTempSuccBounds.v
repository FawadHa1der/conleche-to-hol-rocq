(** Direct handle bounds for successful intern_succ. As in the
    parameter proof, do not infer an index bound from the decoded
    handle. Use the real probe on hits and the actual count on pushes.
    The proof allows both persistent and scratch insertion. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaWordFind
  AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaWordAppend
  AguaLArenaHandleTagTable AguaLArenaLevelColumnPushInvoke
  AguaLArenaColumnWordRelation AguaLArenaLevelColumnCode AguaLArenaWordInternCode AguaLArenaWordInternControl
  AguaLArenaWordInternFind AguaLArenaLevelInternPush AguaLArenaStoreProbe AguaLArenaProbeIndexBounds
  AguaLPendingLevelSucc AguaLPendingTempParamBounds AguaLPendingTempHandles AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaWordFind
  AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaWordAppend
  AguaLArenaHandleTagTable AguaLArenaLevelColumnPushInvoke
  AguaLArenaColumnWordRelation AguaLArenaLevelColumnCode AguaLArenaWordInternCode AguaLArenaWordInternControl
  AguaLArenaWordInternFind AguaLArenaLevelInternPush AguaLArenaStoreProbe AguaLArenaProbeIndexBounds
  AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempSuccBounds.
Local Notation P := AguaCheckerSourceProgram.
Module D := AguaLPendingLevelSucc.
Local Opaque AguaCheckerSourceProgram U W.
Lemma probe_succ m t key :
  keyedProbe 7 m t (fnvWord key) key =
  storeProbe (constructorSchema CSucc) m t (fun _=>true) true key (fnvWord key).
Proof. unfold keyedProbe,storeProbe. reflexivity. Qed.
Local Opaque keyedProbe.
Local Notation fits := AguaLPendingTempParamBounds.fits.
Lemma count_bound m t tb :
  WordTier word LevelKind (constructorSchema CSucc) fnvWord m t tb ->
  U (count (constructorSchema CSucc) m t) <= 67108864.
Proof. intros [Count [Cap _]]. rewrite Count. exact Cap. Qed.
Lemma hit m t tb i key j d :
  WordTier word LevelKind (constructorSchema CSucc) fnvWord m t tb ->
  TierLayout (constructorSchema CSucc) m t ->
  [W 1;i;j;d] = keyedProbe 7 m t (fnvWord key) key ->
  U i <= 67108864.
Proof.
  intros Rel Layout Probe. symmetry in Probe.
  rewrite probe_succ in Probe.
  assert (Index:U i<nodeCapacity (constructorSchema CSucc)).
  { eapply (proj2 (store_probe_hit_index_bounds word word LevelKind (constructorSchema CSucc) X64Words.eqb
      (fun m t i key=>field (constructorSchema CSucc) m t i (W 0)=key)
      (fun m t i=>fnvWord (field (constructorSchema CSucc) m t i (W 0)))
      (fun m t i key=>key=field (constructorSchema CSucc) m t i (W 0)) m t
      tb (fun _=>true) true key (fnvWord key) i j d Rel Layout Probe)). }
  apply Z.lt_le_incl. exact Index.
Qed.
Theorem scratch_low p fuel findName pushName sb s persistent scratch r final :
  U sb <= 2415919104 -> locals s 1=fnvWord (locals s 0) ->
  WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun z=>z) fnvWord (heap s) true persistent scratch ->
  lookup p findName=Some (exactKeyedFind 7 1) ->
  lookup p pushName=Some (completeLevelColumnPush (constructorSchema CSucc) 55 arenaTagTable) ->
  step p (exec p fuel) (wordScratch findName pushName sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ Low value.
Proof.
  intros SB Hash Store Find Push Run.
  pose proof (proj1 Store) as [_ [Flag [Persistent [Scratch [Layout0 Layout1]]]]].
  unfold wordScratch in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (wordFindCall findName (W 1)) s) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (word_find_call word LevelKind (constructorSchema CSucc) p fuel findName (W 1) s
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
    assert (MissProbe:keyedProbe 7 (heap ready) (W 1) (fnvWord (locals ready 0)) (locals ready 0)=
      [W 0;W 0;locals ready 5;d]) by (symmetry; exact Probe).
    destruct (level_push_call_scratch LevelKind (constructorSchema CSucc) 55 arenaTagTable p fuel pushName ready
      true persistent scratch d signal after (levelHasParam arenaTagTable (heap ready) (locals ready 0))
      (constructor_schema_wf CSucc) eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
      Store MissProbe eq_refl Push Allocated) as [Signal [Count _]].
    subst signal; rewrite word_return in Run; injection Run as Signal Output; subst r final.
    exists (add sb (locals after 4)); split;[reflexivity|]. rewrite Count. exact (fits _ _ SB (count_bound _ _ _ Scratch)).
Qed.
Theorem body_low p fuel findName pushName pb sb s on persistent scratch r final :
  U pb <= 2415919104 -> U sb <= 2415919104 ->
  WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun z=>z) fnvWord (heap s) on persistent scratch ->
  lookup p findName=Some (exactKeyedFind 7 1) ->
  lookup p pushName=Some (completeLevelColumnPush (constructorSchema CSucc) 55 arenaTagTable) ->
  step p (exec p fuel) (wordInternBody findName pushName pb sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ Low value.
Proof.
  intros PB SB Store Find Push Run.
  pose proof (proj1 Store) as [_ [Open [Persistent [Scratch [Layout0 Layout1]]]]].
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
      assert (MissProbe:keyedProbe 7 (heap ready) (W 0) (fnvWord (locals ready 0)) (locals ready 0)=
        [W 0;W 0;locals ready 5;d]) by (symmetry; exact Probe).
      destruct (level_push_call_persistent LevelKind (constructorSchema CSucc) 55 arenaTagTable p fuel pushName ready
        persistent scratch d signal after (levelHasParam arenaTagTable (heap ready) (locals ready 0))
        (constructor_schema_wf CSucc) eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
        Store MissProbe eq_refl Push Allocated) as [Signal [Count _]].
      subst signal; rewrite word_return in Run; injection Run as Signal Output; subst r final.
      exists (add pb (locals after 4)); split;[reflexivity|]. rewrite Count. exact (fits _ _ PB (count_bound _ _ _ Persistent)).
Qed.
Definition Store m := exists on p q,
  WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun z=>z) fnvWord m on p q.
Theorem low k s x vs t :
  Store (heap s) ->
  invoke P (exec P k) "intern_succ" [x] s = Ok (vs,t) -> Low (hd (W 0) vs).
Proof.
  intros (on & p & q & Before) Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ D.intern_code Run) as (r & last & Body & Returns & _).
  destruct k as [|k];[rewrite exec_zero in Body;discriminate|]. rewrite exec_unroll in Body.
  destruct (body_low P k "succ_find" "succ_push" (W 67108864) (W 2214592512)
    (State (heap s) (localsInit [x])) on p q r last
    ltac:(change (67108864 <= 2415919104);lia) ltac:(change (2214592512 <= 2415919104);lia)
    Before D.find_code D.push_code Body) as (v & Eq & Fit).
  subst r vs. exact Fit.
Qed.
End AguaLPendingTempSuccBounds.
Print Assumptions AguaLPendingTempSuccBounds.low.
