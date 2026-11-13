(** The complete original parameter intern body denotes the recursive
    parameter across persistent hits, scratch hits and both growth paths. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaWordFind AguaLArenaKeyedProbe AguaLArenaFindRenaming
  AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaWordAppend AguaLArenaWordPushInvoke
  AguaLArenaWordInternCode AguaLArenaWordInternControl AguaLArenaWordInternFind AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction
  AguaLArenaParamProbeDenotation AguaLArenaParamSemanticPost AguaLArenaLevelStores AguaLArenaParamFullPost AguaLArenaParamPushFull AguaLArenaParamScratchFull.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaWordFind AguaLArenaKeyedProbe AguaLArenaFindRenaming
  AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaWordAppend AguaLArenaWordPushInvoke
  AguaLArenaWordInternCode AguaLArenaWordInternControl AguaLArenaWordInternFind AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction
  AguaLArenaParamProbeDenotation AguaLArenaParamSemanticPost AguaLArenaLevelStores AguaLArenaParamFullPost AguaLArenaParamPushFull AguaLArenaParamScratchFull.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaParamInternFull.
Local Opaque U W keyedProbe.
Theorem param_intern_full N names graph p fuel findName pushName pb sb s named on r final :
  LevelStores graph (heap s) -> LevelConstructed graph -> LevelObserved graph (heap s) -> names (locals s 0)=Some named ->
  WordBases (constructorSchema CParam) pb sb ->
  WordStore word LevelKind (constructorSchema CParam) fnvWord (heap s) on
    (paramRows (persistentLevels graph)) (paramRows (scratchLevels graph)) ->
  lookup p findName=Some (exactKeyedFind 15 1) ->
  lookup p pushName=Some (completeWordPush (constructorSchema CParam)) ->
  step p (exec p fuel) (wordInternBody findName pushName pb sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ ParamFullPost N names graph named value (heap final).
Proof.
  intros Stores Built Obs Child [PB SB] Store Find Push Run.
  pose proof Store as [_ [Open [Persistent [Scratch [Layout0 Layout1]]]]].
  change (step p (exec p fuel) (Seq (wordFindCall findName (W 0)) (Seq (wordHit pb)
    (Seq (Ite wordOpen (wordScratch findName pushName sb) Skip) (Seq (wordPushCall pushName (W 0)) (wordReturn pb)))))
    (setLoc s 1 (fnvWord (locals s 0)))=Ok (r,final)) in Run.
  set (start:=setLoc s 1 (fnvWord (locals s 0))) in *.
  cbn [step] in Run.
  destruct (step p (exec p fuel) (wordFindCall findName (W 0)) start) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (word_find_call word LevelKind (constructorSchema CParam) p fuel findName (W 0) start
    (paramRows (persistentLevels graph)) signal mid eq_refl Find Persistent Layout0 Call)
    as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite word_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add pb i); split; [reflexivity|].
    change (ParamFullPost N names graph named (add pb i) (heap s)).
    rewrite PB,<-handle_from_base; eapply param_full_post_hit; [exact Built|exact Stores|].
    exact (param_probe_denotes N names graph (heap s) (W 0) i (locals s 0) named j d eq_refl
      Persistent Layout0 (eq_sym Probe) Found eq_refl Child).
  - rewrite word_hit_zero in Run by reflexivity; cbn [bind step] in Run.
    set (ready:=setLocs start [3%nat;4%nat;5%nat;6%nat] [W 0;W 0;j;d]) in *.
    destruct (evalC wordOpen ready) as [opened|err] eqn:Opened; cbn [bind] in Run; [|discriminate].
    assert (On:opened=on) by (apply word_open_read with (s:=ready); assumption).
    subst opened; destruct on.
    + destruct (step p (exec p fuel) (wordScratch findName pushName sb) ready) as [[signal after]|err] eqn:Branch;
        cbn [bind] in Run; [|discriminate].
      destruct (param_scratch_full N names graph p fuel findName pushName sb ready named signal after
        Stores Built Obs Child eq_refl SB Store Find Push Branch) as [value [Signal Post]].
      subst signal; injection Run as Signal Output; subst r final.
      exists value; exact (conj eq_refl Post).
    + cbn [step bind] in Run.
      destruct (step p (exec p fuel) (wordPushCall pushName (W 0)) ready) as [[signal after]|err] eqn:Allocated;
        cbn [bind] in Run; [|discriminate].
      assert (MissProbe:keyedProbe 15 (heap ready) (W 0) (fnvWord (locals ready 0)) (locals ready 0)=
        [W 0;W 0;locals ready 5;d]) by (symmetry; exact Probe).
      destruct (param_push_full N names graph p pushName fuel ready named (locals ready 5) d signal after false pb
        Stores Built Obs Child Store eq_refl PB MissProbe Push Allocated) as [Signal Post].
      subst signal; rewrite word_return in Run; injection Run as Signal Output; subst r final.
      exists (add pb (locals after 4)); exact (conj eq_refl Post).
Qed.
Print Assumptions param_intern_full.
End AguaLArenaParamInternFull.
