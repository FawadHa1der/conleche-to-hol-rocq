(** Exact scratch parameter-intern control: real probe hits and complete
    allocation/growth both return the same stored-name parameter meaning. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaWordFind AguaLArenaKeyedProbe AguaLArenaFindRenaming
  AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaWordAppend AguaLArenaWordPushInvoke
  AguaLArenaWordInternCode AguaLArenaWordInternControl AguaLArenaWordInternFind AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction
  AguaLArenaParamProbeDenotation AguaLArenaParamSemanticPost AguaLArenaLevelStores AguaLArenaParamFullPost AguaLArenaParamPushFull.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaWordFind AguaLArenaKeyedProbe AguaLArenaFindRenaming
  AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaWordAppend AguaLArenaWordPushInvoke
  AguaLArenaWordInternCode AguaLArenaWordInternControl AguaLArenaWordInternFind AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction
  AguaLArenaParamProbeDenotation AguaLArenaParamSemanticPost AguaLArenaLevelStores AguaLArenaParamFullPost AguaLArenaParamPushFull.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaParamScratchFull.
Local Opaque U W keyedProbe.
Theorem param_scratch_full N names graph p fuel findName pushName sb s named r final :
  LevelStores graph (heap s) -> LevelConstructed graph -> LevelObserved graph (heap s) -> names (locals s 0)=Some named ->
  locals s 1=fnvWord (locals s 0) -> sb=makeHandle (constructorSchema CParam) (W 1) (W 0) ->
  WordStore word LevelKind (constructorSchema CParam) fnvWord (heap s) true
    (paramRows (persistentLevels graph)) (paramRows (scratchLevels graph)) ->
  lookup p findName=Some (exactKeyedFind 15 1) ->
  lookup p pushName=Some (completeWordPush (constructorSchema CParam)) ->
  step p (exec p fuel) (wordScratch findName pushName sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ ParamFullPost N names graph named value (heap final).
Proof.
  intros Stores Built Obs Child Hash Base Store Find Push Run.
  pose proof Store as [_ [Flag [Persistent [Scratch [Layout0 Layout1]]]]].
  assert (Open:levelScratchOpen graph=true) by (rewrite <-(proj1 Obs); exact Flag).
  unfold wordScratch in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (wordFindCall findName (W 1)) s) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (word_find_call word LevelKind (constructorSchema CParam) p fuel findName (W 1) s
    (paramRows (scratchLevels graph)) signal mid Hash Find Scratch Layout1 Call)
    as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite word_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add sb i); split; [reflexivity|].
    change (ParamFullPost N names graph named (add sb i) (heap s)).
    rewrite Base,<-handle_from_base; eapply param_full_post_hit; [exact Built|exact Stores|].
    exact (param_probe_denotes N names graph (heap s) (W 1) i (locals s 0) named j d eq_refl
      Scratch Layout1 (eq_sym Probe) Found Open Child).
  - rewrite word_hit_zero in Run by reflexivity; cbn [bind] in Run.
    set (ready:=setLocs s [3%nat;4%nat;5%nat;6%nat] [W 0;W 0;j;d]) in *.
    destruct (step p (exec p fuel) (wordPushCall pushName (W 1)) ready) as [[signal after]|err] eqn:Allocated;
      cbn [bind] in Run; [|discriminate].
    assert (MissProbe:keyedProbe 15 (heap ready) (W 1) (fnvWord (locals ready 0)) (locals ready 0)=
      [W 0;W 0;locals ready 5;d]) by (symmetry; exact Probe).
    destruct (param_push_full N names graph p pushName fuel ready named (locals ready 5) d signal after true sb
      Stores Built Obs Child Store eq_refl Base MissProbe Push Allocated) as [Signal Post].
    subst signal; rewrite word_return in Run; injection Run as Signal Output; subst r final.
    exists (add sb (locals after 4)); exact (conj eq_refl Post).
Qed.
Print Assumptions param_scratch_full.
End AguaLArenaParamScratchFull.
