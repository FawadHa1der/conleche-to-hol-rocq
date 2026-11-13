(** Exact scratch successor-intern control: real probe hits and complete
    allocation/growth both return the same recursive successor meaning. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaWordFind AguaLArenaKeyedProbe AguaLArenaFindRenaming
  AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnWordRelation AguaLArenaLevelColumnPushInvoke
  AguaLArenaWordInternCode AguaLArenaWordInternControl AguaLArenaWordInternFind AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction
  AguaLArenaSuccProbeDenotation AguaLArenaSuccSemanticPost AguaLArenaLevelStores AguaLArenaSuccFullPost AguaLArenaSuccPushFull.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaWordFind AguaLArenaKeyedProbe AguaLArenaFindRenaming
  AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnWordRelation AguaLArenaLevelColumnPushInvoke
  AguaLArenaWordInternCode AguaLArenaWordInternControl AguaLArenaWordInternFind AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction
  AguaLArenaSuccProbeDenotation AguaLArenaSuccSemanticPost AguaLArenaLevelStores AguaLArenaSuccFullPost AguaLArenaSuccPushFull.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSuccScratchFull.
Local Opaque U W keyedProbe.
Theorem succ_scratch_full N names graph p fuel findName pushName sb s child r final :
  LevelStores graph (heap s) -> LevelConstructed graph -> LevelObserved graph (heap s) -> LevelDenotes N names graph (locals s 0) child ->
  locals s 1=fnvWord (locals s 0) -> sb=makeHandle (constructorSchema CSucc) (W 1) (W 0) ->
  WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun x=>x) fnvWord (heap s) true
    (succRows (persistentLevels graph)) (succRows (scratchLevels graph)) ->
  lookup p findName=Some (exactKeyedFind 7 1) ->
  lookup p pushName=Some (completeLevelColumnPush (constructorSchema CSucc) 55 arenaTagTable) ->
  step p (exec p fuel) (wordScratch findName pushName sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ SuccFullPost N names graph child value (heap final).
Proof.
  intros Stores Built Obs Child Hash Base Store Find Push Run.
  pose proof (proj1 Store) as [_ [Flag [Persistent [Scratch [Layout0 Layout1]]]]].
  assert (Open:levelScratchOpen graph=true) by (rewrite <-(proj1 Obs); exact Flag).
  unfold wordScratch in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (wordFindCall findName (W 1)) s) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (word_find_call word LevelKind (constructorSchema CSucc) p fuel findName (W 1) s
    (succRows (scratchLevels graph)) signal mid Hash Find Scratch Layout1 Call)
    as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite word_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add sb i); split; [reflexivity|].
    change (SuccFullPost N names graph child (add sb i) (heap s)).
    rewrite Base,<-handle_from_base; eapply succ_full_post_hit; [exact Built|exact Stores|].
    exact (succ_probe_denotes N names graph (heap s) (W 1) i (locals s 0) child j d eq_refl
      Scratch Layout1 (eq_sym Probe) Found Open Child).
  - rewrite word_hit_zero in Run by reflexivity; cbn [bind] in Run.
    set (ready:=setLocs s [3%nat;4%nat;5%nat;6%nat] [W 0;W 0;j;d]) in *.
    destruct (step p (exec p fuel) (wordPushCall pushName (W 1)) ready) as [[signal after]|err] eqn:Allocated;
      cbn [bind] in Run; [|discriminate].
    assert (MissProbe:keyedProbe 7 (heap ready) (W 1) (fnvWord (locals ready 0)) (locals ready 0)=
      [W 0;W 0;locals ready 5;d]) by (symmetry; exact Probe).
    destruct (succ_push_full N names graph p pushName fuel ready child (locals ready 5) d signal after true sb
      Stores Built Obs Child Store eq_refl Base MissProbe Push Allocated) as [Signal Post].
    subst signal; rewrite word_return in Run; injection Run as Signal Output; subst r final.
    exists (add sb (locals after 4)); exact (conj eq_refl Post).
Qed.
Print Assumptions succ_scratch_full.
End AguaLArenaSuccScratchFull.
