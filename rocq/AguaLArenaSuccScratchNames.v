(** Both actual scratch parameter-intern paths have the precise constructor
    footprint, including the complete optional exact-key growth. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaWordFind AguaLArenaKeyedProbe AguaLArenaFindRenaming
  AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaWordPushInvoke AguaLArenaWordInternCode
  AguaLArenaWordInternControl AguaLArenaWordInternFind AguaLArenaProtectedMemory
  AguaLArenaProtectedObservations AguaLArenaWordPushCallProtected AguaLArenaNameStores AguaLArenaLevelColumnPushInvoke AguaLArenaSuccPushCallNames.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaWordFind AguaLArenaKeyedProbe AguaLArenaFindRenaming
  AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaWordPushInvoke AguaLArenaWordInternCode
  AguaLArenaWordInternControl AguaLArenaWordInternFind AguaLArenaProtectedMemory
  AguaLArenaProtectedObservations AguaLArenaWordPushCallProtected AguaLArenaNameStores AguaLArenaLevelColumnPushInvoke AguaLArenaSuccPushCallNames.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSuccScratchNames.
Local Opaque U W keyedProbe.
Theorem succ_scratch_names names table p fuel findName pushName sb s persistent scratch r final :
  NameStores names (heap s) -> locals s 1=fnvWord (locals s 0) ->
  WordStore word LevelKind (constructorSchema CSucc) fnvWord (heap s) true persistent scratch ->
  lookup p findName=Some (exactKeyedFind 7 1) ->
  lookup p pushName=Some (completeLevelColumnPush (constructorSchema CSucc) 55 table) ->
  step p (exec p fuel) (wordScratch findName pushName sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ NameStores names (heap final).
Proof.
  intros Names Hash Store Find Push Run.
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
    exists (add sb i); split; [reflexivity|exact Names].
  - rewrite word_hit_zero in Run by reflexivity; cbn [bind] in Run.
    set (ready:=setLocs s [3%nat;4%nat;5%nat;6%nat] [W 0;W 0;j;d]) in *.
    destruct (step p (exec p fuel) (wordPushCall pushName (W 1)) ready) as [[signal after]|err] eqn:Allocated;
      cbn [bind] in Run; [|discriminate].
    assert (MissProbe:keyedProbe 7 (heap ready) (W 1) (fnvWord (locals ready 0)) (locals ready 0)=
      [W 0;W 0;locals ready 5;d]) by (symmetry; exact Probe).
    destruct (succ_push_call_names names p pushName fuel table ready (W 1) d signal after
      Names ltac:(change (1<2); reflexivity) Layout1 MissProbe Push Allocated) as [Signal Frame].
    subst signal; rewrite word_return in Run; injection Run as Signal Output; subst r final.
    exists (add sb (locals after 4)); exact (conj eq_refl Frame).
Qed.
Print Assumptions succ_scratch_names.
End AguaLArenaSuccScratchNames.
