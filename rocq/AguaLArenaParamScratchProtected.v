(** Both actual scratch parameter-intern paths have the precise constructor
    footprint, including the complete optional exact-key growth. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaWordFind AguaLArenaKeyedProbe AguaLArenaFindRenaming
  AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaWordPushInvoke AguaLArenaWordInternCode
  AguaLArenaWordInternControl AguaLArenaWordInternFind AguaLArenaProtectedMemory
  AguaLArenaProtectedObservations AguaLArenaWordPushCallProtected.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaWordFind AguaLArenaKeyedProbe AguaLArenaFindRenaming
  AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaWordPushInvoke AguaLArenaWordInternCode
  AguaLArenaWordInternControl AguaLArenaWordInternFind AguaLArenaProtectedMemory
  AguaLArenaProtectedObservations AguaLArenaWordPushCallProtected.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaParamScratchProtected.
Local Opaque U W keyedProbe.
Theorem param_scratch_protected p fuel findName pushName sb s persistent scratch r final :
  locals s 1=fnvWord (locals s 0) ->
  WordStore word LevelKind (constructorSchema CParam) fnvWord (heap s) true persistent scratch ->
  lookup p findName=Some (exactKeyedFind 15 1) ->
  lookup p pushName=Some (completeWordPush (constructorSchema CParam)) ->
  step p (exec p fuel) (wordScratch findName pushName sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ ConstructorFrame CParam (heap s) (heap final).
Proof.
  intros Hash Store Find Push Run.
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
    exists (add sb i); split; [reflexivity|apply store_frame_refl].
  - rewrite word_hit_zero in Run by reflexivity; cbn [bind] in Run.
    set (ready:=setLocs s [3%nat;4%nat;5%nat;6%nat] [W 0;W 0;j;d]) in *.
    destruct (step p (exec p fuel) (wordPushCall pushName (W 1)) ready) as [[signal after]|err] eqn:Allocated;
      cbn [bind] in Run; [|discriminate].
    assert (MissProbe:keyedProbe 15 (heap ready) (W 1) (fnvWord (locals ready 0)) (locals ready 0)=
      [W 0;W 0;locals ready 5;d]) by (symmetry; exact Probe).
    destruct (word_push_call_protected CParam p pushName fuel ready (W 1) d signal after
      eq_refl ltac:(change (1<2); reflexivity) Layout1 MissProbe Push Allocated) as [Signal Frame].
    subst signal; rewrite word_return in Run; injection Run as Signal Output; subst r final.
    exists (add sb (locals after 4)); exact (conj eq_refl Frame).
Qed.
Print Assumptions param_scratch_protected.
End AguaLArenaParamScratchProtected.
