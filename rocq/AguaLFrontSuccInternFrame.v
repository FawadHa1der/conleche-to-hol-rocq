(** Actual successor intern control preserves complete frontend table
    storage across both tiers, metadata append and optional growth. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaWordFind AguaLArenaKeyedProbe AguaLArenaFindRenaming
  AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaWordAppend AguaLArenaWordPushInvoke
  AguaLArenaWordInternCode AguaLArenaWordInternControl AguaLArenaWordInternFind AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction
  AguaLArenaParamProbeDenotation AguaLArenaParamSemanticPost AguaLArenaParamPushSemantic AguaLArenaParamScratchSemantic AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaWordPushCallProtected AguaLArenaParamScratchProtected AguaLArenaNameStores AguaLArenaLevelColumnPushInvoke AguaLFrontAllTableFrame AguaLFrontSuccPushFrame AguaLFrontSuccScratchFrame.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaWordFind AguaLArenaKeyedProbe AguaLArenaFindRenaming
  AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaWordAppend AguaLArenaWordPushInvoke
  AguaLArenaWordInternCode AguaLArenaWordInternControl AguaLArenaWordInternFind AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction
  AguaLArenaParamProbeDenotation AguaLArenaParamSemanticPost AguaLArenaParamPushSemantic AguaLArenaParamScratchSemantic AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaWordPushCallProtected AguaLArenaParamScratchProtected AguaLArenaNameStores AguaLArenaLevelColumnPushInvoke AguaLFrontAllTableFrame AguaLFrontSuccPushFrame AguaLFrontSuccScratchFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSuccInternFrame.
Local Opaque U W keyedProbe.
Theorem front_succ_intern_frame table p fuel findName pushName pb sb s on persistent scratch r final :
  WordStore word LevelKind (constructorSchema CSucc) fnvWord (heap s) on persistent scratch ->
  lookup p findName=Some (exactKeyedFind 7 1) ->
  lookup p pushName=Some (completeLevelColumnPush (constructorSchema CSucc) 55 table) ->
  step p (exec p fuel) (wordInternBody findName pushName pb sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ FrontTablesFrame (heap s) (heap final).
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
    exists (add pb i); split; [reflexivity|apply front_tables_refl].
  - rewrite word_hit_zero in Run by reflexivity; cbn [bind step] in Run.
    set (ready:=setLocs start [3%nat;4%nat;5%nat;6%nat] [W 0;W 0;j;d]) in *.
    destruct (evalC wordOpen ready) as [opened|err] eqn:Opened; cbn [bind] in Run; [|discriminate].
    assert (On:opened=on) by (apply word_open_read with (s:=ready); assumption).
    subst opened; destruct on.
    + destruct (step p (exec p fuel) (wordScratch findName pushName sb) ready) as [[signal after]|err] eqn:Branch;
        cbn [bind] in Run; [|discriminate].
      destruct (front_succ_scratch_frame table p fuel findName pushName sb ready persistent scratch signal after
        eq_refl Store Find Push Branch) as [value [Signal Frame]].
      subst signal; injection Run as Signal Output; subst r final.
      exists value; exact (conj eq_refl Frame).
    + cbn [step bind] in Run.
      destruct (step p (exec p fuel) (wordPushCall pushName (W 0)) ready) as [[signal after]|err] eqn:Allocated;
        cbn [bind] in Run; [|discriminate].
      assert (MissProbe:keyedProbe 7 (heap ready) (W 0) (fnvWord (locals ready 0)) (locals ready 0)=
        [W 0;W 0;locals ready 5;d]) by (symmetry; exact Probe).
      destruct (front_succ_push_call_frame p pushName fuel table ready (W 0) d signal after
        ltac:(change (0<2);reflexivity) Layout0 MissProbe Push Allocated) as [Signal Frame].
      subst signal; rewrite word_return in Run; injection Run as Signal Output; subst r final.
      exists (add pb (locals after 4)); exact (conj eq_refl Frame).
Qed.
Print Assumptions front_succ_intern_frame.
End AguaLFrontSuccInternFrame.
