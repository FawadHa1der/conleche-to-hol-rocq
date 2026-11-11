(** Complete original word-intern body through actual FNV, find and push
    calls and all persistent/scratch branches, including insertion growth. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable
  AguaLArenaRelation AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaWordFind AguaLArenaWordAppend AguaLArenaGrowHash
  AguaLArenaWordPushInvoke AguaLArenaWordInternCode AguaLArenaWordInternControl AguaLArenaWordInternFind
  AguaLArenaWordInternPush AguaLArenaWordInternScratch AguaLArenaWordInternOutcome.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaRelation
  AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaWordFind AguaLArenaWordAppend AguaLArenaGrowHash AguaLArenaWordPushInvoke
  AguaLArenaWordInternCode AguaLArenaWordInternControl AguaLArenaWordInternFind AguaLArenaWordInternPush AguaLArenaWordInternScratch AguaLArenaWordInternOutcome.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaWordInternBody.
Local Opaque U W keyedProbe.
Theorem word_intern_body D kind schema p fuel findName pushName pb sb s on persistent scratch r final dd :
  SchemaWF schema -> recordWidth schema=W 1 -> WordStore D kind schema fnvWord (heap s) on persistent scratch ->
  lookup p findName=Some (exactKeyedFind (slotArray schema) 1) -> lookup p pushName=Some (completeWordPush schema) ->
  step p (exec p fuel) (wordInternBody findName pushName pb sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ WordInternOutcome D kind schema pb sb (locals s 0) dd (heap s) on persistent scratch value (heap final).
Proof.
  intros WF Width Rel FindLookup PushLookup Run.
  pose proof Rel as [_ [Open [Persistent [Scratch [Layout0 Layout1]]]]].
  change (step p (exec p fuel) (Seq (wordFindCall findName (W 0)) (Seq (wordHit pb)
    (Seq (Ite wordOpen (wordScratch findName pushName sb) Skip) (Seq (wordPushCall pushName (W 0)) (wordReturn pb)))))
    (setLoc s 1 (fnvWord (locals s 0)))=Ok (r,final)) in Run.
  set (start:=setLoc s 1 (fnvWord (locals s 0))) in *.
  cbn [step] in Run.
  destruct (step p (exec p fuel) (wordFindCall findName (W 0)) start) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (word_find_call D kind schema p fuel findName (W 0) start persistent signal mid
    eq_refl FindLookup Persistent Layout0 Call) as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite word_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add pb i); split; [reflexivity|left; exists i; exact (conj eq_refl (conj Found eq_refl))].
  - rewrite word_hit_zero in Run by reflexivity; cbn [bind step] in Run.
    set (ready:=setLocs start [3%nat;4%nat;5%nat;6%nat] [W 0;W 0;j;d]) in *.
    destruct (evalC wordOpen ready) as [opened|err] eqn:Opened; cbn [bind] in Run; [|discriminate].
    assert (On:opened=on) by (apply word_open_read with (s:=ready); assumption).
    subst opened; destruct on.
    + destruct (step p (exec p fuel) (wordScratch findName pushName sb) ready) as [[signal after]|err] eqn:Branch;
        cbn [bind] in Run; [|discriminate].
      destruct (word_scratch_body D kind schema p fuel findName pushName sb ready true persistent scratch signal after dd
        WF Width eq_refl Rel FindLookup PushLookup Branch) as [value [Signal [Hit|Push]]].
      * subst signal; injection Run as Signal Output; subst r final.
        exists value; split; [reflexivity|right; left; exact (conj Missing (conj eq_refl Hit))].
      * subst signal; injection Run as Signal Output; subst r final.
        exists value; split; [reflexivity|right; right; right].
        destruct Push as [Value [Miss Updated]]; exact (conj Missing (conj eq_refl (conj Miss (conj Value Updated)))).
    + cbn [step bind] in Run.
      destruct (step p (exec p fuel) (wordPushCall pushName (W 0)) ready) as [[signal after]|err] eqn:Push;
        cbn [bind] in Run; [|discriminate].
      assert (MissProbe:keyedProbe (slotArray schema) (heap ready) (W 0) (fnvWord (locals ready 0)) (locals ready 0)=
        [W 0;W 0;locals ready 5;d]) by (symmetry; exact Probe).
      destruct (word_push_call_persistent D kind schema p fuel pushName ready persistent scratch d signal after dd
        WF Width Rel MissProbe PushLookup Push) as [Signal [Index Updated]].
      subst signal; rewrite word_return in Run; rewrite Index in Run.
      injection Run as Signal Output; subst r final.
      exists (add pb (count schema (heap s) (W 0))); split; [reflexivity|right; right; left].
      exact (conj Missing (conj eq_refl (conj eq_refl Updated))).
Qed.
Print Assumptions word_intern_body.
End AguaLArenaWordInternBody.
