(** Complete scratch interning branch through its real find and push calls,
    including the insertion path that may grow and rehash the table. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaRelation
  AguaLArenaWordFind AguaLArenaWordAppend AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaGrowHash
  AguaLArenaWordPushInvoke AguaLArenaWordInternCode AguaLArenaWordInternControl AguaLArenaWordInternFind AguaLArenaWordInternPush.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaRelation AguaLArenaWordFind
  AguaLArenaWordAppend AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaWordPushInvoke AguaLArenaWordInternCode
  AguaLArenaWordInternControl AguaLArenaWordInternFind AguaLArenaWordInternPush.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaWordInternScratch.
Local Opaque U W keyedProbe.
Theorem word_scratch_body D kind schema p fuel findName pushName sb s on persistent scratch r final dd :
  SchemaWF schema -> recordWidth schema=W 1 -> locals s 1=fnvWord (locals s 0) ->
  WordStore D kind schema fnvWord (heap s) on persistent scratch ->
  lookup p findName=Some (exactKeyedFind (slotArray schema) 1) -> lookup p pushName=Some (completeWordPush schema) ->
  step p (exec p fuel) (wordScratch findName pushName sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\
    ((exists i,value=add sb i /\ find eqb scratch (locals s 0)=Some (decode (makeHandle schema (W 1) i)) /\ heap final=heap s) \/
    (value=add sb (count schema (heap s) (W 1)) /\ find eqb scratch (locals s 0)=None /\
      WordStore D kind schema fnvWord (heap final) on persistent
        (push eqb scratch (locals s 0) dd (decode (makeHandle schema (W 1) (count schema (heap s) (W 1))))))).
Proof.
  intros WF Width Hash Rel FindLookup PushLookup Run.
  pose proof Rel as [_ [_ [Persistent [Scratch [Layout0 Layout1]]]]].
  unfold wordScratch in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (wordFindCall findName (W 1)) s) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (word_find_call D kind schema p fuel findName (W 1) s scratch signal mid
    Hash FindLookup Scratch Layout1 Call) as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite word_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add sb i); split; [reflexivity|left; exists i; exact (conj eq_refl (conj Found eq_refl))].
  - rewrite word_hit_zero in Run by reflexivity; cbn [bind] in Run.
    set (ready:=setLocs s [3%nat;4%nat;5%nat;6%nat] [W 0;W 0;j;d]) in *.
    destruct (step p (exec p fuel) (wordPushCall pushName (W 1)) ready) as [[signal after]|err] eqn:Push;
      cbn [bind] in Run; [|discriminate].
    assert (MissProbe:keyedProbe (slotArray schema) (heap ready) (W 1) (fnvWord (locals ready 0)) (locals ready 0)=
      [W 0;W 0;locals ready 5;d]) by (symmetry; exact Probe).
    destruct (word_push_call_scratch D kind schema p fuel pushName ready on persistent scratch d signal after dd
      WF Width Rel MissProbe PushLookup Push) as [Signal [Index Updated]].
    subst signal; rewrite word_return in Run; rewrite Index in Run.
    injection Run as Signal Output; subst r final.
    exists (add sb (count schema (heap s) (W 1))); split; [reflexivity|right; exact (conj eq_refl (conj Missing Updated))].
Qed.
Print Assumptions word_scratch_body.
End AguaLArenaWordInternScratch.
