(** The actual branch after a persistent miss or a source skip. A persistent
    probe result is needed only on the closed-scratch insertion path. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaRelation
  AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaWordFind AguaLArenaWordInternCode
  AguaLArenaGrowHash AguaLArenaLevelColumnPushInvoke AguaLArenaColumnWordRelation AguaLArenaLevelColumnCode AguaLArenaSortInternCode
  AguaLArenaWordInternControl AguaLArenaLevelInternPush AguaLArenaLevelInternScratch AguaLArenaSortInternOutcome.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaRelation
  AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaWordFind AguaLArenaWordInternCode
  AguaLArenaGrowHash AguaLArenaLevelColumnPushInvoke AguaLArenaColumnWordRelation AguaLArenaLevelColumnCode AguaLArenaSortInternCode
  AguaLArenaWordInternControl AguaLArenaLevelInternPush AguaLArenaLevelInternScratch AguaLArenaSortInternOutcome.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSortInternAfterMiss.
Local Opaque U W keyedProbe.
Theorem sort_after_miss kind schema col table p fuel findName pushName pb sb s on persistent scratch r final dd :
  SchemaWF schema -> recordWidth schema=W 1 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema -> locals s 1=fnvWord (locals s 0) ->
  WordColumnStore word kind schema col (W 0) (fun x=>x) fnvWord (heap s) on persistent scratch ->
  dd=levelHasParam table (heap s) (locals s 0) ->
  lookup p findName=Some (exactKeyedFind (slotArray schema) 1) -> lookup p pushName=Some (completeLevelColumnPush schema col table) ->
  sortChoice kind on persistent (locals s 0)=None ->
  (on=false -> exists d,keyedProbe (slotArray schema) (heap s) (W 0)
    (fnvWord (locals s 0)) (locals s 0)=[W 0;W 0;locals s 5;d]) ->
  step p (exec p fuel) (Seq (Ite wordOpen (wordScratch findName pushName sb) Skip)
    (Seq (wordPushCall pushName (W 0)) (wordReturn pb))) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ SortInternOutcome kind schema col pb sb (locals s 0) dd
    (heap s) on persistent scratch value (heap final).
Proof.
  intros WF Width C R S Hash Rel Derived FindLookup PushLookup Missing Probe Run.
  pose proof (proj1 Rel) as [_ [Open Rest]].
  cbn [step] in Run; destruct (evalC wordOpen s) as [opened|err] eqn:Opened; cbn [bind] in Run; [|discriminate].
  assert (On:opened=on) by (apply word_open_read with (s:=s); assumption).
  subst opened; destruct on.
  - destruct (step p (exec p fuel) (wordScratch findName pushName sb) s) as [[signal after]|err] eqn:Branch;
      cbn [bind] in Run; [|discriminate].
    destruct (level_scratch_body kind schema col table p fuel findName pushName sb s true persistent scratch signal after dd
      WF Width C R S Hash Rel Derived FindLookup PushLookup Branch) as [value [Signal [Hit|Push]]].
    + subst signal; injection Run as Signal Output; subst r final.
      exists value; split; [reflexivity|right; left; exact (conj Missing (conj eq_refl Hit))].
    + subst signal; injection Run as Signal Output; subst r final.
      exists value; split; [reflexivity|right; right; right].
      destruct Push as [Value [Miss Updated]]; exact (conj Missing (conj eq_refl (conj Miss (conj Value Updated)))).
  - cbn [step bind] in Run.
    destruct (step p (exec p fuel) (wordPushCall pushName (W 0)) s) as [[signal after]|err] eqn:Push;
      cbn [bind] in Run; [|discriminate].
    destruct (Probe eq_refl) as [d MissProbe].
    destruct (level_push_call_persistent kind schema col table p fuel pushName s persistent scratch d signal after dd
      WF Width C R S Rel MissProbe Derived PushLookup Push) as [Signal [Index Updated]].
    subst signal; rewrite word_return in Run; rewrite Index in Run.
    injection Run as Signal Output; subst r final.
    exists (add pb (count schema (heap s) (W 0))); split; [reflexivity|right; right; left].
    exact (conj Missing (conj eq_refl (conj eq_refl Updated))).
Qed.
Print Assumptions sort_after_miss.
End AguaLArenaSortInternAfterMiss.
