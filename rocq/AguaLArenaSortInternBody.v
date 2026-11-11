(** Complete one-word derived-column interning through the original conditional
    persistent probe, scratch lookup, checked append and growth. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaRelation
  AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaWordFind AguaLArenaWordInternCode
  AguaLArenaGrowHash AguaLArenaLevelColumnPushInvoke AguaLArenaColumnWordRelation AguaLArenaLevelColumnCode AguaLArenaSortInternCode
  AguaLArenaWordInternControl AguaLArenaWordInternFind AguaLArenaSortInternOutcome
  AguaLArenaSortInternPrepare AguaLArenaSortInternAfterMiss.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaRelation
  AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaWordFind AguaLArenaWordInternCode
  AguaLArenaGrowHash AguaLArenaLevelColumnPushInvoke AguaLArenaColumnWordRelation AguaLArenaLevelColumnCode AguaLArenaSortInternCode
  AguaLArenaWordInternControl AguaLArenaWordInternFind AguaLArenaSortInternOutcome
  AguaLArenaSortInternPrepare AguaLArenaSortInternAfterMiss.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSortInternBody.
Local Opaque U W keyedProbe eqb.
Theorem sort_intern_tail kind schema col table p fuel findName pushName pb sb s (on:bool) persistent scratch r final dd :
  SchemaWF schema -> recordWidth schema=W 1 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema -> locals s 1=fnvWord (locals s 0) ->
  locals s 2=(if on then sortSkip (locals s 0) else W 0) ->
  WordColumnStore word kind schema col (W 0) (fun x=>x) fnvWord (heap s) on persistent scratch ->
  dd=levelHasParam table (heap s) (locals s 0) ->
  lookup p findName=Some (exactKeyedFind (slotArray schema) 1) -> lookup p pushName=Some (completeLevelColumnPush schema col table) ->
  step p (exec p fuel) (sortInternTail findName pushName pb sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ SortInternOutcome kind schema col pb sb (locals s 0) dd
    (heap s) on persistent scratch value (heap final).
Proof.
  intros WF Width C R S Hash Skip Rel Derived FindLookup PushLookup Run.
  pose proof (proj1 Rel) as [_ [_ [Persistent [Scratch [Layout0 Layout1]]]]].
  unfold sortInternTail in Run; cbn [step evalC evalCmp evalE bind] in Run.
  destruct (eqb (locals s 2) (W 0)) eqn:Select; cbn [step bind] in Run.
  - assert (Choice:sortChoice kind on persistent (locals s 0)=find eqb persistent (locals s 0)).
    { unfold sortChoice; cbn [fst snd]; rewrite <-Skip,Select; reflexivity. }
    destruct (step p (exec p fuel) (wordFindCall findName (W 0)) s) as [[signal mid]|err] eqn:Call;
      cbn [bind] in Run; [|discriminate].
    destruct (word_find_call word kind schema p fuel findName (W 0) s persistent signal mid
      Hash FindLookup Persistent Layout0 Call) as [values [Signal [Output [Probe Result]]]].
    subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
    + rewrite word_hit_one in Run by reflexivity; cbn [bind] in Run.
      injection Run as Signal Output; subst r final.
      exists (add pb i); split; [reflexivity|left; exists i; split; [reflexivity|split; [now rewrite Choice|reflexivity]]].
    + rewrite word_hit_zero in Run by reflexivity; cbn [bind] in Run.
      set (ready:=setLocs s [3%nat;4%nat;5%nat;6%nat] [W 0;W 0;j;d]) in *.
      apply (sort_after_miss kind schema col table p fuel findName pushName pb sb ready on persistent scratch r final dd
        WF Width C R S Hash Rel Derived FindLookup PushLookup).
      * change (sortChoice kind on persistent (locals s 0)=None); now rewrite Choice.
      * intro Closed; exists d; symmetry; exact Probe.
      * exact Run.
  - apply (sort_after_miss kind schema col table p fuel findName pushName pb sb s on persistent scratch r final dd
      WF Width C R S Hash Rel Derived FindLookup PushLookup).
    + unfold sortChoice; cbn [fst snd]; rewrite <-Skip,Select; reflexivity.
    + intro Closed; subst on; rewrite Skip,X64Words.eqb_refl in Select; discriminate.
    + exact Run.
Qed.
Theorem sort_intern_body kind schema col table p fuel findName pushName pb sb s on persistent scratch r final dd :
  SchemaWF schema -> recordWidth schema=W 1 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema ->
  WordColumnStore word kind schema col (W 0) (fun x=>x) fnvWord (heap s) on persistent scratch ->
  dd=levelHasParam table (heap s) (locals s 0) ->
  lookup p findName=Some (exactKeyedFind (slotArray schema) 1) -> lookup p pushName=Some (completeLevelColumnPush schema col table) ->
  step p (exec p fuel) (sortInternBody findName pushName pb sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ SortInternOutcome kind schema col pb sb (locals s 0) dd
    (heap s) on persistent scratch value (heap final).
Proof.
  intros WF Width C R S Rel Derived Find Push Run; pose proof (proj1 Rel) as [_ [Open Rest]].
  pose proof (sort_intern_prepare p (exec p fuel) findName pushName pb sb s on r final Open Run) as Tail.
  destruct on.
  - exact (sort_intern_tail kind schema col table p fuel findName pushName pb sb (sortPrepared s true) true persistent scratch r final dd
      WF Width C R S eq_refl eq_refl Rel Derived Find Push Tail).
  - exact (sort_intern_tail kind schema col table p fuel findName pushName pb sb (sortPrepared s false) false persistent scratch r final dd
      WF Width C R S eq_refl eq_refl Rel Derived Find Push Tail).
Qed.
Print Assumptions sort_intern_body.
End AguaLArenaSortInternBody.
