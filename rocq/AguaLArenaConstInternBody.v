(** Complete packed-pair interning through the original conditional
    persistent probe, scratch lookup, checked append and growth. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaRelation
  AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts
  AguaLArenaPackKey AguaLArenaGrowHash AguaLArenaConstColumnPushInvoke AguaLArenaColumnPackedRelation AguaLArenaListsColumnCode AguaLArenaPackedInternCode
  AguaLArenaPackedInternControl AguaLArenaPackedInternFind AguaLArenaConstInternOutcome AguaLArenaPackedInternOutcome
  AguaLArenaPackedInternPrepare AguaLArenaConstInternAfterMiss.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaRelation
  AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts
  AguaLArenaPackKey AguaLArenaGrowHash AguaLArenaConstColumnPushInvoke AguaLArenaColumnPackedRelation AguaLArenaListsColumnCode AguaLArenaPackedInternCode
  AguaLArenaPackedInternControl AguaLArenaPackedInternFind AguaLArenaConstInternOutcome AguaLArenaPackedInternOutcome
  AguaLArenaPackedInternPrepare AguaLArenaConstInternAfterMiss.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaConstInternBody.
Local Opaque U W keyedProbe eqb.
Theorem const_intern_tail kind schema col table p fuel findName pushName pb sb s (on:bool) persistent scratch r final dd :
  SchemaWF schema -> recordWidth schema=W 1 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema -> locals s 2=fnvPair (locals s 0) (locals s 1) ->
  U (locals s 0)<4294967296 -> U (locals s 1)<4294967296 ->
  locals s 3=(if on then packedSkip (locals s 0) (locals s 1) else W 0) ->
  PackedColumnStore word kind schema col (W 0) (fun x=>x) fnvPair (heap s) on persistent scratch ->
  dd=listsHasParam table (heap s) (locals s 1) ->
  lookup p findName=Some (exactKeyedFind (slotArray schema) 2) -> lookup p pushName=Some (completeConstColumnPush schema col table) ->
  step p (exec p fuel) (packedInternTail findName pushName pb sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ ConstInternOutcome kind schema col pb sb (locals s 0,locals s 1) dd
    (heap s) on persistent scratch value (heap final).
Proof.
  intros WF Width C R S Hash A B Skip Rel Derived FindLookup PushLookup Run.
  pose proof (proj1 Rel) as [_ [_ [Persistent [Scratch [Layout0 Layout1]]]]].
  unfold packedInternTail in Run; cbn [step evalC evalCmp evalE bind] in Run.
  destruct (eqb (locals s 3) (W 0)) eqn:Select; cbn [step bind] in Run.
  - assert (Choice:packedChoice word kind on persistent (locals s 0,locals s 1)=find pairEq persistent (locals s 0,locals s 1)).
    { unfold packedChoice; cbn [fst snd]; rewrite <-Skip,Select; reflexivity. }
    destruct (step p (exec p fuel) (packedFindCall findName (W 0)) s) as [[signal mid]|err] eqn:Call;
      cbn [bind] in Run; [|discriminate].
    destruct (packed_find_call word kind schema p fuel findName (W 0) s persistent signal mid
      Hash A B FindLookup Persistent Layout0 Call) as [values [Signal [Output [Probe Result]]]].
    subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
    + rewrite packed_hit_one in Run by reflexivity; cbn [bind] in Run.
      injection Run as Signal Output; subst r final.
      exists (add pb i); split; [reflexivity|left; exists i; split; [reflexivity|split; [now rewrite Choice|reflexivity]]].
    + rewrite packed_hit_zero in Run by reflexivity; cbn [bind] in Run.
      set (ready:=setLocs s [4%nat;5%nat;6%nat;7%nat] [W 0;W 0;j;d]) in *.
      apply (const_after_miss kind schema col table p fuel findName pushName pb sb ready on persistent scratch r final dd
        WF Width C R S Hash A B Rel Derived FindLookup PushLookup).
      * change (packedChoice word kind on persistent (locals s 0,locals s 1)=None); now rewrite Choice.
      * intro Closed; exists d; symmetry; exact Probe.
      * exact Run.
  - apply (const_after_miss kind schema col table p fuel findName pushName pb sb s on persistent scratch r final dd
      WF Width C R S Hash A B Rel Derived FindLookup PushLookup).
    + unfold packedChoice; cbn [fst snd]; rewrite <-Skip,Select; reflexivity.
    + intro Closed; subst on; rewrite Skip,X64Words.eqb_refl in Select; discriminate.
    + exact Run.
Qed.
Theorem const_intern_body kind schema col table p fuel findName pushName pb sb s on persistent scratch r final dd :
  SchemaWF schema -> recordWidth schema=W 1 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema ->
  PackedColumnStore word kind schema col (W 0) (fun x=>x) fnvPair (heap s) on persistent scratch ->
  dd=listsHasParam table (heap s) (locals s 1) ->
  lookup p findName=Some (exactKeyedFind (slotArray schema) 2) -> lookup p pushName=Some (completeConstColumnPush schema col table) ->
  step p (exec p fuel) (packedInternBody findName pushName pb sb) s=Ok (r,final) ->
  U (locals s 0)<4294967296 /\ U (locals s 1)<4294967296 /\
  exists value,r=Returned [value] /\ ConstInternOutcome kind schema col pb sb (locals s 0,locals s 1) dd
    (heap s) on persistent scratch value (heap final).
Proof.
  intros WF Width C R S Rel Derived Find Push Run; pose proof (proj1 Rel) as [_ [Open Rest]].
  destruct (packed_intern_prepare p (exec p fuel) findName pushName pb sb s on r final Open Run) as [A [B Tail]].
  split; [exact A|split; [exact B|]].
  destruct on.
  - exact (const_intern_tail kind schema col table p fuel findName pushName pb sb (packedPrepared s true) true persistent scratch r final dd
      WF Width C R S eq_refl A B eq_refl Rel Derived Find Push Tail).
  - exact (const_intern_tail kind schema col table p fuel findName pushName pb sb (packedPrepared s false) false persistent scratch r final dd
      WF Width C R S eq_refl A B eq_refl Rel Derived Find Push Tail).
Qed.
Print Assumptions const_intern_body.
End AguaLArenaConstInternBody.
