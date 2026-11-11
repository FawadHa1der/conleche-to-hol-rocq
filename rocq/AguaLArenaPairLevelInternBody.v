(** Complete original word-intern body through actual FNV, find and push
    calls and all persistent/scratch branches, including insertion growth. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable
  AguaLArenaRelation AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaPairFind AguaLArenaPairContracts AguaLArenaPackKey AguaLArenaGrowHash
  AguaLArenaPairColumnPushInvoke AguaLArenaColumnPackedRelation AguaLArenaPairColumnCode AguaLArenaPackedInternCode AguaLArenaPairLevelInternCode AguaLArenaPairLevelInternPrepare AguaLArenaPackedInternControl AguaLArenaPackedInternFind
  AguaLArenaPairLevelInternPush AguaLArenaPairLevelInternScratch AguaLArenaPairLevelInternOutcome.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaRelation
  AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaPairFind AguaLArenaPairContracts AguaLArenaPackKey AguaLArenaGrowHash AguaLArenaPairColumnPushInvoke AguaLArenaColumnPackedRelation AguaLArenaPairColumnCode
  AguaLArenaPackedInternCode AguaLArenaPairLevelInternCode AguaLArenaPairLevelInternPrepare AguaLArenaPackedInternControl AguaLArenaPackedInternFind AguaLArenaPairLevelInternPush AguaLArenaPairLevelInternScratch AguaLArenaPairLevelInternOutcome.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPairLevelInternBody.
Local Opaque U W keyedProbe.
Theorem pair_level_intern_tail kind schema col table p fuel findName pushName pb sb s on persistent scratch r final dd :
  SchemaWF schema -> recordWidth schema=W 1 -> locals s 2=fnvPair (locals s 0) (locals s 1) ->
  U (locals s 0)<4294967296 -> U (locals s 1)<4294967296 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema -> PackedColumnStore word kind schema col (W 0) (fun x=>x) fnvPair (heap s) on persistent scratch ->
  dd=pairHasParam table (heap s) (locals s 0) (locals s 1) ->
  lookup p findName=Some (exactKeyedFind (slotArray schema) 2) -> lookup p pushName=Some (completePairColumnPush schema col table) ->
  step p (exec p fuel) (pairLevelInternTail findName pushName pb sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ PairLevelInternOutcome kind schema col pb sb (locals s 0,locals s 1) dd (heap s) on persistent scratch value (heap final).
Proof.
  intros WF Width Hash A B C R S Rel Derived FindLookup PushLookup Run.
  pose proof (proj1 Rel) as [_ [Open [Persistent [Scratch [Layout0 Layout1]]]]].
  set (start:=s) in *; unfold pairLevelInternTail in Run.
  cbn [step] in Run.
  destruct (step p (exec p fuel) (packedFindCall findName (W 0)) start) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (packed_find_call word kind schema p fuel findName (W 0) start persistent signal mid
    Hash A B FindLookup Persistent Layout0 Call) as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite packed_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add pb i); split; [reflexivity|left; exists i; exact (conj eq_refl (conj Found eq_refl))].
  - rewrite packed_hit_zero in Run by reflexivity; cbn [bind step] in Run.
    set (ready:=setLocs start [4%nat;5%nat;6%nat;7%nat] [W 0;W 0;j;d]) in *.
    destruct (evalC packedOpen ready) as [opened|err] eqn:Opened; cbn [bind] in Run; [|discriminate].
    assert (On:opened=on) by (apply packed_open_read with (s:=ready); assumption).
    subst opened; destruct on.
    + destruct (step p (exec p fuel) (packedScratch findName pushName sb) ready) as [[signal after]|err] eqn:Branch;
        cbn [bind] in Run; [|discriminate].
      destruct (pair_level_scratch_body kind schema col table p fuel findName pushName sb ready true persistent scratch signal after dd
        WF Width C R S Hash A B Rel Derived FindLookup PushLookup Branch) as [value [Signal [Hit|Push]]].
      * subst signal; injection Run as Signal Output; subst r final.
        exists value; split; [reflexivity|right; left; exact (conj Missing (conj eq_refl Hit))].
      * subst signal; injection Run as Signal Output; subst r final.
        exists value; split; [reflexivity|right; right; right].
        destruct Push as [Value [Miss Updated]]; exact (conj Missing (conj eq_refl (conj Miss (conj Value Updated)))).
    + cbn [step bind] in Run.
      destruct (step p (exec p fuel) (packedPushCall pushName (W 0)) ready) as [[signal after]|err] eqn:Push;
        cbn [bind] in Run; [|discriminate].
      assert (MissProbe:keyedProbe (slotArray schema) (heap ready) (W 0) (fnvPair (locals ready 0) (locals ready 1)) (packKey (locals ready 0) (locals ready 1))=
        [W 0;W 0;locals ready 6;d]) by (symmetry; exact Probe).
      destruct (pair_level_push_call_persistent kind schema col table p fuel pushName ready persistent scratch d signal after dd
        WF Width C R S A B Rel MissProbe Derived PushLookup Push) as [Signal [Index Updated]].
      subst signal; rewrite packed_return in Run; rewrite Index in Run.
      injection Run as Signal Output; subst r final.
      exists (add pb (count schema (heap s) (W 0))); split; [reflexivity|right; right; left].
      exact (conj Missing (conj eq_refl (conj eq_refl Updated))).
Qed.
Print Assumptions pair_level_intern_tail.
Theorem pair_level_intern_body kind schema col table p fuel findName pushName pb sb s on persistent scratch r final dd :
  SchemaWF schema -> recordWidth schema=W 1 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema ->
  PackedColumnStore word kind schema col (W 0) (fun x=>x) fnvPair (heap s) on persistent scratch ->
  dd=pairHasParam table (heap s) (locals s 0) (locals s 1) ->
  lookup p findName=Some (exactKeyedFind (slotArray schema) 2) -> lookup p pushName=Some (completePairColumnPush schema col table) ->
  step p (exec p fuel) (pairLevelInternBody findName pushName pb sb) s=Ok (r,final) ->
  U (locals s 0)<4294967296 /\ U (locals s 1)<4294967296 /\
  exists value,r=Returned [value] /\ PairLevelInternOutcome kind schema col pb sb (locals s 0,locals s 1) dd
    (heap s) on persistent scratch value (heap final).
Proof.
  intros WF Width C R S Rel Derived Find Push Run.
  destruct (pair_level_intern_prepare p (exec p fuel) findName pushName pb sb s r final Run) as [A [B Tail]].
  split; [exact A|split; [exact B|]].
  exact (pair_level_intern_tail kind schema col table p fuel findName pushName pb sb
    (setLoc s 2 (fnvPair (locals s 0) (locals s 1))) on persistent scratch r final dd
    WF Width eq_refl A B C R S Rel Derived Find Push Tail).
Qed.
Print Assumptions pair_level_intern_body.
End AguaLArenaPairLevelInternBody.
