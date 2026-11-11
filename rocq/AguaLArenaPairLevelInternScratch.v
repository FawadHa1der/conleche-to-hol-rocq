(** Complete scratch interning branch through its real find and push calls,
    including the insertion path that may grow and rehash the table. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaRelation
  AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPackKey AguaLArenaPairContracts AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaGrowHash
  AguaLArenaPairColumnPushInvoke AguaLArenaColumnPackedRelation AguaLArenaPairColumnCode AguaLArenaPackedInternCode AguaLArenaPackedInternControl AguaLArenaPackedInternFind AguaLArenaPairLevelInternPush.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaRelation AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPackKey
  AguaLArenaPairContracts AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaPairColumnPushInvoke AguaLArenaColumnPackedRelation AguaLArenaPairColumnCode AguaLArenaPackedInternCode
  AguaLArenaPackedInternControl AguaLArenaPackedInternFind AguaLArenaPairLevelInternPush.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPairLevelInternScratch.
Local Opaque U W keyedProbe.
Theorem pair_level_scratch_body kind schema col table p fuel findName pushName sb s on persistent scratch r final dd :
  SchemaWF schema -> recordWidth schema=W 1 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema -> locals s 2=fnvPair (locals s 0) (locals s 1) ->
  U (locals s 0)<4294967296 -> U (locals s 1)<4294967296 ->
  PackedColumnStore word kind schema col (W 0) (fun x=>x) fnvPair (heap s) on persistent scratch ->
  dd=pairHasParam table (heap s) (locals s 0) (locals s 1) ->
  lookup p findName=Some (exactKeyedFind (slotArray schema) 2) -> lookup p pushName=Some (completePairColumnPush schema col table) ->
  step p (exec p fuel) (packedScratch findName pushName sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\
    ((exists i,value=add sb i /\ find pairEq scratch (locals s 0,locals s 1)=Some (decode (makeHandle schema (W 1) i)) /\ heap final=heap s) \/
    (value=add sb (count schema (heap s) (W 1)) /\ find pairEq scratch (locals s 0,locals s 1)=None /\
      PackedColumnStore word kind schema col (W 0) (fun x=>x) fnvPair (heap final) on persistent
        (push pairEq scratch (locals s 0,locals s 1) dd (decode (makeHandle schema (W 1) (count schema (heap s) (W 1))))))).
Proof.
  intros WF Width C R S Hash A B Rel Derived FindLookup PushLookup Run.
  pose proof (proj1 Rel) as [_ [_ [Persistent [Scratch [Layout0 Layout1]]]]].
  unfold packedScratch in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (packedFindCall findName (W 1)) s) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (packed_find_call word kind schema p fuel findName (W 1) s scratch signal mid
    Hash A B FindLookup Scratch Layout1 Call) as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite packed_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add sb i); split; [reflexivity|left; exists i; exact (conj eq_refl (conj Found eq_refl))].
  - rewrite packed_hit_zero in Run by reflexivity; cbn [bind] in Run.
    set (ready:=setLocs s [4%nat;5%nat;6%nat;7%nat] [W 0;W 0;j;d]) in *.
    destruct (step p (exec p fuel) (packedPushCall pushName (W 1)) ready) as [[signal after]|err] eqn:Push;
      cbn [bind] in Run; [|discriminate].
    assert (MissProbe:keyedProbe (slotArray schema) (heap ready) (W 1) (fnvPair (locals ready 0) (locals ready 1)) (packKey (locals ready 0) (locals ready 1))=
      [W 0;W 0;locals ready 6;d]) by (symmetry; exact Probe).
    destruct (pair_level_push_call_scratch kind schema col table p fuel pushName ready on persistent scratch d signal after dd
      WF Width C R S A B Rel MissProbe Derived PushLookup Push) as [Signal [Index Updated]].
    subst signal; rewrite packed_return in Run; rewrite Index in Run.
    injection Run as Signal Output; subst r final.
    exists (add sb (count schema (heap s) (W 1))); split; [reflexivity|right; exact (conj eq_refl (conj Missing Updated))].
Qed.
Print Assumptions pair_level_scratch_body.
End AguaLArenaPairLevelInternScratch.
