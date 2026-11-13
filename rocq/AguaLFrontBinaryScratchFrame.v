(** Actual packed binary level interning has the frontend table footprint. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPackKey AguaLArenaKeyedProbe AguaLArenaFindRenaming
  AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnPackedRelation AguaLArenaPairColumnPushInvoke
  AguaLArenaPackedInternCode AguaLArenaPackedInternControl AguaLArenaPackedInternFind AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction AguaLArenaLevelDenotationBounds
  AguaLArenaBinaryLevelObservation AguaLArenaBinaryProbeDenotation AguaLArenaBinarySemanticPost AguaLArenaBinaryPushSemantic AguaLArenaNameStores AguaLFrontAllTableFrame AguaLFrontBinaryPushFrame.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPackKey AguaLArenaKeyedProbe AguaLArenaFindRenaming
  AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnPackedRelation AguaLArenaPairColumnPushInvoke
  AguaLArenaPackedInternCode AguaLArenaPackedInternControl AguaLArenaPackedInternFind AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction AguaLArenaLevelDenotationBounds
  AguaLArenaBinaryLevelObservation AguaLArenaBinaryProbeDenotation AguaLArenaBinarySemanticPost AguaLArenaBinaryPushSemantic AguaLArenaNameStores AguaLFrontAllTableFrame AguaLFrontBinaryPushFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontBinaryScratchFrame.
Local Opaque U W keyedProbe.
Theorem front_binary_scratch_frame imax table p fuel findName pushName sb s persistent scratch r final :
  locals s 2=fnvPair (locals s 0) (locals s 1) ->
  U (locals s 0)<4294967296 -> U (locals s 1)<4294967296 ->
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x) fnvPair
    (heap s) true persistent scratch ->
  lookup p findName=Some (exactKeyedFind (slotArray (constructorSchema (binaryConstructor imax))) 2) ->
  lookup p pushName=Some (completePairColumnPush (constructorSchema (binaryConstructor imax)) (binaryColumn imax) table) ->
  step p (exec p fuel) (packedScratch findName pushName sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ FrontTablesFrame (heap s) (heap final).
Proof.
  intros Hash A B Store Find Push Run.
  pose proof (proj1 Store) as [_ [Flag [Persistent [Scratch [Layout0 Layout1]]]]].
  unfold packedScratch in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (packedFindCall findName (W 1)) s) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (packed_find_call word LevelKind (constructorSchema (binaryConstructor imax)) p fuel findName (W 1) s
    scratch signal mid Hash A B Find Scratch Layout1 Call) as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite packed_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add sb i); split; [reflexivity|apply front_tables_refl].
  - rewrite packed_hit_zero in Run by reflexivity; cbn [bind] in Run.
    set (ready:=setLocs s [4%nat;5%nat;6%nat;7%nat] [W 0;W 0;j;d]) in *.
    destruct (step p (exec p fuel) (packedPushCall pushName (W 1)) ready) as [[signal after]|err] eqn:Allocated;
      cbn [bind] in Run; [|discriminate].
    assert (MissProbe:keyedProbe (slotArray (constructorSchema (binaryConstructor imax))) (heap ready) (W 1)
      (fnvPair (locals ready 0) (locals ready 1)) (packKey (locals ready 0) (locals ready 1))=
      [W 0;W 0;locals ready 6;d]) by (symmetry; exact Probe).
    destruct (front_binary_push_call_frame imax p pushName fuel table ready (W 1) d signal after
      ltac:(change (1<2);reflexivity) Layout1 MissProbe Push Allocated) as [Signal All].
    subst signal; rewrite packed_return in Run; injection Run as Signal Output; subst r final.
    exists (add sb (locals after 5)); exact (conj eq_refl All).
Qed.
Print Assumptions front_binary_scratch_frame.
End AguaLFrontBinaryScratchFrame.
