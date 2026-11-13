(** Complete actual max/imax intern control preserves recursive binary
    meaning through persistent hits, scratch hits and either allocation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPackKey AguaLArenaKeyedProbe AguaLArenaFindRenaming
  AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnPackedRelation AguaLArenaPairColumnPushInvoke
  AguaLArenaPackedInternCode AguaLArenaPairLevelInternCode AguaLArenaPairLevelInternPrepare
  AguaLArenaPackedInternControl AguaLArenaPackedInternFind AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction AguaLArenaLevelDenotationBounds
  AguaLArenaBinaryLevelObservation AguaLArenaBinaryProbeDenotation AguaLArenaBinarySemanticPost
  AguaLArenaBinaryPushSemantic AguaLArenaBinaryScratchSemantic AguaLArenaNameStores AguaLArenaBinaryPushCallNames AguaLArenaBinaryScratchNames.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPackKey AguaLArenaKeyedProbe AguaLArenaFindRenaming
  AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnPackedRelation AguaLArenaPairColumnPushInvoke
  AguaLArenaPackedInternCode AguaLArenaPairLevelInternCode AguaLArenaPairLevelInternPrepare
  AguaLArenaPackedInternControl AguaLArenaPackedInternFind AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction AguaLArenaLevelDenotationBounds
  AguaLArenaBinaryLevelObservation AguaLArenaBinaryProbeDenotation AguaLArenaBinarySemanticPost
  AguaLArenaBinaryPushSemantic AguaLArenaBinaryScratchSemantic AguaLArenaNameStores AguaLArenaBinaryPushCallNames AguaLArenaBinaryScratchNames.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaBinaryInternNames.
Local Opaque U W keyedProbe.
Theorem binary_intern_tail_names names imax table p fuel findName pushName pb sb s on persistent scratch r final :
  NameStores names (heap s) -> U (locals s 0)<4294967296 -> U (locals s 1)<4294967296 ->
  locals s 2=fnvPair (locals s 0) (locals s 1) ->
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x) fnvPair
    (heap s) on persistent scratch ->
  lookup p findName=Some (exactKeyedFind (slotArray (constructorSchema (binaryConstructor imax))) 2) ->
  lookup p pushName=Some (completePairColumnPush (constructorSchema (binaryConstructor imax)) (binaryColumn imax) table) ->
  step p (exec p fuel) (pairLevelInternTail findName pushName pb sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ NameStores names (heap final).
Proof.
  intros Names A B Hash Store Find Push Run.
  pose proof (proj1 Store) as [_ [Open [Persistent [Scratch [Layout0 Layout1]]]]].
  unfold pairLevelInternTail in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (packedFindCall findName (W 0)) s) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (packed_find_call word LevelKind (constructorSchema (binaryConstructor imax)) p fuel findName (W 0) s
    persistent signal mid Hash A B Find Persistent Layout0 Call) as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite packed_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add pb i); split; [reflexivity|exact Names].
  - rewrite packed_hit_zero in Run by reflexivity; cbn [bind step] in Run.
    set (ready:=setLocs s [4%nat;5%nat;6%nat;7%nat] [W 0;W 0;j;d]) in *.
    destruct (evalC packedOpen ready) as [opened|err] eqn:Opened; cbn [bind] in Run; [|discriminate].
    assert (On:opened=on) by (apply packed_open_read with (s:=ready); assumption).
    subst opened; destruct on.
    + destruct (step p (exec p fuel) (packedScratch findName pushName sb) ready) as [[signal after]|err] eqn:Branch;
        cbn [bind] in Run; [|discriminate].
      destruct (binary_scratch_names names imax table p fuel findName pushName sb ready persistent scratch signal after
        Names Hash A B Store Find Push Branch) as [value [Signal All]].
      subst signal; injection Run as Signal Output; subst r final; exists value; exact (conj eq_refl All).
    + cbn [step bind] in Run.
      destruct (step p (exec p fuel) (packedPushCall pushName (W 0)) ready) as [[signal after]|err] eqn:Allocated;
        cbn [bind] in Run; [|discriminate].
      assert (MissProbe:keyedProbe (slotArray (constructorSchema (binaryConstructor imax))) (heap ready) (W 0)
        (fnvPair (locals ready 0) (locals ready 1)) (packKey (locals ready 0) (locals ready 1))=
        [W 0;W 0;locals ready 6;d]) by (symmetry; exact Probe).
      destruct (binary_push_call_names names imax p pushName fuel table ready (W 0) d signal after
        Names ltac:(change (0<2);reflexivity) Layout0 MissProbe Push Allocated) as [Signal All].
      subst signal; rewrite packed_return in Run; injection Run as Signal Output; subst r final.
      exists (add pb (locals after 5)); exact (conj eq_refl All).
Qed.
Theorem binary_intern_body_names names imax table p fuel findName pushName pb sb s on persistent scratch r final :
  NameStores names (heap s) ->
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x) fnvPair
    (heap s) on persistent scratch ->
  lookup p findName=Some (exactKeyedFind (slotArray (constructorSchema (binaryConstructor imax))) 2) ->
  lookup p pushName=Some (completePairColumnPush (constructorSchema (binaryConstructor imax)) (binaryColumn imax) table) ->
  step p (exec p fuel) (pairLevelInternBody findName pushName pb sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ NameStores names (heap final).
Proof.
  intros Names Store Find Push Run.
  destruct (pair_level_intern_prepare p (exec p fuel) findName pushName pb sb s r final Run) as [A [B Tail]].
  exact (binary_intern_tail_names names imax table p fuel findName pushName pb sb
    (setLoc s 2 (fnvPair (locals s 0) (locals s 1))) on persistent scratch r final
    Names A B eq_refl Store Find Push Tail).
Qed.
Print Assumptions binary_intern_body_names.
End AguaLArenaBinaryInternNames.
