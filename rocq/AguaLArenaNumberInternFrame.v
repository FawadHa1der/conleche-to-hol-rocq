(** Every successful branch of the original numeric-name intern body
    has the exact constructor footprint, including actual growth writes. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaPairFind AguaLArenaGrowHash AguaLArenaWordInternModel AguaLArenaPackedInternCode AguaLArenaPackedInternControl AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameNumberRelation AguaLArenaNumberFindCode AguaLArenaNumberPushCode AguaLArenaNumberInternCode AguaLArenaNumberInternFind AguaLArenaNumberProbeDenotation AguaLArenaNameStores AguaLArenaNameStorePost AguaLArenaNumberPushCallFrame AguaLArenaProtectedObservations AguaLArenaProtectedMemory AguaLArenaNumberScratchFrame.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaPairFind AguaLArenaGrowHash AguaLArenaWordInternModel AguaLArenaPackedInternCode AguaLArenaPackedInternControl AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameNumberRelation AguaLArenaNumberFindCode AguaLArenaNumberPushCode AguaLArenaNumberInternCode AguaLArenaNumberInternFind AguaLArenaNumberProbeDenotation AguaLArenaNameStores AguaLArenaNameStorePost AguaLArenaNumberPushCallFrame AguaLArenaProtectedObservations AguaLArenaProtectedMemory AguaLArenaNumberScratchFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNumberInternFrame.
Local Opaque U W nameNumberProbe fnvPair.
Theorem number_intern_frame graph parent p fuel findName pushName pb sb s on r final :
  NameStores graph (heap s) -> NameDenotes graph (locals s 0) parent ->
  WordBases (constructorSchema CNum) pb sb ->
  nameScratchOpen graph=on ->
  lookup p findName=Some exactNumberFind -> lookup p pushName=Some completeNumberPush ->
  step p (exec p fuel) (numberInternBody findName pushName pb sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ ConstructorFrame CNum (heap s) (heap final).
Proof.
  intros All Parent [PB SB] Mode Find Push Run.
  pose proof All as [Obs [Anon [Str Num]]];pose proof Num as Store;rewrite Mode in Store.
  pose proof Store as [_ [Open [Persistent [Scratch [Layout0 Layout1]]]]].
  change (step p (exec p fuel) (Seq (packedFindCall findName (W 0)) (Seq (packedHit pb)
    (Seq (Ite packedOpen (packedScratch findName pushName sb) Skip) (Seq (packedPushCall pushName (W 0)) (packedReturn pb)))))
    (setLoc s 2 (fnvPair (locals s 0) (locals s 1)))=Ok (r,final)) in Run.
  set (start:=setLoc s 2 (fnvPair (locals s 0) (locals s 1))) in *.
  cbn [step] in Run.
  destruct (step p (exec p fuel) (packedFindCall findName (W 0)) start) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (number_find_call p fuel findName (W 0) start (numRows (persistentNames graph)) signal mid
    eq_refl Find Persistent Layout0 Call) as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite packed_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add pb i); split; [reflexivity|].
    apply store_frame_refl.
  - rewrite packed_hit_zero in Run by reflexivity; cbn [bind step] in Run.
    set (ready:=setLocs start [4%nat;5%nat;6%nat;7%nat] [W 0;W 0;j;d]) in *.
    destruct (evalC packedOpen ready) as [opened|err] eqn:Opened; cbn [bind] in Run; [|discriminate].
    assert (On:opened=on) by (apply packed_open_read with (s:=ready); assumption).
    subst opened; destruct on.
    + destruct (step p (exec p fuel) (packedScratch findName pushName sb) ready) as [[signal after]|err] eqn:Branch;
        cbn [bind] in Run; [|discriminate].
      destruct (number_scratch_frame graph parent p fuel findName pushName sb ready signal after
        All Parent eq_refl SB Mode Find Push Branch) as [value [Signal Post]].
      subst signal; injection Run as Signal Output; subst r final.
      exists value; exact (conj eq_refl Post).
    + cbn [step bind] in Run.
      destruct (step p (exec p fuel) (packedPushCall pushName (W 0)) ready) as [[signal after]|err] eqn:Allocated;
        cbn [bind] in Run; [|discriminate].
      assert (MissProbe:nameNumberProbe (heap ready) (W 0) (locals ready 0) (locals ready 1)=
        [W 0;W 0;locals ready 6;d]) by (symmetry; exact Probe).
      destruct (number_push_call_frame p pushName fuel ready (W 0) d signal after
      eq_refl Layout0 MissProbe Push Allocated) as [Signal Post].
      subst signal; rewrite packed_return in Run; injection Run as Signal Output; subst r final.
      exists (add pb (locals after 5)); exact (conj eq_refl Post).
Qed.
Print Assumptions number_intern_frame.
End AguaLArenaNumberInternFrame.
