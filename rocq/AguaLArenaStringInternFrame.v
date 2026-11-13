(** The complete actual string-name path has the constructor write footprint,
    including real pool hashing and optional fingerprint-table growth. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaPairFind AguaLArenaGrowHash AguaLArenaWordInternModel AguaLArenaStringInternCode AguaLArenaStringInternControl AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaStringReadCode AguaLArenaNamePoolBytes AguaLArenaNameStringHash AguaLArenaNameStringRelation AguaLArenaStringFindCode AguaLArenaStringPushCode AguaLArenaStringInternCode AguaLArenaStringInternFind AguaLArenaStringProbeDenotation AguaLArenaNameStores AguaLArenaNameStorePost AguaLArenaStringPushCallFrame AguaLArenaProtectedObservations AguaLArenaProtectedMemory AguaLArenaStringScratchFrame.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaPairFind AguaLArenaGrowHash AguaLArenaWordInternModel AguaLArenaStringInternCode AguaLArenaStringInternControl AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaStringReadCode AguaLArenaNamePoolBytes AguaLArenaNameStringHash AguaLArenaNameStringRelation AguaLArenaStringFindCode AguaLArenaStringPushCode AguaLArenaStringInternCode AguaLArenaStringInternFind AguaLArenaStringProbeDenotation AguaLArenaNameStores AguaLArenaNameStorePost AguaLArenaStringPushCallFrame AguaLArenaProtectedObservations AguaLArenaProtectedMemory AguaLArenaStringScratchFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaStringInternFrame.
Local Opaque U W nameStringProbe fnvPair.
Theorem string_intern_tail_frame graph parent p fuel findName matchName eqName pushName pb sb s on r final :
  NameStores graph (heap s) -> NameDenotes graph (locals s 0) parent ->
  WordBases (constructorSchema CStr) pb sb ->
  nameScratchOpen graph=on ->
  locals s 3=nameStringHash (locals s 0) (namePoolBytes (heap s) (locals s 1) (locals s 2)) ->
  lookup p eqName=Some exactLimbsEq -> lookup p matchName=Some (exactNameStringMatch eqName) ->
  lookup p findName=Some (exactStringFind matchName) -> lookup p pushName=Some completeStringPush ->
  step p (exec p fuel) (stringInternTail findName pushName pb sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ ConstructorFrame CStr (heap s) (heap final).
Proof.
  intros All Parent [PB SB] Mode Hash Eq Match Find Push Run.
  pose proof All as [Obs [Anon [Str Num]]];pose proof Str as Store;rewrite Mode in Store.
  pose proof Store as [_ [Open [Persistent [Scratch [Layout0 Layout1]]]]].
  unfold stringInternTail in Run.
  set (start:=s) in *.
  cbn [step] in Run.
  destruct (step p (exec p fuel) (stringFindCall findName (W 0)) start) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (string_find_call p fuel findName matchName eqName (W 0) start (strRows (persistentNames graph)) signal mid
    Hash Eq Match Find Persistent Layout0 Call) as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite string_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add pb i); split; [reflexivity|].
    apply store_frame_refl.
  - rewrite string_hit_zero in Run by reflexivity; cbn [bind step] in Run.
    set (ready:=setLocs start [5%nat;6%nat;7%nat;8%nat] [W 0;W 0;j;d]) in *.
    destruct (evalC stringOpen ready) as [opened|err] eqn:Opened; cbn [bind] in Run; [|discriminate].
    assert (On:opened=on) by (apply string_open_read with (s:=ready); assumption).
    subst opened; destruct on.
    + destruct (step p (exec p fuel) (stringScratch findName pushName sb) ready) as [[signal after]|err] eqn:Branch;
        cbn [bind] in Run; [|discriminate].
      destruct (string_scratch_frame graph parent p fuel findName matchName eqName pushName sb ready signal after
        All Parent Hash SB Mode Eq Match Find Push Branch) as [value [Signal Post]].
      subst signal; injection Run as Signal Output; subst r final.
      exists value; exact (conj eq_refl Post).
    + cbn [step bind] in Run.
      destruct (step p (exec p fuel) (stringPushCall pushName (W 0)) ready) as [[signal after]|err] eqn:Allocated;
        cbn [bind] in Run; [|discriminate].
      assert (MissProbe:nameStringProbe (heap ready) (W 0) (locals ready 0) (locals ready 1) (locals ready 2)=
        [W 0;W 0;locals ready 7;d]) by (symmetry; exact Probe).
      destruct (string_push_call_frame p pushName fuel ready (W 0) d signal after
      eq_refl Layout0 MissProbe Push Allocated) as [Signal Post].
      subst signal; rewrite string_return in Run; injection Run as Signal Output; subst r final.
      exists (add pb (locals after 6)); exact (conj eq_refl Post).
Qed.
Print Assumptions string_intern_tail_frame.
End AguaLArenaStringInternFrame.
