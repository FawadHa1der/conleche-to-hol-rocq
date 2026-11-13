(** Both actual scratch branches preserve recursive string-name meaning. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaPairFind AguaLArenaGrowHash AguaLArenaWordInternModel AguaLArenaStringInternCode AguaLArenaStringInternControl AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaStringReadCode AguaLArenaNamePoolBytes AguaLArenaNameStringHash AguaLArenaNameStringRelation AguaLArenaStringFindCode AguaLArenaStringPushCode AguaLArenaStringInternCode AguaLArenaStringInternFind AguaLArenaStringProbeDenotation AguaLArenaStringSemanticPost AguaLArenaStringPushSemantic.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaPairFind AguaLArenaGrowHash AguaLArenaWordInternModel AguaLArenaStringInternCode AguaLArenaStringInternControl AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaStringReadCode AguaLArenaNamePoolBytes AguaLArenaNameStringHash AguaLArenaNameStringRelation AguaLArenaStringFindCode AguaLArenaStringPushCode AguaLArenaStringInternCode AguaLArenaStringInternFind AguaLArenaStringProbeDenotation AguaLArenaStringSemanticPost AguaLArenaStringPushSemantic.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaStringScratchSemantic.
Local Opaque U W nameStringProbe fnvPair.
Theorem string_scratch_semantic graph parent p fuel findName matchName eqName pushName sb s r final :
  NameObserved graph (heap s) -> NameDenotes graph (locals s 0) parent ->
  locals s 3=nameStringHash (locals s 0) (namePoolBytes (heap s) (locals s 1) (locals s 2)) -> sb=makeHandle (constructorSchema CStr) (W 1) (W 0) ->
  NameStringStore (heap s) true (strRows (persistentNames graph)) (strRows (scratchNames graph)) ->
  lookup p eqName=Some exactLimbsEq -> lookup p matchName=Some (exactNameStringMatch eqName) ->
  lookup p findName=Some (exactStringFind matchName) -> lookup p pushName=Some completeStringPush ->
  step p (exec p fuel) (stringScratch findName pushName sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ StringPost graph parent (namePoolBytes (heap s) (locals s 1) (locals s 2)) value (heap final).
Proof.
  intros Obs Parent Hash Base Store Eq Match Find Push Run.
  pose proof Store as [_ [Flag [Persistent [Scratch [Layout0 Layout1]]]]].
  assert (Open:nameScratchOpen graph=true) by (rewrite <-(proj1 Obs); exact Flag).
  unfold stringScratch in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (stringFindCall findName (W 1)) s) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (string_find_call p fuel findName matchName eqName (W 1) s (strRows (scratchNames graph)) signal mid
    Hash Eq Match Find Scratch Layout1 Call) as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite string_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add sb i); split; [reflexivity|].
    change (StringPost graph parent (namePoolBytes (heap s) (locals s 1) (locals s 2)) (add sb i) (heap s)).
    rewrite Base,<-handle_from_base; eapply string_post_hit; [exact Obs|exact Store|].
    exact (string_probe_denotes graph (heap s) (W 1) (locals s 0) (locals s 1) (locals s 2) parent i j d eq_refl
      Scratch Layout1 (eq_sym Probe) Open Parent).
  - rewrite string_hit_zero in Run by reflexivity; cbn [bind] in Run.
    set (ready:=setLocs s [5%nat;6%nat;7%nat;8%nat] [W 0;W 0;j;d]) in *.
    destruct (step p (exec p fuel) (stringPushCall pushName (W 1)) ready) as [[signal after]|err] eqn:Allocated;
      cbn [bind] in Run; [|discriminate].
    assert (MissProbe:nameStringProbe (heap ready) (W 1) (locals ready 0) (locals ready 1) (locals ready 2)=
      [W 0;W 0;locals ready 7;d]) by (symmetry; exact Probe).
    destruct (string_push_semantic graph parent p pushName fuel ready (locals ready 7) d signal after true sb
      Obs Parent Store Hash eq_refl Base MissProbe Push Allocated) as [Signal Post].
    subst signal; rewrite string_return in Run; injection Run as Signal Output; subst r final.
    exists (add sb (locals after 6)); exact (conj eq_refl Post).
Qed.
Print Assumptions string_scratch_semantic.
End AguaLArenaStringScratchSemantic.
