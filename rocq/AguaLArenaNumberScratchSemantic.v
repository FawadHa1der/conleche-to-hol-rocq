(** Both actual scratch branches preserve recursive numeric-name meaning. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaPairFind AguaLArenaGrowHash AguaLArenaWordInternModel AguaLArenaPackedInternCode AguaLArenaPackedInternControl AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameNumberRelation AguaLArenaNumberFindCode AguaLArenaNumberPushCode AguaLArenaNumberInternCode AguaLArenaNumberInternFind AguaLArenaNumberProbeDenotation AguaLArenaNumberSemanticPost AguaLArenaNumberPushSemantic.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaPairFind AguaLArenaGrowHash AguaLArenaWordInternModel AguaLArenaPackedInternCode AguaLArenaPackedInternControl AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameNumberRelation AguaLArenaNumberFindCode AguaLArenaNumberPushCode AguaLArenaNumberInternCode AguaLArenaNumberInternFind AguaLArenaNumberProbeDenotation AguaLArenaNumberSemanticPost AguaLArenaNumberPushSemantic.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNumberScratchSemantic.
Local Opaque U W nameNumberProbe fnvPair.
Theorem number_scratch_semantic graph parent p fuel findName pushName sb s r final :
  NameObserved graph (heap s) -> NameDenotes graph (locals s 0) parent ->
  locals s 2=fnvPair (locals s 0) (locals s 1) -> sb=makeHandle (constructorSchema CNum) (W 1) (W 0) ->
  NameNumberStore (heap s) true (numRows (persistentNames graph)) (numRows (scratchNames graph)) ->
  lookup p findName=Some exactNumberFind -> lookup p pushName=Some completeNumberPush ->
  step p (exec p fuel) (packedScratch findName pushName sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ NumberPost graph parent (locals s 1) value (heap final).
Proof.
  intros Obs Parent Hash Base Store Find Push Run.
  pose proof Store as [_ [Flag [Persistent [Scratch [Layout0 Layout1]]]]].
  assert (Open:nameScratchOpen graph=true) by (rewrite <-(proj1 Obs); exact Flag).
  unfold packedScratch in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (packedFindCall findName (W 1)) s) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (number_find_call p fuel findName (W 1) s (numRows (scratchNames graph)) signal mid
    Hash Find Scratch Layout1 Call) as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite packed_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add sb i); split; [reflexivity|].
    change (NumberPost graph parent (locals s 1) (add sb i) (heap s)).
    rewrite Base,<-handle_from_base; eapply number_post_hit; [exact Obs|exact Store|].
    exact (number_probe_denotes graph (heap s) (W 1) (locals s 0) (locals s 1) parent i j d eq_refl
      Scratch Layout1 (eq_sym Probe) Open Parent).
  - rewrite packed_hit_zero in Run by reflexivity; cbn [bind] in Run.
    set (ready:=setLocs s [4%nat;5%nat;6%nat;7%nat] [W 0;W 0;j;d]) in *.
    destruct (step p (exec p fuel) (packedPushCall pushName (W 1)) ready) as [[signal after]|err] eqn:Allocated;
      cbn [bind] in Run; [|discriminate].
    assert (MissProbe:nameNumberProbe (heap ready) (W 1) (locals ready 0) (locals ready 1)=
      [W 0;W 0;locals ready 6;d]) by (symmetry; exact Probe).
    destruct (number_push_semantic graph parent p pushName fuel ready (locals ready 6) d signal after true sb
      Obs Parent Store eq_refl Base MissProbe Push Allocated) as [Signal Post].
    subst signal; rewrite packed_return in Run; injection Run as Signal Output; subst r final.
    exists (add sb (locals after 5)); exact (conj eq_refl Post).
Qed.
Print Assumptions number_scratch_semantic.
End AguaLArenaNumberScratchSemantic.
