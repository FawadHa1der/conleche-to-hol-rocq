(** The actual find call provides both the logical hit/miss and the exact
    source probe result consumed by the subsequent insertion. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaRelation AguaLArenaWordFind
  AguaLArenaKeyedProbe AguaLArenaKeyedFindCall AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaWordInternCode.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaRelation AguaLArenaWordFind AguaLArenaKeyedProbe
  AguaLArenaKeyedFindCall AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaWordInternCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaWordInternFind.
Local Opaque U W keyedProbe.
Theorem word_find_call D kind schema p fuel name tier s tb r final : locals s 1=fnvWord (locals s 0) ->
  lookup p name=Some (exactKeyedFind (slotArray schema) 1) ->
  WordTier D kind schema fnvWord (heap s) tier tb -> TierLayout schema (heap s) tier ->
  step p (exec p fuel) (wordFindCall name tier) s=Ok (r,final) ->
  exists values,r=Normal /\ final=setLocs s [3%nat;4%nat;5%nat;6%nat] values /\
    values=keyedProbe (slotArray schema) (heap s) tier (fnvWord (locals s 0)) (locals s 0) /\
    WordFindResult D kind schema tier tb (locals s 0) values.
Proof.
  intros Hash Lookup Rel Layout; cbn [wordFindCall step evalArgs evalE bind]; rewrite Hash.
  destruct (invoke p (exec p fuel) name [tier;locals s 0;fnvWord (locals s 0)] s) as [[values mid]|err] eqn:Call;
    cbn [bind]; [|discriminate].
  destruct (keyed_find_invoke p name (slotArray schema) 1 fuel s tier [locals s 0] (fnvWord (locals s 0)) values mid eq_refl Lookup Call)
    as [Values [State Nonempty]].
  destruct (word_find_correct D kind schema fnvWord (locals s 0) p name fuel s tier tb values mid Lookup Rel Layout Call)
    as [Same Result].
  subst mid; intro Run; injection Run as Signal Output; subst r final.
  exists values; exact (conj eq_refl (conj eq_refl (conj Values Result))).
Qed.
Print Assumptions word_find_call.
End AguaLArenaWordInternFind.
