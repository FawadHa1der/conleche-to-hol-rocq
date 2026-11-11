(** The actual find call provides both the logical hit/miss and the exact
    source probe result consumed by the subsequent insertion. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaRelation AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPackKey
  AguaLArenaKeyedProbe AguaLArenaKeyedFindCall AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaPackedInternCode.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaRelation AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPackKey AguaLArenaKeyedProbe
  AguaLArenaKeyedFindCall AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaPackedInternCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPackedInternFind.
Local Opaque U W keyedProbe.
Theorem packed_find_call D kind schema p fuel name tier s tb r final : locals s 2=fnvPair (locals s 0) (locals s 1) ->
  U (locals s 0)<4294967296 -> U (locals s 1)<4294967296 ->
  lookup p name=Some (exactKeyedFind (slotArray schema) 2) ->
  PairTier D kind schema (packedFieldLow schema) (packedFieldHigh schema) fnvPair (heap s) tier tb -> TierLayout schema (heap s) tier ->
  step p (exec p fuel) (packedFindCall name tier) s=Ok (r,final) ->
  exists values,r=Normal /\ final=setLocs s [4%nat;5%nat;6%nat;7%nat] values /\
    values=keyedProbe (slotArray schema) (heap s) tier (fnvPair (locals s 0) (locals s 1)) (packKey (locals s 0) (locals s 1)) /\
    PairFindResult D kind schema tier tb (locals s 0,locals s 1) values.
Proof.
  intros Hash A B Lookup Rel Layout; cbn [packedFindCall step evalArgs evalE bind]; rewrite Hash.
  destruct (invoke p (exec p fuel) name [tier;locals s 0;locals s 1;fnvPair (locals s 0) (locals s 1)] s) as [[values mid]|err] eqn:Call;
    cbn [bind]; [|discriminate].
  destruct (keyed_find_invoke p name (slotArray schema) 2 fuel s tier [locals s 0;locals s 1] (fnvPair (locals s 0) (locals s 1)) values mid eq_refl Lookup Call)
    as [Values [State Nonempty]].
  destruct (pair_find_correct D kind schema (packedFieldLow schema) (packedFieldHigh schema) fnvPair (locals s 0) (locals s 1) p name fuel s tier tb values mid A B Lookup Rel Layout Call)
    as [Same Result].
  subst mid; intro Run; injection Run as Signal Output; subst r final.
  exists values; exact (conj eq_refl (conj eq_refl (conj Values Result))).
Qed.
Print Assumptions packed_find_call.
End AguaLArenaPackedInternFind.
