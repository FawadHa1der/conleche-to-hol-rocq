(** Actual numeric-name find statements expose exact probe results and
    logical hit/miss while restoring the caller's input fields. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaPairFind AguaLArenaGrowHash AguaLArenaNameNumberRelation AguaLArenaNumberFindCode
  AguaLArenaNumberFindReady AguaLArenaNumberFindInvoke AguaLArenaNumberFindLogical AguaLArenaPackedInternCode.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaPairFind AguaLArenaGrowHash AguaLArenaNameNumberRelation AguaLArenaNumberFindCode
  AguaLArenaNumberFindReady AguaLArenaNumberFindInvoke AguaLArenaNumberFindLogical AguaLArenaPackedInternCode.
Unset Implicit Arguments.
Module AguaLArenaNumberInternFind.
Local Opaque U W fnvPair.
Theorem number_find_call p fuel name tier s tb r final :
  locals s 2=fnvPair (locals s 0) (locals s 1) -> lookup p name=Some exactNumberFind ->
  NameNumberTier (heap s) tier tb -> TierLayout (constructorSchema CNum) (heap s) tier ->
  step p (exec p fuel) (packedFindCall name tier) s=Ok (r,final) ->
  exists values,r=Normal /\ final=setLocs s [4%nat;5%nat;6%nat;7%nat] values /\
    values=nameNumberProbe (heap s) tier (locals s 0) (locals s 1) /\
    PairFindResult word NameKind (constructorSchema CNum) tier tb (locals s 0,locals s 1) values.
Proof.
  intros Hash Lookup Rel Layout; cbn [packedFindCall step evalArgs evalE bind]; rewrite Hash.
  destruct (invoke p (exec p fuel) name [tier;locals s 0;locals s 1;fnvPair (locals s 0) (locals s 1)] s)
    as [[values mid]|err] eqn:Call; cbn [bind]; [|discriminate].
  destruct (number_find_invoke p name fuel s tier (locals s 0) (locals s 1)
    (fnvPair (locals s 0) (locals s 1)) values mid Lookup Call) as [Values [State Nonempty]].
  destruct (number_find_correct p name fuel s tier tb (locals s 0) (locals s 1) values mid Lookup Rel Layout Call)
    as [Same Result].
  subst mid; intro Run; injection Run as Signal Output; subst r final.
  exists values; exact (conj eq_refl (conj eq_refl (conj Values Result))).
Qed.
Print Assumptions number_find_call.
End AguaLArenaNumberInternFind.
