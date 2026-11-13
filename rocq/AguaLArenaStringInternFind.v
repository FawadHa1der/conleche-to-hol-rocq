(** Actual string-name find statements expose exact probe results and
    logical hit/miss while restoring the caller's input fields. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaPairFind AguaLArenaGrowHash AguaLArenaStringReadCode AguaLArenaNamePoolBytes AguaLArenaNameStringHash AguaLArenaNameStringRelation AguaLArenaStringFindCode
  AguaLArenaStringFindReady AguaLArenaStringFindInvoke AguaLArenaStringFindLogical AguaLArenaStringInternCode.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaPairFind AguaLArenaGrowHash AguaLArenaStringReadCode AguaLArenaNamePoolBytes AguaLArenaNameStringHash AguaLArenaNameStringRelation AguaLArenaStringFindCode
  AguaLArenaStringFindReady AguaLArenaStringFindInvoke AguaLArenaStringFindLogical AguaLArenaStringInternCode.
Unset Implicit Arguments.
Module AguaLArenaStringInternFind.
Local Opaque U W fnvPair.
Theorem string_find_call p fuel name matchName eqName tier s tb r final :
  locals s 3=nameStringHash (locals s 0) (namePoolBytes (heap s) (locals s 1) (locals s 2)) -> lookup p eqName=Some exactLimbsEq -> lookup p matchName=Some (exactNameStringMatch eqName) ->
  lookup p name=Some (exactStringFind matchName) ->
  NameStringTier (heap s) tier tb -> TierLayout (constructorSchema CStr) (heap s) tier ->
  step p (exec p fuel) (stringFindCall name tier) s=Ok (r,final) ->
  exists values,r=Normal /\ final=setLocs s [5%nat;6%nat;7%nat;8%nat] values /\
    values=nameStringProbe (heap s) tier (locals s 0) (locals s 1) (locals s 2) /\
    StringFindResult tier tb (locals s 0,namePoolBytes (heap s) (locals s 1) (locals s 2)) values.
Proof.
  intros Hash Eq Match Lookup Rel Layout; cbn [stringFindCall step evalArgs evalE bind]; rewrite Hash.
  destruct (invoke p (exec p fuel) name [tier;locals s 0;locals s 1;locals s 2;nameStringHash (locals s 0) (namePoolBytes (heap s) (locals s 1) (locals s 2))] s)
    as [[values mid]|err] eqn:Call; cbn [bind]; [|discriminate].
  destruct (string_find_invoke p name matchName eqName fuel s tier (locals s 0) (locals s 1) (locals s 2)
    (nameStringHash (locals s 0) (namePoolBytes (heap s) (locals s 1) (locals s 2))) values mid Eq Match Lookup Call) as [Values [State Nonempty]].
  destruct (string_find_correct p name matchName eqName fuel s tier tb (locals s 0) (locals s 1) (locals s 2) values mid Eq Match Lookup Rel Layout Call)
    as [Same Result].
  rewrite string_find_probe_hash in Values.
  subst mid; intro Run; injection Run as Signal Output; subst r final.
  exists values; exact (conj eq_refl (conj eq_refl (conj Values Result))).
Qed.
Print Assumptions string_find_call.
End AguaLArenaStringInternFind.
