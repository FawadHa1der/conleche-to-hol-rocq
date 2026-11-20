(** Actual universe-list find statements expose exact probe results and
    logical hit/miss while restoring the caller's input fields. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaPairFind AguaLArenaGrowHash AguaLArenaUniverseListMatchCode AguaLArenaStringReadCode AguaLArenaPoolReadback AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation AguaLArenaUniverseListFindCode
  AguaLArenaUniverseListFindReady AguaLArenaUniverseListFindInvoke AguaLArenaUniverseListFindLogical AguaLArenaUniverseListInternCode.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaPairFind AguaLArenaGrowHash AguaLArenaUniverseListMatchCode AguaLArenaStringReadCode AguaLArenaPoolReadback AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation AguaLArenaUniverseListFindCode
  AguaLArenaUniverseListFindReady AguaLArenaUniverseListFindInvoke AguaLArenaUniverseListFindLogical AguaLArenaUniverseListInternCode.
Unset Implicit Arguments.
Module AguaLArenaUniverseListInternFind.
Local Opaque U W fnvPair.
Theorem universe_list_find_call p fuel name matchName eqName tier s tb r final :
  locals s 2=universeListHash (poolWords (heap s) (locals s 0) (locals s 1)) -> lookup p eqName=Some exactLimbsEq -> lookup p matchName=Some (exactUniverseListMatch eqName) ->
  lookup p name=Some (exactUniverseListFind matchName) ->
  UniverseListTier (heap s) tier tb -> TierLayout (constructorSchema CLevels) (heap s) tier ->
  step p (exec p fuel) (universeListFindCall name tier) s=Ok (r,final) ->
  exists values,r=Normal /\ final=setLocs s [4%nat;5%nat;6%nat;7%nat] values /\
    values=universeListProbe (heap s) tier (locals s 0) (locals s 1) /\
    UniverseListFindResult tier tb (poolWords (heap s) (locals s 0) (locals s 1)) values.
Proof.
  intros Hash Eq Match Lookup Rel Layout; cbn [universeListFindCall step evalArgs evalE bind]; rewrite Hash.
  destruct (invoke p (exec p fuel) name [tier;locals s 0;locals s 1;universeListHash (poolWords (heap s) (locals s 0) (locals s 1))] s)
    as [[values mid]|err] eqn:Call; cbn [bind]; [|discriminate].
  destruct (universe_list_find_invoke p name matchName eqName fuel s tier (locals s 0) (locals s 1)
    (universeListHash (poolWords (heap s) (locals s 0) (locals s 1))) values mid Eq Match Lookup Call) as [Values [State Nonempty]].
  destruct (universe_list_find_correct p name matchName eqName fuel s tier tb (locals s 0) (locals s 1) values mid Eq Match Lookup Rel Layout Call)
    as [Same Result].
  rewrite universe_list_find_probe_hash in Values.
  subst mid; intro Run; injection Run as Signal Output; subst r final.
  exists values; exact (conj eq_refl (conj eq_refl (conj Values Result))).
Qed.
Print Assumptions universe_list_find_call.
End AguaLArenaUniverseListInternFind.
