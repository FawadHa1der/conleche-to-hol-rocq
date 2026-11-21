(** Actual shared literal find statements expose exact probe results and
    logical hit/miss while restoring the caller's input fields. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaPairFind AguaLArenaGrowHash AguaLArenaLiteralReadCode AguaLArenaStringReadCode AguaLArenaPoolReadback AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaLiteralFindCode
  AguaLArenaLiteralKindFindReady AguaLArenaLiteralKindFindInvoke AguaLArenaLiteralKindFindLogical AguaLArenaLiteralRawFindLogical AguaLArenaUniverseListInternCode.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaPairFind AguaLArenaGrowHash AguaLArenaLiteralReadCode AguaLArenaStringReadCode AguaLArenaPoolReadback AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaLiteralFindCode
  AguaLArenaLiteralKindFindReady AguaLArenaLiteralKindFindInvoke AguaLArenaLiteralKindFindLogical AguaLArenaLiteralRawFindLogical AguaLArenaUniverseListInternCode.
Unset Implicit Arguments.
Module AguaLArenaLiteralInternFind.
Local Opaque U W fnvPair.
Theorem literal_intern_find_call kind p fuel name matchName eqName tier s tb r final :
  locals s 2=literalRawHash (kind,poolWords (heap s) (locals s 0) (locals s 1)) -> lookup p eqName=Some exactLimbsEq -> lookup p matchName=Some (exactLiteralMatch kind eqName) ->
  lookup p name=Some (exactLiteralFind matchName) ->
  LiteralRawTier (heap s) tier tb -> TierLayout (constructorSchema CLit) (heap s) tier ->
  step p (exec p fuel) (universeListFindCall name tier) s=Ok (r,final) ->
  exists values,r=Normal /\ final=setLocs s [4%nat;5%nat;6%nat;7%nat] values /\
    values=literalRawProbe kind (heap s) tier (locals s 0) (locals s 1) /\
    LiteralRawFindResult tier tb (kind,poolWords (heap s) (locals s 0) (locals s 1)) values.
Proof.
  intros Hash Eq Match Lookup Rel Layout; cbn [universeListFindCall step evalArgs evalE bind]; rewrite Hash.
  destruct (invoke p (exec p fuel) name [tier;locals s 0;locals s 1;literalRawHash (kind,poolWords (heap s) (locals s 0) (locals s 1))] s)
    as [[values mid]|err] eqn:Call; cbn [bind]; [|discriminate].
  destruct (literal_kind_find_invoke kind p name matchName eqName fuel s tier (locals s 0) (locals s 1)
    (literalRawHash (kind,poolWords (heap s) (locals s 0) (locals s 1))) values mid Eq Match Lookup Call) as [Values [State Nonempty]].
  destruct (literal_kind_find_correct kind p name matchName eqName fuel s tier tb (locals s 0) (locals s 1) values mid Eq Match Lookup Rel Layout Call)
    as [Same Result].
  change(values=literalRawProbe kind(heap s)tier(locals s 0)(locals s 1))in Values.
  subst mid; intro Run; injection Run as Signal Output; subst r final.
  exists values; exact (conj eq_refl (conj eq_refl (conj Values Result))).
Qed.
Print Assumptions literal_intern_find_call.
End AguaLArenaLiteralInternFind.
