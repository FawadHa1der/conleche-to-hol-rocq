(** A real source find call supplies both the logical result and exact probe
    result consumed by the subsequent source push call. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaRelation AguaLArenaNullaryFind
  AguaLArenaFindCode AguaLArenaFindReady AguaLArenaFindFunction AguaLArenaNullaryInternCode.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaRelation AguaLArenaNullaryFind
  AguaLArenaFindCode AguaLArenaFindReady AguaLArenaFindFunction AguaLArenaNullaryInternCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNullaryInternFind.
Local Opaque U W nullaryProbe.
Theorem nullary_find_call A D kind schema (key:A) p fuel name tier s tb r final :
  (forall a,a=key) -> locals s 0=nullaryHash ->
  lookup p name=Some (exactNullaryFind (slotArray schema)) ->
  NullaryTier A D kind schema (heap s) tier tb -> TierLayout schema (heap s) tier ->
  step p (exec p fuel) (nullaryFindCall name tier) s=Ok (r,final) ->
  exists values,r=Normal /\ final=setLocs s [2%nat;3%nat;4%nat;5%nat] values /\
    values=nullaryProbe (slotArray schema) (heap s) tier nullaryHash /\
    NullaryFindResult A D kind schema tier tb key values.
Proof.
  intros Unique Hash Lookup Rel Layout; cbn [nullaryFindCall step evalArgs evalE bind]; rewrite Hash.
  destruct (invoke p (exec p fuel) name [tier;nullaryHash] s) as [[values mid]|err] eqn:Call;
    cbn [bind]; [|discriminate].
  destruct (exact_find_invoke p name (slotArray schema) fuel s tier nullaryHash values mid Lookup Call)
    as [Values [State Nonempty]].
  destruct (nullary_find_correct A D kind schema key Unique p name fuel (heap s) tier tb s values mid
    eq_refl Lookup Rel Layout Call) as [Same Result].
  subst mid; intro Run; injection Run as Signal Output; subst r final.
  exists values; repeat split; assumption || reflexivity.
Qed.
Print Assumptions nullary_find_call.
End AguaLArenaNullaryInternFind.
