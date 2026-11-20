(** The finder's actual matcher call preserves its input registers and heap,
    returning the proved raw-list record comparison in its sole result local. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaStringReadCode AguaLArenaUniverseListMatchCode AguaLArenaUniverseListMatch AguaLArenaUniverseListFindCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaStringReadCode AguaLArenaUniverseListMatchCode AguaLArenaUniverseListMatch AguaLArenaUniverseListFindCode.
Unset Implicit Arguments.
Module AguaLArenaUniverseListFindCall.
Definition universeListMatchAt s := universeListMatchValue (heap s) (locals s 0) (sub (locals s 5) (W 1))
  (locals s 10) (locals s 11) (locals s 1).
Definition universeListMatchedState s := setLoc s 12 (if universeListMatchAt s then W 1 else W 0).
Local Opaque U W.
Theorem universe_list_find_call p name eqName fuel s r final : lookup p eqName=Some exactLimbsEq ->
  lookup p name=Some (exactUniverseListMatch eqName) -> step p (exec p fuel) (universeListFindCall name) s=Ok (r,final) ->
  r=Normal /\ final=universeListMatchedState s.
Proof.
  intros Eq Lookup; cbn [universeListFindCall step evalArgs evalE evalBin bind].
  destruct (invoke p (exec p fuel) name
    [locals s 0;sub (locals s 5) (W 1);locals s 10;locals s 11;locals s 1] s)
    as [[values mid]|error] eqn:Call; cbn [bind]; [|discriminate].
  destruct (universe_list_match_invoke p name eqName fuel s (locals s 0) (sub (locals s 5) (W 1))
    (locals s 10) (locals s 11) (locals s 1) values mid Eq Lookup Call) as [Values State].
  subst values mid; intro Run; injection Run as Signal Output; subst r final; split; reflexivity.
Qed.
Print Assumptions universe_list_find_call.
End AguaLArenaUniverseListFindCall.
