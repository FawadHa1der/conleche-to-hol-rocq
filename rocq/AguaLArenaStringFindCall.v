(** The finder's actual matcher call preserves its input registers and heap,
    returning the proved raw-string record comparison in its sole result local. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaStringReadCode AguaLArenaNameStringMatch AguaLArenaStringFindCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaStringReadCode AguaLArenaNameStringMatch AguaLArenaStringFindCode.
Unset Implicit Arguments.
Module AguaLArenaStringFindCall.
Definition stringMatchAt s := nameStringMatchValue (heap s) (locals s 0) (sub (locals s 5) (W 1))
  (locals s 10) (locals s 11) (locals s 12) (locals s 1).
Definition stringMatchedState s := setLoc s 13 (if stringMatchAt s then W 1 else W 0).
Local Opaque U W.
Theorem string_find_call p name eqName fuel s r final : lookup p eqName=Some exactLimbsEq ->
  lookup p name=Some (exactNameStringMatch eqName) -> step p (exec p fuel) (stringFindCall name) s=Ok (r,final) ->
  r=Normal /\ final=stringMatchedState s.
Proof.
  intros Eq Lookup; cbn [stringFindCall step evalArgs evalE evalBin bind].
  destruct (invoke p (exec p fuel) name
    [locals s 0;sub (locals s 5) (W 1);locals s 10;locals s 11;locals s 12;locals s 1] s)
    as [[values mid]|error] eqn:Call; cbn [bind]; [|discriminate].
  destruct (name_string_match_invoke p name eqName fuel s (locals s 0) (sub (locals s 5) (W 1))
    (locals s 10) (locals s 11) (locals s 12) (locals s 1) values mid Eq Lookup Call) as [Values State].
  subst values mid; intro Run; injection Run as Signal Output; subst r final; split; reflexivity.
Qed.
Print Assumptions string_find_call.
End AguaLArenaStringFindCall.
