(** The finder's actual matcher call preserves its input registers and heap,
    returning the proved raw-list record comparison in its sole result local. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaStringReadCode AguaLArenaLiteralReadCode AguaLArenaLiteralMatch AguaLArenaLiteralFindCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaStringReadCode AguaLArenaLiteralReadCode AguaLArenaLiteralMatch AguaLArenaLiteralFindCode.
Unset Implicit Arguments.
Module AguaLArenaLiteralFindCall.
Definition literalMatchAt s := literalMatchValue (W 0) (heap s) (locals s 0) (sub (locals s 5) (W 1))
  (locals s 10) (locals s 11) (locals s 1).
Definition literalMatchedState s := setLoc s 12 (if literalMatchAt s then W 1 else W 0).
Local Opaque U W.
Theorem literal_find_call p name eqName fuel s r final : lookup p eqName=Some exactLimbsEq ->
  lookup p name=Some (exactLiteralMatch (W 0) eqName) -> step p (exec p fuel) (literalFindCall name) s=Ok (r,final) ->
  r=Normal /\ final=literalMatchedState s.
Proof.
  intros Eq Lookup; cbn [literalFindCall step evalArgs evalE evalBin bind].
  destruct (invoke p (exec p fuel) name
    [locals s 0;sub (locals s 5) (W 1);locals s 10;locals s 11;locals s 1] s)
    as [[values mid]|error] eqn:Call; cbn [bind]; [|discriminate].
  destruct (literal_match_invoke (W 0) p name eqName fuel s (locals s 0) (sub (locals s 5) (W 1))
    (locals s 10) (locals s 11) (locals s 1) values mid Eq Lookup Call) as [Values State].
  subst values mid; intro Run; injection Run as Signal Output; subst r final; split; reflexivity.
Qed.
Print Assumptions literal_find_call.
End AguaLArenaLiteralFindCall.
