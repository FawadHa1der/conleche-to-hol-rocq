(** The finder's actual matcher call preserves its input registers and heap,
    returning the proved raw-list record comparison in its sole result local. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaStringReadCode AguaLArenaLiteralReadCode AguaLArenaLiteralMatch AguaLArenaLiteralFindCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaStringReadCode AguaLArenaLiteralReadCode AguaLArenaLiteralMatch AguaLArenaLiteralFindCode.
Unset Implicit Arguments.
Module AguaLArenaLiteralKindFindCall.
Definition literalKindMatchAt kind s := literalMatchValue kind (heap s) (locals s 0) (sub (locals s 5) (W 1))
  (locals s 10) (locals s 11) (locals s 1).
Definition literalKindMatchedState kind s := setLoc s 12 (if literalKindMatchAt kind s then W 1 else W 0).
Local Opaque U W.
Theorem literal_kind_find_call kind p name eqName fuel s r final : lookup p eqName=Some exactLimbsEq ->
  lookup p name=Some (exactLiteralMatch kind eqName) -> step p (exec p fuel) (literalFindCall name) s=Ok (r,final) ->
  r=Normal /\ final=literalKindMatchedState kind s.
Proof.
  intros Eq Lookup; cbn [literalFindCall step evalArgs evalE evalBin bind].
  destruct (invoke p (exec p fuel) name
    [locals s 0;sub (locals s 5) (W 1);locals s 10;locals s 11;locals s 1] s)
    as [[values mid]|error] eqn:Call; cbn [bind]; [|discriminate].
  destruct (literal_match_invoke kind p name eqName fuel s (locals s 0) (sub (locals s 5) (W 1))
    (locals s 10) (locals s 11) (locals s 1) values mid Eq Lookup Call) as [Values State].
  subst values mid; intro Run; injection Run as Signal Output; subst r final; split; reflexivity.
Qed.
Print Assumptions literal_kind_find_call.
End AguaLArenaLiteralKindFindCall.
