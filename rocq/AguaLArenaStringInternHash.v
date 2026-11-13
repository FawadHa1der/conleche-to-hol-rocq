(** The original hash call and FNV prefix step compute the physical
    component's logical fingerprint and preserve all input fields and memory. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaStringInternCode AguaLArenaStringReadCode
  AguaLArenaLitHashFunction AguaLArenaPoolHash AguaLArenaNamePoolBytes AguaLArenaNameStringHash.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaStringInternCode AguaLArenaStringReadCode
  AguaLArenaLitHashFunction AguaLArenaPoolHash AguaLArenaNamePoolBytes AguaLArenaNameStringHash.
Unset Implicit Arguments.
Module AguaLArenaStringInternHash.
Definition stringInternHashState s := setLoc
  (setLocs s [3%nat] [poolHash (heap s) (locals s 1) (locals s 2)]) 3
  (nameStringHash (locals s 0) (namePoolBytes (heap s) (locals s 1) (locals s 2))).
Local Opaque U W.
Theorem string_intern_hash p hashName fuel s r final : lookup p hashName=Some exactLitHash ->
  step p (exec p fuel) (stringInternHash hashName) s=Ok (r,final) ->
  r=Normal /\ final=stringInternHashState s.
Proof.
  intro Lookup; cbn [stringInternHash step evalArgs evalE bind].
  destruct (invoke p (exec p fuel) hashName [locals s 1;locals s 2] s)
    as [[values mid]|err] eqn:Call; cbn [bind]; [|discriminate].
  destruct (lit_hash_invoke p hashName fuel s (locals s 1) (locals s 2) values mid Lookup Call)
    as [Values State]; subst values mid.
  cbn [step evalE bind setLocs setLoc locals Nat.eqb].
  unfold stringInternHashState; rewrite name_string_hash_slice; intro Run; injection Run as Signal Output; subst r final; split; reflexivity.
Qed.
Print Assumptions string_intern_hash.
End AguaLArenaStringInternHash.
