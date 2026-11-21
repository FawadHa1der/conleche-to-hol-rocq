(** The four actual shared literal intern outcomes keep persistent-first lookup,
    scratch-open mode and the exact logical table insertion explicit. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaSchemas.
Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaSchemas.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLiteralInternOutcome.
Definition LiteralInternOutcome pb sb key dd m on persistent scratch value mf :=
  (exists i,value=add pb i /\ find literalRawEq persistent key=Some (decode (makeHandle(constructorSchema CLit) (W 0) i)) /\ mf=m) \/
  (find literalRawEq persistent key=None /\ on=true /\ exists i,value=add sb i /\
    find literalRawEq scratch key=Some (decode (makeHandle(constructorSchema CLit) (W 1) i)) /\ mf=m) \/
  (find literalRawEq persistent key=None /\ on=false /\ value=add pb (count(constructorSchema CLit) m (W 0)) /\
    LiteralRawStore mf on
      (push literalRawEq persistent key dd (decode (makeHandle(constructorSchema CLit) (W 0) (count(constructorSchema CLit) m (W 0))))) scratch) \/
  (find literalRawEq persistent key=None /\ on=true /\ find literalRawEq scratch key=None /\ value=add sb (count(constructorSchema CLit) m (W 1)) /\
    LiteralRawStore mf on persistent
      (push literalRawEq scratch key dd (decode (makeHandle(constructorSchema CLit) (W 1) (count(constructorSchema CLit) m (W 1)))))).
End AguaLArenaLiteralInternOutcome.
