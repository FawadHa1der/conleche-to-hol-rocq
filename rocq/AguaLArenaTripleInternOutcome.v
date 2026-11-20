(** The four actual triple outcomes retain conditional persistent lookup,
    scratch-open mode and the exact logical table insertion explicit. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaTripleInternCode AguaLArenaGrowHash AguaLArenaSchemas AguaLArenaTripleExprLayout AguaLArenaTripleAppend AguaLArenaTripleFindCode AguaLArenaTripleFindLogical AguaLArenaTriplePushCode AguaLArenaPackedInternCode AguaLArenaPackedInternControl.
Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaTripleInternCode AguaLArenaGrowHash AguaLArenaSchemas AguaLArenaTripleExprLayout AguaLArenaTripleAppend AguaLArenaTripleFindCode AguaLArenaTripleFindLogical AguaLArenaTriplePushCode AguaLArenaPackedInternCode AguaLArenaPackedInternControl.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTripleInternOutcome.
Definition tripleChoice kind(on:bool) (persistent:table (word*word*word) (handle ExprKind) word) key :=
  if eqb (if on then tripleSkip kind(fst(fst key))(snd(fst key))(snd key) else W 0) (W 0) then find tripleEq persistent key else None.
Definition TripleInternOutcome kind pb sb key dd m on persistent scratch value mf :=
  (exists i,value=add pb i /\ tripleChoice kind on persistent key=Some (decode (makeHandle (constructorSchema(tripleExprConstructor kind)) (W 0) i)) /\ mf=m) \/
  (tripleChoice kind on persistent key=None /\ on=true /\ exists i,value=add sb i /\
    find tripleEq scratch key=Some (decode (makeHandle (constructorSchema(tripleExprConstructor kind)) (W 1) i)) /\ mf=m) \/
  (tripleChoice kind on persistent key=None /\ on=false /\ value=add pb (count (constructorSchema(tripleExprConstructor kind)) m (W 0)) /\
    TripleStore kind mf on
      (push tripleEq persistent key dd (decode (makeHandle (constructorSchema(tripleExprConstructor kind)) (W 0) (count (constructorSchema(tripleExprConstructor kind)) m (W 0))))) scratch) \/
  (tripleChoice kind on persistent key=None /\ on=true /\ find tripleEq scratch key=None /\ value=add sb (count (constructorSchema(tripleExprConstructor kind)) m (W 1)) /\
    TripleStore kind mf on persistent
      (push tripleEq scratch key dd (decode (makeHandle (constructorSchema(tripleExprConstructor kind)) (W 1) (count (constructorSchema(tripleExprConstructor kind)) m (W 1)))))).
End AguaLArenaTripleInternOutcome.
