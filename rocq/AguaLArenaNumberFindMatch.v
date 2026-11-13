(** Successful evaluation of the actual numeric-name comparison is exactly
    the full-width record match. Every necessary checked load must succeed. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaNameNumberRelation AguaLArenaNumberFindCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaNameNumberRelation AguaLArenaNumberFindCode.
Unset Implicit Arguments.
Module AguaLArenaNumberFindMatch.
Local Opaque U W.
Theorem number_find_match s b : evalC numberFindMatch s=Ok b ->
  b=nameNumberMatch (heap s) (locals s 0) (locals s 10) (locals s 11) (sub (locals s 5) (W 1)).
Proof.
  unfold numberFindMatch; cbn [evalC evalE evalCmp evalBin bind]; fold mul sub add.
  unfold ld64,checked.
  destruct (getZ (words (heap s) (tierA 37 (locals s 0))) (U (mul (sub (locals s 5) (W 1)) (W 2))))
    as [pre|] eqn:Low; cbn [bind]; [|discriminate].
  destruct (eqb pre (locals s 10)) eqn:First; cbn [bind].
  - destruct (getZ (words (heap s) (tierA 37 (locals s 0))) (U (add (mul (sub (locals s 5) (W 1)) (W 2)) (W 1))))
      as [num|] eqn:High; cbn [bind]; [|discriminate].
    intro E; injection E as E; subst b.
    unfold nameNumberMatch,field,address,readWord,getD; cbn [constructorSchema recordArray recordWidth].
    rewrite add_zero,Low,High,First; reflexivity.
  - intro E; injection E as E; subst b.
    unfold nameNumberMatch,field,address,readWord,getD; cbn [constructorSchema recordArray recordWidth].
    rewrite add_zero,Low,First; reflexivity.
Qed.
Print Assumptions number_find_match.
End AguaLArenaNumberFindMatch.
