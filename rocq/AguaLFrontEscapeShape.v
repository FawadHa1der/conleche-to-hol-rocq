(** Every finite input escape model returns the real three-result ABI. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontHexModel AguaLFrontEscapeModel.
Import ListNotations X64Words AguaL AguaLFrontHexModel AguaLFrontEscapeModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontEscapeShape.
Local Opaque word byte U W add sub eqb frontHex4Model escapeSurModel.
Theorem escape_one_shape m ending index : exists ok cp next,escapeOneModel m ending index=[ok;cp;next].
Proof.
  unfold escapeOneModel.
  repeat first[
    match goal with |- context[if ?test then _ else _] => destruct test end |
    match goal with |- context[frontHex4Model ?m ?e ?i] => destruct(frontHex4Model m e i) end |
    match goal with |- context[escapeSurModel ?m ?e ?i ?v] => destruct(escapeSurModel m e i v) end ];
    repeat eexists;reflexivity.
Qed.
End AguaLFrontEscapeShape.
