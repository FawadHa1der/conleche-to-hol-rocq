(** The source operation-recognition test supplies the nonempty dependency
    fact needed by the positive physical ground-vector branch. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax CoreNative NatOperationChecks.
Import ListNotations CoreNative.
Unset Implicit Arguments.
Module SourceNatDepsRecognition.
Local Opaque Syntax.Name_eqb.
Theorem nonempty name:
 (Syntax.Name_mem name natDivModNames||Syntax.Name_mem name natOpNames)=true->
 NatOperationChecks.natOpDeps name<>[].
Proof.
 intro Recognized;unfold natDivModNames,natOpNames in Recognized;cbn[Syntax.Name_mem]in Recognized.
 unfold NatOperationChecks.natOpDeps.
 repeat match goal with
 | |- (if ?test then _ else _)<>[]=>
   let Compared:=fresh "Compared" in
   destruct test eqn:Compared;[discriminate|try rewrite Compared in Recognized;cbn[orb]in Recognized]
 end.
 discriminate.
Qed.
End SourceNatDepsRecognition.
Print Assumptions SourceNatDepsRecognition.nonempty.
