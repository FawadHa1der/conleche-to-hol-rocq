(** Whole copy-and-copy-back composition publishes the original selected
    declaration cells; all record offsets are derived from the bounded vectors. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLPrepCopy AguaLPrepBack AguaLPrepCopyGeometry
 AguaLPrepCopyFrame AguaLPrepCopySource AguaLPrepBackSource AguaLFrontDeclPushGeometry.
Import X64Words AguaL AguaLArenaMemory AguaLPrepCopy AguaLPrepBack AguaLPrepCopyGeometry AguaLFrontDeclPushGeometry.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPrepCopyBackSource.
Definition copiedMemory m out buffer count:=prepCopyMemory(W 8)(Z.to_nat(U count))m out buffer(W 0).
Definition publishedMemory m out buffer count:=prepBackMemory(W 8)(Z.to_nat(U count))(copiedMemory m out buffer count)buffer(W 0).
Local Opaque U W add mul set64 readWord prepCopyMemory prepBackMemory.
Theorem fields m out buffer count query field:CopyWorkspace m out buffer count->AguaLPrepBackSource.BackWorkspace m count->
 U query<U count->0<=field<8->
 readWord(publishedMemory m out buffer count)(tier0 67)(declField query field)=
 readWord m(tier0 67)(declField(readWord m(tier0 200)(add out query))field).
Proof.
 intros CopyGeometry BackGeometry Query Field.
 assert(Count:Z.of_nat(Z.to_nat(U count))=U count)by(apply Z2Nat.id;pose proof(U_range count);lia).
 assert(BackAfter:AguaLPrepBackSource.BackWorkspace(copiedMemory m out buffer count)count).
 { destruct BackGeometry as[Small Room];split;[exact Small|unfold copiedMemory;rewrite AguaLPrepCopyFrame.sizes;exact Room]. }
 unfold publishedMemory,declField;rewrite <-record_origin.
 rewrite(AguaLPrepBackSource.fields(Z.to_nat(U count))(copiedMemory m out buffer count)buffer count(W 0)query field BackAfter
   ltac:(rewrite Count,(proj1 constants);lia)ltac:(rewrite Count,(proj1 constants);pose proof(U_range query);lia)Field).
 unfold copiedMemory;apply(AguaLPrepCopySource.fields(Z.to_nat(U count))m out buffer count(W 0)query field CopyGeometry).
 - rewrite Count,(proj1 constants);lia.
 - rewrite Count,(proj1 constants);pose proof(U_range query);lia.
 - exact Field.
Qed.
End AguaLPrepCopyBackSource.
Print Assumptions AguaLPrepCopyBackSource.fields.
