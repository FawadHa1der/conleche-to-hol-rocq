(** Actual block table insertion preserves visibility of every table's
    structure name, including tables not selected by a particular query. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockTail SourceTablePresence.
Import ListNotations BlockInstallation UniformBlockInstall.
Unset Implicit Arguments.
Module SourceTablePresenceBatch.
Theorem checked:forall p entries env out,
  checkBlockTables p entries env=ret out->SourceTablePresence.Holds env->SourceTablePresence.Holds out.
Proof.
  intros p entries;induction entries as[|[ms[ctors sorts]]rest ih];intros env out hr old.
  - inversion hr;subst out;exact old.
  - cbn[checkBlockTables]in hr;apply bind_ok in hr as[mid[ht hr]];apply(ih mid out hr).
    destruct ctors as[|[cv nf][|other cs]];try solve[inversion ht;subst mid;exact old].
    destruct sorts as[|sorts[|row rows]];try solve[inversion ht;subst mid;exact old].
    destruct(InductiveBlocks.ms_nIdx ms=?0);[eapply SourceTablePresence.checked;eassumption|inversion ht;subst mid;exact old].
Qed.
End SourceTablePresenceBatch.
Print Assumptions SourceTablePresenceBatch.checked.
