(** Recover an owner suffix and its coordinate bound from upstream's
    exact drop-before-hole condition. No uniqueness of hole values or
    tree entries is needed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeStackSuffix.
Theorem before:forall A(prog anc:list A)i h,nth_error(rev prog)i=Some h->
  (exists middle,skipn(length prog-i)prog=middle++anc)->
  length anc<=i /\exists prefix,prog=prefix++anc.
Proof.
  intros A prog anc i h found[middle equal].
  assert(bound:i<length prog).
  { rewrite <-length_rev;apply nth_error_Some;rewrite found;discriminate. }
  assert(size:length middle+length anc=i).
  { pose proof(f_equal(@length A)equal)as size;rewrite length_skipn,length_app in size;lia. }
  split;[lia|exists(firstn(length prog-i)prog++middle)].
  rewrite <-app_assoc,<-equal,firstn_skipn;reflexivity.
Qed.
End SourceNodeStackSuffix.
Print Assumptions SourceNodeStackSuffix.before.
