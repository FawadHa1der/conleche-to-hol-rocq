(** Concatenation preserves all checked clauses and visibility witnesses;
    this is the bookkeeping used when a source package adds families. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax StoredLfpDatum
  StoredContainerCoverage StoredPresentationVisibility.
Import ListNotations.
Unset Implicit Arguments.
Module StoredPresentationAppend.
Module D:=StoredLfpDatum.
Module Pn:=StoredContainerCoverage.
Module PV:=StoredPresentationVisibility.
Section Append.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Definition append:forall env cval,PV.Recorded C M H env cval->PV.Recorded C M H env cval->PV.Recorded C M H env cval.
Proof.
  intros env cval left right.
  unshelve refine({|PV.presentations:={|Pn.blocks:=
    Pn.blocks C M H cval(PV.presentations C M H env cval left)++
    Pn.blocks C M H cval(PV.presentations C M H env cval right)|}|}).
  - intros datum hi;apply in_app_iff in hi as[hi|hi];
      [exact(Pn.names_length C M H cval(PV.presentations C M H env cval left)datum hi)|
       exact(Pn.names_length C M H cval(PV.presentations C M H env cval right)datum hi)].
  - intros datum hi;apply in_app_iff in hi as[hi|hi];
      [exact(Pn.clauses C M H cval(PV.presentations C M H env cval left)datum hi)|
       exact(Pn.clauses C M H cval(PV.presentations C M H env cval right)datum hi)].
  - intros datum hi;apply in_app_iff in hi as[hi|hi];
      [exact(PV.visible C M H env cval left datum hi)|exact(PV.visible C M H env cval right datum hi)].
Defined.
End Append.
End StoredPresentationAppend.
