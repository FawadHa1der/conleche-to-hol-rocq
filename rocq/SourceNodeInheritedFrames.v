(** Full admission retains enough owner information to scope inherited
    hole arguments at the current stack. No extra ProgScoped oracle is
    needed by child admission. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockPositivity
  HoleMono NestedPosDeriv SourcePosTree SourceNodeOwners SourceNodeAdmissible SourceNodeStackSuffix SourceFrame StoredLfpDatum.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeInheritedFrames.
Import BlockPositivity NestedPositivity.
Section Frames.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variables(cval:Name->(Name->nat)->V)(env:Env)(ctx:NestCtx)(own:StoredLfpDatum.Data V)(blocks:list(StoredLfpDatum.Data V))
  (ns:list PosTree)(phi:Name->nat)(base:nat->V)(xs:list V)(root:list Expr).
Hypothesis frames:forall t,In t ns->Forall(SourceFrame.Frame(hiAt ctx(length(SourcePosTree.ancestor t))))(keyArgs(SourcePosTree.key t)).
Theorem checked:forall owner G prog sigma,
  SourceNodeAdmissible.Val C M H cval env ctx own blocks ns phi base xs root owner G prog sigma->forall i h,
  nth_error(rev prog)i=Some h->Forall(SourceFrame.Frame(hiAt ctx(length prog)))(keyArgs(holeKey h)).
Proof.
  intros owner G prog sigma accepted i h found.
  destruct(SourceNodeAdmissible.nested C M H cval env ctx own blocks ns phi base xs root owner G prog sigma accepted i h found)
    as[pos[bound[member[suffix rest]]]].
  destruct(SourceNodeStackSuffix.before NestHole prog(SourcePosTree.ancestor(SourceNodeOwners.entry ns(owner i)))i h found suffix)as[before fullsuffix].
  pose proof(frames _ (SourceNodeOwners.entry_in ns(owner i)pos bound))as framed.
  unfold SourceNodeOwners.group,grpNews in member;apply in_map_iff in member as[p[<- belongs]];cbn[holeKey keyArgs].
  apply Forall_forall;intros e inside;destruct(proj1(Forall_forall _ _)framed e inside)as[scope more];split;[|exact more].
  apply(SourceFrame.wscoped_mono e(hiAt ctx(length(SourcePosTree.ancestor(SourceNodeOwners.entry ns(owner i))))));[|exact scope].
  assert(i<length prog)by(rewrite <-length_rev;apply nth_error_Some;rewrite found;discriminate).
  unfold hiAt;lia.
Qed.
End Frames.
End SourceNodeInheritedFrames.
Print Assumptions SourceNodeInheritedFrames.checked.
