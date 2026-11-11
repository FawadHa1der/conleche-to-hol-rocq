(** A container call's actual key frame is admitted at its selected node.
    Fresh nodes retain the caller stack; cached nodes drop it, using the
    executed key scope to prove equality of the two parameter readings. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BlockPositivity OpenTyping HoleMono SourceFrame NestedPosDeriv SourcePosTree
  SourceNodeRuns SourceNodeOwners SourceNodeCoordinates StoredLfpDatum SourceNodeAdmissible
  SourceNodeAdmissionDrop NestedSubstitutionReading NestedContextPrefix.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCallNodeAdmission.
Import BlockInstallation BlockPositivity NestedPositivity OpenTyping.
Section Admission.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(ctx:NestCtx)(own:StoredLfpDatum.Data V)(blocks:list(StoredLfpDatum.Data V))
  (ns:list PosTree)(phi:Name->nat)(base:nat->V)(xs:list V)(root:list Expr).
Local Abbreviation Val:=(SourceNodeAdmissible.Val C M H cval env ctx own blocks ns phi base xs root).
Theorem owners:forall owner owner' G prog sigma,Val owner G prog sigma->
  (forall i,i<length prog->owner i=owner' i)->Val owner' G prog sigma.
Proof.
  intros owner owner' G prog sigma admitted same;destruct admitted as[sat agree members frames].
  constructor;try assumption;intros i h selected.
  assert(bound:i<length prog)by(rewrite <-length_rev;apply nth_error_Some;rewrite selected;discriminate).
  rewrite <-same by exact bound;exact(frames i h selected).
Qed.
Theorem drop_key:forall ops t,SourceNodeRuns.Runs ops env ctx t->SourcePosTree.ancestor t=[]->forall prog sigma,
  SourceNodeAdmissible.keyFrame C M H cval env ctx phi base prog sigma(keyArgs(SourcePosTree.key t))=
    SourceNodeAdmissible.keyFrame C M H cval env ctx phi base[](fun q=>sigma(q+length prog))(keyArgs(SourcePosTree.key t)).
Proof.
  intros ops t[deriv[member[reset scopes]]]empty prog sigma.
  unfold SourceNodeAdmissible.keyFrame,NestedSubstitutionReading.readValues;f_equal;apply map_ext_in;intros e inside.
  destruct(proj1(Forall_forall _ _)scopes e inside)as[closed[range scoped]];rewrite empty in scoped.
  pose proof(NestedContextPrefix.value cval env phi e(hiAt ctx(length prog))(hiAt ctx 0)sigma
    ltac:(unfold hiAt;lia)scoped closed)as equal.
  unfold ST in equal|-*;rewrite equal.
  replace(hiAt ctx(length prog)-hiAt ctx 0)with(length prog)by(unfold hiAt;lia);reflexivity.
Qed.
Theorem checked:forall ops par b owner G prog sigma,
  0<b->SourceNodeRuns.Runs ops env ctx(SourceNodeOwners.entry ns b)->
  SourcePosTree.occurrence(SourceNodeOwners.entry ns b)=prog->Val owner G prog sigma->
  (SourcePosTree.ancestor(SourceNodeOwners.entry ns b)=prog->prog<>[]->
    forall i,i<length prog->owner i=SourceNodeOwners.owner ns par b i)->
  SourceNodeAdmissible.Adm C M H cval env ctx own blocks ns phi base xs root par b G
    (SourceNodeAdmissible.keyFrame C M H cval env ctx phi base prog sigma(keyArgs(SourcePosTree.key(SourceNodeOwners.entry ns b)))).
Proof.
  intros ops par[|b]owner G prog sigma positive run occurrence admitted same;[lia|].
  rewrite SourceNodeCoordinates.entry_successor in run,occurrence,same|-*.
  set(t:=nth b ns SourcePosTree.defaultTree)in *.
  change(exists sigma',Val(SourceNodeOwners.owner ns par(S b))G(SourcePosTree.ancestor t)sigma' /\
    SourceNodeAdmissible.keyFrame C M H cval env ctx phi base prog sigma(keyArgs(SourcePosTree.key t))=
      SourceNodeAdmissible.keyFrame C M H cval env ctx phi base(SourcePosTree.ancestor t)sigma'(keyArgs(SourcePosTree.key t))).
  destruct(P.decide M(SourcePosTree.ancestor t=[]))as[empty|nonempty].
  - exists(fun q=>sigma(q+length prog));rewrite empty;split.
    + exact(SourceNodeAdmissionDrop.checked C M H cval env ctx own blocks ns phi base xs root owner G prog sigma admitted _).
    + exact(drop_key ops t run empty prog sigma).
  - destruct(proj1(proj2(proj2 run)))as[stack|empty];[|contradiction].
    rewrite occurrence in stack;exists sigma;rewrite stack;split;[|reflexivity].
    apply(owners owner _ G prog sigma admitted);apply same;[exact stack|intro empty;apply nonempty;rewrite stack,empty;reflexivity].
Qed.
End Admission.
End SourceCallNodeAdmission.
Print Assumptions SourceCallNodeAdmission.checked.
