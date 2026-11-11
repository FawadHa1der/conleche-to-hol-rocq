(** Actual owner metadata scopes each stack-hole key before that hole.
    Full admission therefore constructs the complete safe call image map,
    including repeated holes and cached nodes with dropped ancestors. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockPositivity
  FlatPosMono NestedPosDeriv SourcePosTree StoredLfpDatum SourceNodeOwners SourceNodeAdmissible
  SourceNodeStackSuffix SourceFrame SourceFramedReading SourceCallImages CallSubstitutionSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module SourceAdmittedCallImages.
Import BlockPositivity NestedPositivity FlatPositivityMono.
Section Scope.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variables(cval:Name->(Name->nat)->V)(env:Env)(ctx:NestCtx)(own:StoredLfpDatum.Data V)(blocks:list(StoredLfpDatum.Data V))
  (ns:list PosTree)(phi:Name->nat)(base:nat->V)(xs:list V)(root:list Expr).
Hypothesis frames:forall t,In t ns->Forall(SourceFrame.Frame(hiAt ctx(length(SourcePosTree.ancestor t))))(keyArgs(SourcePosTree.key t)).
Local Abbreviation Val:=(SourceNodeAdmissible.Val C M H cval env ctx own blocks ns phi base xs root).
Theorem progressive:forall owner G prog sigma,Val owner G prog sigma->SourceCallImages.Progressive ctx prog.
Proof.
  intros owner G prog sigma accepted i h found.
  destruct(SourceNodeAdmissible.nested C M H cval env ctx own blocks ns phi base xs root owner G prog sigma accepted i h found)
    as[pos[bound[member[suffix rest]]]].
  destruct(SourceNodeStackSuffix.before NestHole prog(SourcePosTree.ancestor(SourceNodeOwners.entry ns(owner i)))i h found suffix)as[before fullsuffix].
  pose proof(frames _ (SourceNodeOwners.entry_in ns(owner i)pos bound))as framed.
  unfold SourceNodeOwners.group,grpNews in member;apply in_map_iff in member as[p[<- belongs]];cbn[holeKey keyArgs].
  apply Forall_forall;intros e inside.
  destruct(SourceFramedReading.scope _ e(proj1(Forall_forall _ _)framed e inside))as[range closed].
  split;[unfold hiAt in *;lia|exact closed].
Qed.
Theorem checked:forall owner G prog sigma,Val owner G prog sigma->
  Forall(Scoped(ctxNumParams ctx))(ctxParams ctx)->forall rp fvs i,ctxNumParams ctx<=rp->i<=length fvs->
  (forall j,j<length fvs->exists ty,nth_error fvs j=Some(EFVar(rp+j)ty))->
  forall v,v<hiAt ctx(length prog)+i->Scoped(rp+length fvs)(CallSubstitutionSyntax.callSubst ctx prog fvs v).
Proof.
  intros owner G prog sigma accepted parameters rp fvs i count fields vars.
  exact(SourceCallImages.actual ctx prog rp fvs i parameters(progressive owner G prog sigma accepted)count fields vars).
Qed.
End Scope.
End SourceAdmittedCallImages.
Print Assumptions SourceAdmittedCallImages.checked.
