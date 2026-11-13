(** Every member of an executed outside frame is outside the new mutual
    block. The accepted environment's separation property is applied to
    the actual head declaration and its checked mutual-member list. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BlockInstall BlockPositivity NestedPosDeriv SourcePosTree SourceNodeRuns SourceNodeOwners
  StoredContainerCoverage.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeExternalNames.
Import BlockInstallation BlockPositivity NestedPositivity.
Lemma name_in:forall names n,Name_mem n names=true->In n names.
Proof.
  induction names as[|a names ih];intros n found;[discriminate|].
  cbn[Name_mem]in found;apply orb_true_iff in found as[equal|found].
  - apply Name_eqb_eq in equal;subst n;left;reflexivity.
  - right;exact(ih n found).
Qed.
Section External.
Variable ctx:NestCtx.
Hypothesis separated:forall n cv caps,ctxFind ctx n=Some(CIInd cv caps)->Name_mem n(ctxNames ctx)=false->n<>quotName->
  Forall(fun c=>Name_mem c(ctxNames ctx)=false)(caps_all caps).
Theorem frame:forall ops env prog us ds grp ts,PosD ops env ctx(NestedPositivity.frame prog us ds grp)ts->
  Forall(fun p=>Name_mem(fst p)(ctxNames ctx)=false)grp.
Proof.
  intros ops env prog us ds grp ts run;inversion run;subst.
  match goal with h:exists cs,nestContainer ctx _=Some _|-_=>destruct h as[ctors container] end.
  destruct(StoredContainerCoverage.container_find _ _ _ _ container)as[cv[caps lookup]].
  assert(all:Forall(fun c=>Name_mem c(ctxNames ctx)=false)(caps_all caps))by(eapply separated;eassumption).
  apply Forall_forall;intros p inside;destruct grp as[|head tail];[contradiction|].
  destruct inside as[<-|inside];[assumption|].
  assert(belongs:Name_mem(fst p)(nestBlockOf ctx(fst head))=true).
  { match goal with h:forall p,In p(tl(head::tail))->_|-_=>apply h;exact inside end. }
  unfold nestBlockOf in belongs;cbn[hd]in lookup;rewrite lookup in belongs.
  apply(proj1(Forall_forall _ _)all(fst p)).
  exact(name_in _ _ belongs).
Qed.
Theorem group:forall ops env t,SourceNodeRuns.Runs ops env ctx t->forall h,
  In h(SourceNodeOwners.group ctx t)->Name_mem(keyName(holeKey h))(ctxNames ctx)=false.
Proof.
  intros ops env t run h inside;unfold SourceNodeOwners.group,grpNews in inside.
  apply in_map_iff in inside as[p[<- member]].
  exact(proj1(Forall_forall _ _)(frame _ _ _ _ _ _ _(proj1 run))p member).
Qed.
End External.
End SourceNodeExternalNames.
Print Assumptions SourceNodeExternalNames.group.
