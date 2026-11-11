(** Every node in an actual full PosD forest has closed nested-hole
    parameters and a key scoped at its occurrence depth. Fresh, cached,
    seed and recursive group cases are all derived from source guards. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity NestedPosDeriv SourcePosTree
  GeneratedPrefixClosed SourceNodeReadback.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeScopes.
Import BlockInstallation BlockPositivity NestedPositivity.
Definition NodeScoped ctx t:=SourceNodeReadback.ClosedStack(SourcePosTree.occurrence t) /\
  Forall(fun e=>bvarBound e=0 /\fvarRange e<=hiAt ctx(length(SourcePosTree.occurrence t)))(keyArgs(SourcePosTree.key t)).
Definition ForestScoped ctx trees:=Forall(NodeScoped ctx)(SourcePosTree.forest trees).
Definition Result ctx j trees:=match j with
  |field prog _ _ _ _ _|tele prog _ _ _ _ _ _ _|ctors prog _ _ _ _ _ _=>
    SourceNodeReadback.ClosedStack prog->ForestScoped ctx trees
  |frame prog _ ds _=>SourceNodeReadback.ClosedStack prog->Forall GeneratedPrefixClosed.Closed ds->ForestScoped ctx trees
  |seed _=>ForestScoped ctx trees end.
Lemma forest_append:forall ctx ts us,ForestScoped ctx ts->ForestScoped ctx us->ForestScoped ctx(ts++us).
Proof. intros ctx ts us ht hu;unfold ForestScoped,SourcePosTree.forest;rewrite flat_map_app;apply Forall_app;auto. Qed.
Lemma group_stack:forall prog us ds hi grp,SourceNodeReadback.ClosedStack prog->Forall GeneratedPrefixClosed.Closed ds->
  SourceNodeReadback.ClosedStack(rev(grpNews us ds hi grp)++prog).
Proof.
  intros prog us ds hi grp stack args;apply Forall_app;split;[apply Forall_rev|exact stack].
  apply Forall_forall;intros h member;apply in_map_iff in member as[p[<- inside]];exact args.
Qed.
Lemma node_scoped:forall ctx occ anc key grp kids,
  SourceNodeReadback.ClosedStack occ->
  Forall(fun e=>bvarBound e=0 /\fvarRange e<=hiAt ctx(length occ))(keyArgs key)->
  ForestScoped ctx kids->ForestScoped ctx[node occ anc key grp kids].
Proof.
  intros ctx occ anc key grp kids stack args children;unfold ForestScoped,SourcePosTree.forest in *.
  cbn[flat_map SourcePosTree.nodes];rewrite app_nil_r;constructor;[exact(conj stack args)|exact children].
Qed.
Lemma closed_args:forall xs d,(forall x,In x xs->bvarBound x=0 /\fvarRange x<=d)->Forall GeneratedPrefixClosed.Closed xs.
Proof. intros xs d args;apply Forall_forall;intros x member;exact(proj1(args x member)). Qed.
Theorem derived:forall ops env ctx j trees,PosD ops env ctx j trees->Result ctx j trees.
Proof.
  intros ops env ctx j trees deriv;induction deriv;cbn[Result]in *.
  - intros;constructor.
  - exact IHderiv.
  - intros;constructor.
  - intros;constructor.
  - intro stack;apply node_scoped;[exact stack|apply Forall_forall;exact H7|].
    apply IHderiv;[exact stack|exact(closed_args _ _ H7)].
  - intro stack;apply node_scoped;[exact stack| |].
    + apply Forall_forall;intros x member;destruct(H7 x member)as[closed range];split;[exact closed|unfold hiAt in *;lia].
    + apply IHderiv;[constructor|exact(closed_args _ _ H7)].
  - intros stack args;apply IHderiv;apply group_stack;assumption.
  - intros;constructor.
  - intro stack;apply forest_append;[exact(IHderiv1 stack)|exact(IHderiv2 stack)].
  - intros;constructor.
  - intro stack;apply forest_append;[exact(IHderiv1 stack)|exact(IHderiv2 stack)].
  - apply node_scoped;[constructor|apply Forall_forall;exact H2|].
    apply IHderiv;[constructor|exact(closed_args _ _ H2)].
Qed.
End SourceNodeScopes.
Print Assumptions SourceNodeScopes.derived.
