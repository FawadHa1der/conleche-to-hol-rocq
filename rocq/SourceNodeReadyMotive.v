(** A source-context invariant threaded through the full node-binding
    induction. Readiness is tracked at actual ancestor stacks, including
    root resets for cached visits. Semantic instances are proved separately. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity SourceFrame SourceVariableBindings SourceOpenBindings
  NestedPosDeriv SourcePosTree SourceStackBindings.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeReadyMotive.
Import BlockInstallation BlockPositivity NestedPositivity.
Definition Node ctx root (Ready:list NestHole->Prop) t:=
  Ready(SourcePosTree.ancestor t) /\
  SourceOpenBindings.Bound(SourceStackBindings.vars ctx root(SourcePosTree.ancestor t)) /\
  Forall(SourceVariableBindings.Known(SourceStackBindings.vars ctx root(SourcePosTree.ancestor t)))(keyArgs(SourcePosTree.key t)).
Definition Forest ctx root Ready ts:=Forall(Node ctx root Ready)(SourcePosTree.forest ts).
Definition Field ctx root Ready prog dep e ts:=Ready prog->forall vars,length vars=dep->SourceOpenBindings.Bound vars->
  SourceVariableBindings.Known vars e->SourceFrame.Frame dep e->hiAt ctx(length prog)<=dep->
  firstn(hiAt ctx(length prog))vars=SourceStackBindings.vars ctx root prog->Forest ctx root Ready ts.
Definition Frame ctx root Ready prog ds ts:=Ready prog->
  SourceOpenBindings.Bound(SourceStackBindings.vars ctx root prog)->
  Forall(SourceVariableBindings.Known(SourceStackBindings.vars ctx root prog))ds->
  Forall(SourceFrame.Frame(length(SourceStackBindings.vars ctx root prog)))ds->Forest ctx root Ready ts.
Definition Rows ctx root Ready prog hi us ds names holes(cs:list(ConstantVal*nat))ts:=Ready prog->
  length(SourceStackBindings.vars ctx root prog)=hi->SourceOpenBindings.Bound(SourceStackBindings.vars ctx root prog)->
  (forall cv nf crest,In(cv,nf)cs->
    nestCrest names us ds holes(instantiateLevels(cv_lparams cv)us(cv_type cv))=Some crest->
    SourceFrame.Frame hi crest/\SourceVariableBindings.Known(SourceStackBindings.vars ctx root prog)crest)->Forest ctx root Ready ts.
Definition Result ctx root Ready j ts:=match j with
  |field prog dep kb e kind nf=>Field ctx root Ready prog dep e ts
  |tele prog base nf j cur kinds fields res=>Field ctx root Ready prog(base+j)cur ts
  |ctors prog hi us ds names holes cs=>Rows ctx root Ready prog hi us ds names holes cs ts
  |frame prog us ds grp=>Frame ctx root Ready prog ds ts
  |seed key=>Ready[]->SourceOpenBindings.Bound root->Forall(SourceVariableBindings.Known root)(keyArgs key)->Forest ctx root Ready ts end.
Lemma append:forall ctx root Ready ts us,Forest ctx root Ready ts->Forest ctx root Ready us->Forest ctx root Ready(ts++us).
Proof. intros;unfold Forest,SourcePosTree.forest in *;rewrite flat_map_app;apply Forall_app;auto. Qed.
Lemma node:forall ctx root Ready occ anc key grp kids,Node ctx root Ready(NestedPositivity.node occ anc key grp kids)->
  Forest ctx root Ready kids->Forest ctx root Ready[NestedPositivity.node occ anc key grp kids].
Proof. intros;unfold Forest,SourcePosTree.forest in *;cbn[flat_map SourcePosTree.nodes];rewrite app_nil_r;constructor;assumption. Qed.
Lemma firstn_snoc:forall A(vars:list A)n x,n<=length vars->firstn n(vars++[x])=firstn n vars.
Proof. intros;rewrite firstn_app;replace(n-length vars)with 0 by lia;cbn;apply app_nil_r. Qed.
Theorem active_prefix:forall ctx root prog active vars,
  length root=hiAt ctx 0->(active=prog\/active=[])->
  firstn(hiAt ctx(length prog))vars=SourceStackBindings.vars ctx root prog->
  firstn(hiAt ctx(length active))vars=SourceStackBindings.vars ctx root active.
Proof.
  intros ctx root prog active vars size reset prefix;destruct reset as[-> | ->];[exact prefix|].
  rewrite SourceStackBindings.empty;cbn[length];rewrite <-size.
  pose proof(f_equal(firstn(length root))prefix)as small.
  rewrite firstn_firstn,Nat.min_l in small by(rewrite size;unfold hiAt;lia).
  rewrite SourceStackBindings.root_prefix in small;exact small.
Qed.
End SourceNodeReadyMotive.
Print Assumptions SourceNodeReadyMotive.active_prefix.
