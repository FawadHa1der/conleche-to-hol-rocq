(** The full node-context induction keeps satisfaction at the actual
    ancestor valuation and closure of every hole already in that stack. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity SourceFrame
  SourceVariableBindings SourceOpenBindings NestedPosDeriv SourcePosTree SourceStackBindings SourceNodeReadback.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeContextMotive.
Import BlockInstallation BlockPositivity NestedPositivity.
Section Contexts.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ctx:NestCtx)(root:list Expr)(rhoOf:list NestHole->nat->V).
Definition Ready prog:=SourceNodeReadback.ClosedStack prog /\
  Sat cval env phi(SourceVariableBindings.ContextOf(SourceStackBindings.vars ctx root prog))(rhoOf prog).
Definition Node t:=Ready(SourcePosTree.ancestor t).
Definition Forest ts:=Forall Node(SourcePosTree.forest ts).
Definition Field prog dep e ts:=Ready prog->forall vars,length vars=dep->SourceOpenBindings.Bound vars->
  SourceVariableBindings.Known vars e->SourceFrame.Frame dep e->hiAt ctx(length prog)<=dep->
  firstn(hiAt ctx(length prog))vars=SourceStackBindings.vars ctx root prog->Forest ts.
Definition Frame prog ds ts:=Ready prog->
  SourceOpenBindings.Bound(SourceStackBindings.vars ctx root prog)->
  Forall(SourceVariableBindings.Known(SourceStackBindings.vars ctx root prog))ds->
  Forall(SourceFrame.Frame(length(SourceStackBindings.vars ctx root prog)))ds->Forest ts.
Definition Rows prog hi us ds names holes(cs:list(ConstantVal*nat))ts:=Ready prog->
  length(SourceStackBindings.vars ctx root prog)=hi->SourceOpenBindings.Bound(SourceStackBindings.vars ctx root prog)->
  (forall cv nf crest,In(cv,nf)cs->
    nestCrest names us ds holes(instantiateLevels(cv_lparams cv)us(cv_type cv))=Some crest->
    SourceFrame.Frame hi crest/\SourceVariableBindings.Known(SourceStackBindings.vars ctx root prog)crest)->Forest ts.
Definition Result j ts:=match j with
  |field prog dep kb e kind nf=>Field prog dep e ts
  |tele prog base nf j cur kinds fields res=>Field prog(base+j)cur ts
  |ctors prog hi us ds names holes cs=>Rows prog hi us ds names holes cs ts
  |frame prog us ds grp=>Frame prog ds ts
  |seed key=>Ready[]->SourceOpenBindings.Bound root->Forall(SourceVariableBindings.Known root)(keyArgs key)->Forest ts end.
Lemma append:forall ts us,Forest ts->Forest us->Forest(ts++us).
Proof. intros;unfold Forest,SourcePosTree.forest in *;rewrite flat_map_app;apply Forall_app;auto. Qed.
Lemma node:forall occ anc key grp kids,Ready anc->Forest kids->Forest[NestedPositivity.node occ anc key grp kids].
Proof. intros;unfold Forest,SourcePosTree.forest in *;cbn[flat_map SourcePosTree.nodes];rewrite app_nil_r;constructor;assumption. Qed.
End Contexts.
End SourceNodeContextMotive.
Print Assumptions SourceNodeContextMotive.node.
