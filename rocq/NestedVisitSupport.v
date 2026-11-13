(** Every actual positivity visit retains raw-supported key arguments
    and ancestor keys. This is a full PosD induction, including cached
    frames, mutually recursive groups, and outside-class seed nodes. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BlockInstall BlockPositivity NestedPosDeriv SourcePosTree
  SourceResolveSyntax OpenSyntaxFacts NestedStackSupport NestedGroupSupport.
Import ListNotations.
Unset Implicit Arguments.
Module NestedVisitSupport.
Import BlockInstallation BlockPositivity NestedPositivity.
Definition Node env t:=NestedStackSupport.Stack env(SourcePosTree.occurrence t)/\
  NestedStackSupport.Stack env(SourcePosTree.ancestor t)/\
  NestedStackSupport.Args env(keyArgs(SourcePosTree.key t)).
Definition Forest env ts:=Forall(Node env)(SourcePosTree.forest ts).
Lemma append:forall env ts us,Forest env ts->Forest env us->Forest env(ts++us).
Proof. intros;unfold Forest,SourcePosTree.forest in *;rewrite flat_map_app;apply Forall_app;auto. Qed.
Lemma node:forall env occ anc key grp kids,Node env(node occ anc key grp kids)->Forest env kids->
  Forest env[node occ anc key grp kids].
Proof. intros;unfold Forest,SourcePosTree.forest in *;cbn[flat_map SourcePosTree.nodes];rewrite app_nil_r;constructor;assumption. Qed.
Definition Result env j ts:=match j with
 |field prog _ _ e _ _|tele prog _ _ _ e _ _ _=>
    SourceResolveSyntax.R env e->NestedStackSupport.Stack env prog->Forest env ts
 |ctors prog hi us ds names holes cs=>
    NestedStackSupport.Stack env prog->
    (forall cv nf crest,In(cv,nf)cs->nestCrest names us ds holes(instantiateLevels(cv_lparams cv)us(cv_type cv))=Some crest->
      SourceResolveSyntax.R env crest)->Forest env ts
 |frame prog us ds grp=>NestedStackSupport.Args env ds->NestedStackSupport.Stack env prog->Forest env ts
 |seed key=>NestedStackSupport.Args env(keyArgs key)->Forest env ts end.
Section Derivation.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceResolveSyntax.R env e->SourceResolveSyntax.R env nf.
Hypothesis types:forall n ci,ctxFind ctx n=Some ci->SourceResolveSyntax.R env(cv_type(toConstantVal ci)).
Theorem derived:forall j ts,PosD ops env ctx j ts->Result env j ts.
Proof.
  intros j ts deriv;induction deriv;cbn[Result]in *.
  - intros;constructor.
  - intros support stack;pose proof(normal _ _ _ H support)as normalized.
    apply andb_true_iff in normalized as[ha hb];apply IHderiv;[|exact stack].
    apply OpenSyntaxFacts.instantiate1_resolves;[exact hb|exact ha].
  - intros;constructor.
  - intros;constructor.
  - intros support stack;assert(args:NestedStackSupport.Args env(firstn np(getAppArgs w))).
    { apply SourceResolveSyntax.first,SourceResolveSyntax.args;exact(normal _ _ _ H support). }
    apply node;[exact(conj stack(conj stack args))|exact(IHderiv args stack)].
  - intros support stack;assert(args:NestedStackSupport.Args env(firstn np(getAppArgs w))).
    { apply SourceResolveSyntax.first,SourceResolveSyntax.args;exact(normal _ _ _ H support). }
    apply node;[split;[exact stack|split;[constructor|exact args]]|apply IHderiv;[exact args|constructor]].
  - intros args stack;apply IHderiv.
    + apply Forall_app;split;[apply Forall_rev;apply NestedStackSupport.news;exact args|exact stack].
    + exact(NestedGroupSupport.crest env ctx types prog us ds grp cs H4 H7 args).
  - intros;constructor.
  - intros stack crests;apply append.
    + apply IHderiv1;[exact(crests cv nf crest(or_introl eq_refl)H0)|exact stack].
    + apply IHderiv2;[exact stack|intros cv' nf' crest' inside run;apply(crests cv' nf' crest');[right;exact inside|exact run]].
  - intros;constructor.
  - intros support stack;apply andb_true_iff in support as[ha hb];apply append.
    + exact(IHderiv1 ha stack).
    + apply IHderiv2;[apply OpenSyntaxFacts.instantiate1_resolves;[exact hb|exact ha]|exact stack].
  - intro args;apply node;[split;[constructor|split;[constructor|exact args]]|apply IHderiv;[exact args|constructor]].
Qed.
Theorem reached:forall j ts,PosD ops env ctx j ts->Result env j ts.
Proof. exact derived. Qed.
End Derivation.
End NestedVisitSupport.
Print Assumptions NestedVisitSupport.derived.
