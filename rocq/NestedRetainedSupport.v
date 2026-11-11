(** Old-environment lookup support for full nested retained telescopes.
    Raw support, deep name absence and literal guards are kept separate:
    together they justify transfer of the original model interpretation. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BlockInstall BlockPositivity OpenTyping FlatTeleAcc
  FlatNameSupport ReadNameSupport DatumNameSupport NestedRootData NestedRawSupport MemberNameSyntax NestedMemberFree.
Import ListNotations.
Unset Implicit Arguments.
Module NestedRetainedSupport.
Import BlockInstallation BlockPositivity OpenTyping.
Definition fields ctx d:=FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d).
Definition indices ctx d:=map(readAt(hiAt ctx 0+NestedRootData.arity d))(getAppArgs(NestedRootData.result d)).
Lemma fields_free:forall fs names dep,Forall(fun e=>MemberNameSyntax.occDeep names e=false)fs->
  forall e,In e(FlatTelescopeAccessibility.readFields dep fs)->FlatNameSupport.avoids names e=true.
Proof.
  induction fs;intros names dep free e inside;[contradiction|].
  inversion free;subst;cbn[FlatTelescopeAccessibility.readFields]in inside;destruct inside as[<-|inside].
  - apply FlatNameSupport.avoids_occ with(lo:=0)(hi:=0),MemberNameSyntax.nest_zero,MemberNameSyntax.close;assumption.
  - exact(IHfs names(S dep)H2 e inside).
Qed.
Section Checked.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx).
Hypothesis normal:forall dep e nf,opWhnf ops env dep e=ret nf->constsResolve env e=true->constsResolve env nf=true.
Theorem current:forall holes d,NestedRootData.Checked ops env ctx holes d->constsResolve env(NestedRootData.crest d)=true->
  ReadNameSupport.Fields env(fields ctx d)/\ReadNameSupport.Fields env(indices ctx d).
Proof.
  intros holes d[_[_[ty[sv[trees[infer[sort[deriv rest]]]]]]]]support.
  destruct(NestedRawSupport.derived ops env ctx normal _ _ deriv support)as[domains result].
  split.
  - apply DatumNameSupport.read_resolves,forallb_forall;intros e inside;apply ReadNameSupport.raw;exact(proj1(Forall_forall _ _)domains e inside).
  - intros e inside;unfold indices in inside;apply in_map_iff in inside as[x[<- inside]].
    unfold readAt;rewrite ReadNameSupport.close.
    eapply forallb_forall;[apply FlatNameSupport.resolves_args,ReadNameSupport.raw;exact result|exact inside].
Qed.
Theorem previous:forall env0 holes d,
  (forall n,Name_mem n(ctxNames ctx)=false->resolved env n=true->resolved env0 n=true)->
  NestedRootData.Checked ops env ctx holes d->constsResolve env(NestedRootData.crest d)=true->
  Forall(fun e=>MemberNameSyntax.occDeep(ctxNames ctx)e=false)(NestedRootData.fields d)->
  MemberNameSyntax.occDeep(ctxNames ctx)(NestedRootData.result d)=false->
  (forall e,In e(fields ctx d++indices ctx d)->FlatNameSupport.literals env0 e=true)->
  ReadNameSupport.Fields env0(fields ctx d)/\ReadNameSupport.Fields env0(indices ctx d).
Proof.
  intros env0 holes d back checked support field_names result_names literals.
  destruct(current holes d checked support)as[domains result];split;intros e inside;eapply FlatNameSupport.pullback;try exact back.
  - exact(domains e inside).
  - exact(fields_free _ _ _ field_names e inside).
  - apply literals,in_app_iff;left;exact inside.
  - exact(result e inside).
  - unfold indices in inside;apply in_map_iff in inside as[x[<- inside]].
    apply FlatNameSupport.avoids_occ with(lo:=0)(hi:=0),MemberNameSyntax.nest_zero,MemberNameSyntax.close.
    exact(MemberNameSyntax.app_args _ _ result_names x inside).
  - apply literals,in_app_iff;right;exact inside.
Qed.
End Checked.
End NestedRetainedSupport.
Print Assumptions NestedRetainedSupport.previous.
