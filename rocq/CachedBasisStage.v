(** The cached immediate basis arm: quotient prerequisite first, then each
    duplicate-checked indexed push in dependency order. No cached query is
    needed and the incoming state is retained exactly. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax SyntaxEquality BlockInstall SourceIndex SourceBasisStage
  CachedState CachedDeclarationChecks.
Unset Implicit Arguments.
Module CachedBasisStage.
Import BlockInstallation CachedState CachedDeclarationChecks.
Definition one fe ci:CheckCM SourceIndex.Indexed:=
  bindC(lift(guard(negb(isSome(SourceIndex.find fe(ci_name ci))))Invalid DuplicateName))
    (fun _=>retC(SourceIndex.push fe ci)).
Fixpoint many fe ds:CheckCM SourceIndex.Indexed:=match ds with
  |nil=>retC fe|cons ci rest=>bindC(one fe ci)(fun next=>many next rest)end.
Definition prerequisite fe kind:=match kind with
  |BasisQuot=>match SourceIndex.find fe eqName with Some ci=>ci_eqb ci BasisSyntax.BasisSyntax.eqRaw|None=>false end
  |_=>true end.
Definition check fe kind:CheckCM SourceIndex.Indexed:=
  bindC(lift(guard(prerequisite fe kind)Unsupported MissingContainer))
    (fun _=>many fe(SourceBasisStage.declarations kind)).
Theorem one_reference:forall env ci s,one(SourceIndex.make env)ci s=
  bind(SourceBasisStage.installOne env ci)(fun out=>ret(SourceIndex.make out,s)).
Proof.
  intros;unfold one,SourceBasisStage.installOne,bindC,lift;rewrite SourceIndex.make_find.
  destruct(negb(isSome(Env_find env(ci_name ci))));cbn[guard bind ret fst snd retC];[|reflexivity].
  rewrite SourceIndex.push_make;reflexivity.
Qed.
Theorem many_reference:forall ds env s,many(SourceIndex.make env)ds s=
  bind(SourceBasisStage.installMany env ds)(fun out=>ret(SourceIndex.make out,s)).
Proof.
  induction ds as[|ci ds ih];intros env s;[reflexivity|].
  cbn[many SourceBasisStage.installMany];unfold bindC;rewrite one_reference.
  destruct(SourceBasisStage.installOne env ci)as[error|next];cbn[bind ret fst snd];[reflexivity|apply ih].
Qed.
Theorem prerequisite_reference:forall env kind,prerequisite(SourceIndex.make env)kind=SourceBasisStage.prerequisite env kind.
Proof. intros;destruct kind;try reflexivity;unfold prerequisite,SourceBasisStage.prerequisite;rewrite SourceIndex.make_find;reflexivity. Qed.
Theorem reference:forall env kind s,check(SourceIndex.make env)kind s=
  bind(SourceBasisStage.check env kind)(fun out=>ret(SourceIndex.make out,s)).
Proof.
  intros;unfold check,SourceBasisStage.check,bindC,lift;rewrite prerequisite_reference.
  destruct(SourceBasisStage.prerequisite env kind);cbn[guard bind ret fst snd];[apply many_reference|reflexivity].
Qed.
Theorem success:forall env kind s fe out,check(SourceIndex.make env)kind s=ret(fe,out)->
  out=s /\exists env',fe=SourceIndex.make env' /\SourceBasisStage.check env kind=ret env'.
Proof.
  intros env kind s fe out hr;rewrite reference in hr;destruct(SourceBasisStage.check env kind)as[error|env']eqn:hc;
    [discriminate|inversion hr;subst;split;[reflexivity|exists env';auto]].
Qed.
Theorem error:forall env kind s e,check(SourceIndex.make env)kind s=inl e<->SourceBasisStage.check env kind=inl e.
Proof.
  intros;rewrite reference;destruct(SourceBasisStage.check env kind)as[err|out];cbn[bind];split;intro h;try discriminate;inversion h;reflexivity.
Qed.
End CachedBasisStage.
Print Assumptions CachedBasisStage.reference.
Print Assumptions CachedBasisStage.error.
