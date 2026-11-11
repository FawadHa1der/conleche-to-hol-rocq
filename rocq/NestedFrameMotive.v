(** The frame component of mutual semantic positivity induction. It
    quantifies over an actually recorded presentation of the reached
    group; its constructor clauses and syntax are persistent inputs. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Syntax Denotes Semantics
  BlockPositivity OpenTyping HoleMono FlatPosMono SourceFrame SourceVariableBindings SourceOpenBindings
  NestedSubstitutionReading NestedMonoMotive StoredLfpDatum StoredFormerSignature StoredFormerSyntax
  StoredConstructorReading StoredContainerCoverage StoredContainerGroup LevelCompare.
Import ListNotations.
Unset Implicit Arguments.
Module NestedFrameMotive.
Import BlockPositivity OpenTyping.
Section Motive.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ctx:NestCtx).
Local Abbreviation cval:=(em_cval model).
Definition Frame(prog:list NestHole)(us:list Level)(ds:list Expr)(grp:list(Name*Expr)):Prop:=
  forall datum,
  StoredLfpDatum.Clause C M H datum cval->StoredFormerSignature.Holds C M H datum cval->
  StoredFormerSyntax.Holds env cval datum->StoredConstructorReading.Holds C M H datum env->
  StoredContainerCoverage.BlockOk env ctx datum->
  StoredContainerGroup.Facts ctx datum(hiAt ctx(length prog))us ds grp->
  forall vars,length vars=hiAt ctx(length prog)->SourceOpenBindings.Bound vars->
  Forall(SourceFrame.Frame(length vars))ds->Forall(SourceVariableBindings.Known vars)ds->
  exists lps,NoDup lps/\length us=length lps/\
    (forall psi,length(StoredLfpDatum.params datum psi)=length ds)/\
    (forall m,m<StoredLfpDatum.members datum->exists cv caps,
      Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps)/\cv_lparams cv=lps)/\
    forall r,FlatPositivityMono.HoleFrame ctx prog(length vars)r->
    NestedMonoMotive.Satisfied env model phi vars r->forall rho rho',r rho rho'->forall c,c<StoredLfpDatum.members datum->
    let psi:=UniverseCompare.substFn phi lps us in
    let params:=fun rho=>HoleMonotonicity.consList(NestedSubstitutionReading.readValues cval env phi(length vars)rho ds)rho in
    Families.FamLe C M(StoredLfpDatum.indices C M H datum psi(params rho)c)
      (StoredLfpDatum.carrier C M H datum psi(params rho)c)(StoredLfpDatum.carrier C M H datum psi(params rho')c).
End Motive.
End NestedFrameMotive.
