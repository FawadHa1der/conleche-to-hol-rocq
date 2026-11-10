(** Static typing invariant for installed field tables. It refers only to
    parameter values, member values, stored syntax and semantic application
    slots. Construction from accepted structure models is a separate step. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall MajorPreparation
  SpineModel SourceProjectionReading.
Unset Implicit Arguments.
Module SourceProjectionTypes.
Import BlockInstallation.
Section Types.
Context{V:Type}{ST:SetTheory V}.
Definition head(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)n us:=
  interp cval env phi(fun _=>pt)(EConst n us).
Definition Holds(env:Env)(cval:Name->(Name->nat)->V):Prop:=forall sn i entry,
  Env_findProj env sn i=Some entry->forall phi us ps major rho,
  length us=length(pe_levelParams entry)->length ps=pe_numParams entry->
  MajorPreparation.entryFireOk entry us=true->
  SpineModel.Slots(head cval env phi sn us)ps->
  IsTy(SpineModel.apps(head cval env phi sn us)ps)->
  major ∈ˢ SpineModel.apps(head cval env phi sn us)ps->
  let frame:=SourceProjectionReading.bodyFrame ps major rho in
  let body:=SourceProjectionReading.body entry us in
  WellDenoted cval env phi frame body /\ IsTy(interp cval env phi frame body) /\
  field(S i)major ∈ˢ interp cval env phi frame body.
Lemma head_rho:forall cval env phi rho n us,interp cval env phi rho(EConst n us)=head cval env phi n us.
Proof. reflexivity. Qed.
Lemma empty:forall cval,Holds Env_empty cval.
Proof. intros cval sn i entry h;discriminate. Qed.
End Types.
End SourceProjectionTypes.
Print Assumptions SourceProjectionTypes.empty.
