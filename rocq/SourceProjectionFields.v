(** Persistent constructor-field computation, stated on semantic argument
    values. This invariant is independent of checker callbacks and fuel. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics MajorPreparation SpineModel SourceProjectionTypes.
Unset Implicit Arguments.
Module SourceProjectionFields.
Section Fields.
Context{V:Type}{ST:SetTheory V}.
Definition Holds(env:Env)(cval:Name->(Name->nat)->V):Prop:=forall sn i entry,
  Env_findProj env sn i=Some entry->forall phi us xs,
  length us=length(pe_levelParams entry)->length xs=pe_numParams entry+pe_numFields entry->
  i<pe_numFields entry->MajorPreparation.entryFireOk entry us=true->
  SpineModel.Slots(SourceProjectionTypes.head cval env phi(pe_ctor entry)us)xs->
  field(S i)(SpineModel.apps(SourceProjectionTypes.head cval env phi(pe_ctor entry)us)xs)<>pt->
  field(S i)(SpineModel.apps(SourceProjectionTypes.head cval env phi(pe_ctor entry)us)xs)=nth(pe_numParams entry+i)xs pt.
Lemma empty:forall cval,Holds Env_empty cval.
Proof. intros cval sn i entry hf;discriminate. Qed.
End Fields.
End SourceProjectionFields.
Print Assumptions SourceProjectionFields.empty.
