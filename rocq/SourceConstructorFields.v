(** Constructor-field equations are independent of projection tables and
    semantic argument fitting. They can therefore be retained while the
    actual installer appends recursors and new field tables. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Semantics SpineModel SourceProjectionTypes
  SourceModelExtension SourceProjectionInvariant SourceTableModel.
Unset Implicit Arguments.
Module SourceConstructorFields.
Section Fields.
Context{V:Type}{ST:SetTheory V}.
Definition Law(env:Env)(cval:Name->(Name->nat)->V)(name:Name)(np nf:nat):Prop:=
  forall phi us xs i,length xs=np+nf->i<nf->
  field(S i)(SpineModel.apps(SourceProjectionTypes.head cval env phi name us)xs)<>pt->
  field(S i)(SpineModel.apps(SourceProjectionTypes.head cval env phi name us)xs)=nth(np+i)xs pt.
Lemma extension:forall env cval next nextval name ctor np nf,
  SourceModelExtension.Holds env cval next nextval->Env_find env name=Some(CICtor ctor np nf)->
  Law env cval name np nf->Law next nextval name np nf.
Proof.
  intros env cval next nextval name ctor np nf hg hf law phi us xs i hx hi hn.
  rewrite(SourceProjectionInvariant.head env cval next nextval hg name _ hf)in hn|-*.
  exact(law phi us xs i hx hi hn).
Qed.
Lemma same_constants:forall env next cval name np nf,
  env_consts next=env_consts env->Law env cval name np nf->Law next cval name np nf.
Proof.
  intros env next cval name np nf hc law phi us xs i hx hi hn.
  unfold SourceProjectionTypes.head in hn|-*.
  rewrite(SourceTableModel.reading cval env next hc)in hn|-*.
  exact(law phi us xs i hx hi hn).
Qed.
End Fields.
End SourceConstructorFields.
Print Assumptions SourceConstructorFields.extension.
