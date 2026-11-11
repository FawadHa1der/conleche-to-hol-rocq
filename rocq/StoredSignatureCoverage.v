(** Typed former signatures persist alongside the recorded block list.
    This companion is constructed by installers; it does not alter the
    primitive foundation or add laws to the existing LFP clause. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  StoredLfpDatum StoredFormerSignature StoredPresentationVisibility SourceModelExtension.
Import ListNotations.
Unset Implicit Arguments.
Module StoredSignatureCoverage.
Module D:=StoredLfpDatum.
Section Coverage.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Definition Holds(blocks:list(D.Data V))(cval:Name->(Name->nat)->V):Prop:=
  forall datum,In datum blocks->StoredFormerSignature.Holds C M H datum cval.
Theorem empty:forall cval,Holds[]cval.
Proof. intros cval datum impossible;contradiction. Qed.
Theorem append:forall old added cval,Holds old cval->Holds added cval->Holds(old++added)cval.
Proof. intros old added cval before after datum hi;apply in_app_iff in hi as[hi|hi];[exact(before datum hi)|exact(after datum hi)]. Qed.
Theorem extension:forall env cval next nextval blocks,
  SourceModelExtension.Holds env cval next nextval->
  (forall datum,In datum blocks->StoredPresentationVisibility.Visible env datum)->
  Holds blocks cval->Holds blocks nextval.
Proof.
  intros env cval next nextval blocks growth visible old datum hi.
  exact(StoredFormerSignature.extension C M H env cval next nextval datum growth(proj1(visible datum hi))(old datum hi)).
Qed.
End Coverage.
End StoredSignatureCoverage.
Print Assumptions StoredSignatureCoverage.extension.
