(** Declared-universe support of the actual installed former values.
    Syntax support alone does not imply this equation for an arbitrary
    valuation. Installers establish it, and extensions preserve it. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics StoredLfpDatum SourceModelExtension.
Import ListNotations.
Unset Implicit Arguments.
Module StoredFormerLevels.
Section Support.
Context{V:Type}{ST:SetTheory V}.
Definition Holds(env:Env)(cval:Name->(Name->nat)->V)(datum:StoredLfpDatum.Data V):Prop:=
  forall m,m<StoredLfpDatum.members datum->exists cv caps,
    Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps) /\
    forall psi,cval(StoredLfpDatum.member datum m)(Level_substFn psi(cv_lparams cv)(map LParam(cv_lparams cv)))=
      cval(StoredLfpDatum.member datum m)psi.
Theorem named:forall env cval datum,Holds env cval datum->forall m cv caps,
  m<StoredLfpDatum.members datum->Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps)->
  forall psi,cval(StoredLfpDatum.member datum m)(Level_substFn psi(cv_lparams cv)(map LParam(cv_lparams cv)))=
    cval(StoredLfpDatum.member datum m)psi.
Proof.
  intros env cval datum held m cv caps hm found psi.
  destruct(held m hm)as[cv'[caps'[lookup identity]]];rewrite found in lookup;inversion lookup;subst;apply identity.
Qed.
Theorem extension:forall env cval next nextval datum,
  SourceModelExtension.Holds env cval next nextval->Holds env cval datum->Holds next nextval datum.
Proof.
  intros env cval next nextval datum growth held m hm.
  destruct(held m hm)as[cv[caps[found identity]]];exists cv,caps;split.
  - exact(SourceModelExtension.lookup _ _ _ _ growth _ _ found).
  - intro psi;rewrite!(SourceModelExtension.leaf _ _ _ _ growth _ _ found);apply identity.
Qed.
Definition Coverage env cval(blocks:list(StoredLfpDatum.Data V)):=forall datum,In datum blocks->Holds env cval datum.
Theorem coverage_extension:forall env cval next nextval blocks,
  SourceModelExtension.Holds env cval next nextval->Coverage env cval blocks->Coverage next nextval blocks.
Proof. intros env cval next nextval blocks growth held datum hi;eapply extension;[exact growth|exact(held datum hi)]. Qed.
Theorem coverage_append:forall env cval xs ys,Coverage env cval xs->Coverage env cval ys->Coverage env cval(xs++ys).
Proof. intros env cval xs ys hx hy datum hi;apply in_app_or in hi as[hi|hi];[exact(hx datum hi)|exact(hy datum hi)]. Qed.
End Support.
End StoredFormerLevels.
Print Assumptions StoredFormerLevels.extension.
