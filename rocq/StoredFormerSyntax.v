(** Exact raw former syntax and its frozen reading. N2 index-domain
    checks require this link in addition to typed application membership:
    membership of a proof-point function cannot identify its telescope. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall StoredLfpDatum SourceModelExtension.
Import ListNotations.
Unset Implicit Arguments.
Module StoredFormerSyntax.
Module D:=StoredLfpDatum.
Section Syntax.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Record Holds(env:Env)(cval:Name->(Name->nat)->V)(datum:D.Data V):Prop:={
  frozen:SourceModelExtension.Holds(D.frozenEnv datum)(D.frozenValues datum)env cval;
  levels:forall n phi psi,(forall p,phi p=psi p)->D.frozenValues datum n phi=D.frozenValues datum n psi;
  telescope:forall m,m<D.members datum->exists cv caps,
    Env_find env(D.member datum m)=Some(CIInd cv caps) /\
    looseBVarsBounded 0(cv_type cv)=true /\hasFvar(cv_type cv)=false /\
    allLevelParamsDefined(cv_lparams cv)(cv_type cv)=true /\
    BlockInstallation.constsResolve(D.frozenEnv datum)(cv_type cv)=true /\
    forall psi,exists s,
    cv_type cv=InductiveBlocks.mkPis(D.ownParams datum m psi++D.indexFields datum m psi)(ESort s) /\
    Level_eval psi s=D.level datum psi
}.
Theorem extension:forall env cval next nextval datum,
  SourceModelExtension.Holds env cval next nextval->Holds env cval datum->Holds next nextval datum.
Proof.
  intros env cval next nextval datum growth old;constructor.
  - exact(SourceModelExtension.trans _ _ _ _ _ _(frozen env cval datum old)growth).
  - exact(levels env cval datum old).
  - intros m hm;destruct(telescope env cval datum old m hm)as[cv[caps[lookup shape]]].
    exists cv,caps;split;[exact(SourceModelExtension.lookup _ _ _ _ growth _ _ lookup)|exact shape].
Qed.
Definition Coverage env cval(blocks:list(D.Data V)):=forall datum,In datum blocks->Holds env cval datum.
Theorem coverage_extension:forall env cval next nextval blocks,
  SourceModelExtension.Holds env cval next nextval->Coverage env cval blocks->Coverage next nextval blocks.
Proof. intros env cval next nextval blocks growth old datum member;exact(extension env cval next nextval datum growth(old datum member)). Qed.
Theorem coverage_append:forall env cval old added,Coverage env cval old->Coverage env cval added->Coverage env cval(old++added).
Proof. intros env cval old added before after datum member;apply in_app_iff in member as[member|member];auto. Qed.
End Syntax.
End StoredFormerSyntax.
Print Assumptions StoredFormerSyntax.extension.
