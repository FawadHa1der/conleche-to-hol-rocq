(** The actual temporary recursor-signature environment has no new iota
    behavior. Old entry laws persist through model extension; every newly
    visible recursor has the source's empty rule list. This allows checking
    generated RHSs before establishing their final runtime equations. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Semantics EnvExtend BlockParts BlockInstall
  BlockPositivity BlockRecursor BlockRecCheck SourceModelExtension SourceRecursorEvidence.
Import ListNotations.
Unset Implicit Arguments.
Module BareRecursorEvidence.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Module B:=InductiveBlocks.
Lemma back:forall p entries start env name cv mi rp rules,
  Env_find(B.consBlockRecsBare p start entries env)name=Some(CIRec cv mi rp rules)->
  Env_find env name=Some(CIRec cv mi rp rules) \/rules=[].
Proof.
  intros p entries;induction entries as[|[c n]entries ih];intros start env name cv mi rp rules hf.
  - left;exact hf.
  - cbn[B.consBlockRecsBare]in hf;destruct(ih _ _ _ _ _ _ _ hf)as[hf'|hr];[|right;exact hr].
    destruct(Env_find_prepend_inv env(CIRec c(B.majorIdxAt p start)(B.rulePrefixAt p start)[])
      (CIRec cv mi rp rules)name hf')as[[he hc]|[hne ho]].
    + inversion hc;right;reflexivity.
    + left;exact ho.
Qed.
Section Evidence.
Context{V:Type}{ST:SetTheory V}.
Theorem batch:forall env cval p start entries nextval,
  SourceModelExtension.Holds env cval(B.consBlockRecsBare p start entries env)nextval->
  SourceRecursorEvidence.Holds env cval->
  SourceRecursorEvidence.Holds(B.consBlockRecsBare p start entries env)nextval.
Proof.
  intros env cval p start entries nextval hg old name cv mi rp rules hf.
  destruct(back p entries start env name cv mi rp rules hf)as[ho|hr].
  - exact(SourceRecursorEvidence.at_extension env cval _ nextval hg name cv mi rp rules(old name cv mi rp rules ho)).
  - subst rules;apply SourceRecursorEvidence.empty.
Qed.
Theorem classes:forall env cval p ms cvs classes nextval,
  SourceModelExtension.Holds env cval(classFeR p ms cvs classes env)nextval->
  SourceRecursorEvidence.Holds env cval->SourceRecursorEvidence.Holds(classFeR p ms cvs classes env)nextval.
Proof.
  intros env cval p ms cvs classes nextval hg old.
  exact(batch env cval p 0 _ nextval hg old).
Qed.
End Evidence.
End BareRecursorEvidence.
Print Assumptions BareRecursorEvidence.classes.
