(** A concrete model of all sixteen installed source basis constants,
    constructed solely from the primitive foundation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Omega NatModel EqModel Quotient Syntax
  Denotes Semantics Frontend BasisSyntax EnvExtend ZeroInstall EqInstall NatInstall QuotInstall SourceScopes.
Import ListNotations.
Unset Implicit Arguments.
Module SourceBasisEnvironment.
Module B:=BasisSyntax.
Definition falseEnv:=B.falseInstalledEnv Env_empty.
Definition emptyEnv:=B.emptyInstalledEnv falseEnv.
Definition eqEnv:=B.eqInstalledEnv emptyEnv.
Definition natEnv:=B.natInstalledEnv eqEnv.
Definition env:=B.quotInstalledEnv natEnv.
Definition declarations:=[B.quotSoundRaw;B.quotIndStored;B.quotLiftStored;B.quotMkRaw;B.quotRaw;
  B.natRecRaw;B.natSuccRaw;B.natZeroRaw;B.natRaw;B.eqRecStored;B.eqReflRaw;B.eqRaw;
  B.emptyRecRaw;B.emptyRaw;B.falseRecRaw;B.falseRaw].
Lemma constants : env_consts env=declarations.
Proof. reflexivity. Qed.
Lemma tables : env_tables env=[].
Proof. reflexivity. Qed.
Lemma scoped : SourceScopes.Scoped env.
Proof.
  assert(hs:Forall SourceScopes.ConstantScoped declarations).
  { repeat(constructor;[split;[repeat split;reflexivity|intros v h;discriminate]|]);constructor. }
  intros c ci hf;destruct(@Env_find_In env c ci hf)as[hi _].
  rewrite constants in hi;exact(proj1(Forall_forall _ _)hs ci hi).
Qed.
Lemma all_reserved : forall c ci,Env_find env c=Some ci ->Name_mem c reservedBasisNames=true.
Proof.
  intros c ci hf;destruct(@Env_find_In env c ci hf)as[hi <-].
  rewrite constants in hi;unfold declarations in hi.
  repeat(destruct hi as[<-|hi];[reflexivity|]);contradiction.
Qed.
Lemma no_definition : forall c cv value hint,Env_find env c=Some(CIDefn cv value hint) ->False.
Proof.
  intros c cv value hint hf;destruct(@Env_find_In env c(CIDefn cv value hint)hf)as[hi _].
  rewrite constants in hi;unfold declarations in hi.
  repeat(destruct hi as[hi|hi];[discriminate|]);contradiction.
Qed.
Lemma recursors : forall c cv mi rp rs,Env_find env c=Some(CIRec cv mi rp rs) ->
  c=quotIndName \/c=quotLiftName \/c=natRecName \/c=eqRecName \/c=emptyRecName \/c=falseRecName.
Proof.
  intros c cv mi rp rs hf;destruct(@Env_find_In env c(CIRec cv mi rp rs)hf)as[hi he].
  rewrite constants in hi;unfold declarations in hi.
  repeat(destruct hi as[hi|hi];[try discriminate;inversion hi;subst;
    cbn[ci_name toConstantVal cv_name]in *;intuition congruence|]);contradiction.
Qed.
Section Model.
Context {V : Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Definition falseModel:EnvModel falseEnv:=@ZeroInstall.falseModel V C M H Env_empty(@EnvModel_empty V ST)eq_refl eq_refl.
Definition emptyModel:EnvModel emptyEnv:=@ZeroInstall.emptyModel V C M H falseEnv falseModel eq_refl eq_refl.
Definition eqModel:EnvModel eqEnv:=@EqInstall.recModel V C M H emptyEnv emptyModel eq_refl eq_refl eq_refl.
Definition natModel:EnvModel natEnv:=@NatInstall.recModel V C M H eqEnv eqModel eq_refl eq_refl eq_refl eq_refl.
Definition model:EnvModel env:=@QuotInstall.soundModel V C M H natEnv natModel eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl.
Lemma nat_value : forall phi,em_cval model natName phi=Ordinals.omega C M.
Proof. reflexivity. Qed.
Lemma zero_value : forall phi,em_cval model natZeroName phi=P.empty C M.
Proof. reflexivity. Qed.
Lemma succ_value : forall phi,em_cval model natSuccName phi=@NatValues.natSuccV V C M H.
Proof. reflexivity. Qed.
Lemma nat_rec_value : forall phi,em_cval model natRecName phi=@NatValues.natRecV V C M H(phi uParamName).
Proof. reflexivity. Qed.
Lemma eq_value : forall phi,em_cval model eqName phi=@EqValues.eqV V C M H(phi uParamName).
Proof. reflexivity. Qed.
Lemma refl_value : forall phi,em_cval model eqReflName phi=pt.
Proof. reflexivity. Qed.
Lemma eq_rec_value : forall phi,em_cval model eqRecName phi=@EqValues.eqRecV V C M H(phi uParamName)(phi B.u1Name).
Proof. reflexivity. Qed.
Lemma quot_mk_value : forall phi,em_cval model quotMkName phi=@Quotients.quotMkV V C M H(phi uParamName).
Proof. reflexivity. Qed.
Lemma quot_lift_value : forall phi,em_cval model quotLiftName phi=@Quotients.quotLiftV V C M H(phi uParamName)(phi vParamName).
Proof. reflexivity. Qed.
Lemma quot_ind_value : forall phi,em_cval model quotIndName phi=@Quotients.quotIndV V C M.
Proof. reflexivity. Qed.
End Model.
End SourceBasisEnvironment.
Print Assumptions SourceBasisEnvironment.model.
