(** Constructor advertisements start complete and remain complete through
    actual ordinary and built-in basis installation. General inductive
    installation supplies the corresponding proof separately. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Semantics EnvExtend BlockInstall BasisSyntax
  SourceBasisStage SourceBasisPreservation SourceOrdinaryShape StoredContainerGrowth.
Import ListNotations.
Unset Implicit Arguments.
Module SourceContainerNames.
Module B:=BasisSyntax.
Module BS:=SourceBasisStage.
Module BP:=SourceBasisPreservation.
Lemma empty:StoredContainerGrowth.ConstructorNames Env_empty.
Proof. intros n cv caps hf;discriminate. Qed.
Theorem ordinary:forall env ci,Env_find env(ci_name ci)=None->SourceOrdinaryShape.dataInfo ci=false->
  StoredContainerGrowth.ConstructorNames env->
  StoredContainerGrowth.ConstructorNames(B.addConstant ci env).
Proof.
  intros env ci fresh ordinary old n cv caps hf.
  destruct(Env_find_prepend_inv env ci(CIInd cv caps)n hf)as[[he hc]|[hne hold]].
  - subst ci;discriminate.
  - apply Forall_forall;intros c hc;destruct(proj1(Forall_forall _ _)(old n cv caps hold)c hc)as[found hfound].
    exists found;exact(proj2(Env_find_prepend_other fresh hfound)).
Qed.
Lemma basis_targets:forall kind cv caps,In(CIInd cv caps)(BS.declarations kind)->
  Forall(fun n=>exists ci,In ci(BS.declarations kind)/\ci_name ci=n)(caps_ctors caps).
Proof.
  intros kind cv caps hin;destruct kind;cbn[BS.declarations B.natBasis]in hin;
    repeat(destruct hin as[hi|hin];[inversion hi;subst;clear hi|]);try contradiction;
    apply Forall_forall;intros n hn;cbn[caps_ctors]in hn;
    repeat(destruct hn as[<-|hn]);try contradiction.
  all:first[
    solve[exists B.eqReflRaw;split;[cbn[BS.declarations List.In];auto|reflexivity]]|
    solve[exists B.natZeroRaw;split;[cbn[BS.declarations B.natBasis List.In];auto|reflexivity]]|
    solve[exists B.natSuccRaw;split;[cbn[BS.declarations B.natBasis List.In];auto|reflexivity]]].
Qed.
Theorem basis:forall env kind out,StoredContainerGrowth.ConstructorNames env->
  BS.check env kind=BlockInstallation.ret out->StoredContainerGrowth.ConstructorNames out.
Proof.
  intros env kind out old hr;destruct(BS.run env kind out hr)as[hp[fresh ->]].
  intros n cv caps hf;destruct(BP.installed_inv _ env n(CIInd cv caps)hf)as[hin|hold].
  - apply Forall_forall;intros c hc;destruct(proj1(Forall_forall _ _)(basis_targets kind cv caps hin)c hc)as[ci[hi hn]].
    exists ci;rewrite <-hn;exact(BP.installed_contents _ env fresh ci hi).
  - apply Forall_forall;intros c hc;destruct(proj1(Forall_forall _ _)(old n cv caps hold)c hc)as[ci hi].
    exists ci;exact(BP.installed_keeps _ env fresh c ci hi).
Qed.
End SourceContainerNames.
Print Assumptions SourceContainerNames.basis.
