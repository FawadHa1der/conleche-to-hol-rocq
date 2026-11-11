(** Successful basis stages preserve complete named container coverage,
    append their concrete presentations and keep advertised constructors
    visible. Quot remains excluded by the source positivity rule. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax BlockInstall BlockPositivity
  BasisSyntax StoredLfpDatum StoredZeroFamily StoredNatFamily StoredEqFamily
  StoredContainerGrowth StoredCoverageTransport SourceBasisStage SourceBasisFacts SourceBasisPreservation
  SourceBasisStored SourceContainerNames.
Import ListNotations.
Unset Implicit Arguments.
Module SourceBasisCoverage.
Import BlockInstallation.
Module D:=StoredLfpDatum.
Module B:=BasisSyntax.
Module BS:=SourceBasisStage.
Module BP:=SourceBasisPreservation.
Module T:=StoredCoverageTransport.
Section Coverage.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Lemma package:forall kind cv caps,In(CIInd cv caps)(BS.declarations kind)->cv_name cv<>quotName->
  exists datum,In datum(SourceBasisStored.blocks C M H kind) /\exists m,m<D.members datum /\D.member datum m=cv_name cv.
Proof.
  intros kind cv caps hi nq;destruct kind;cbn[BS.declarations B.natBasis]in hi.
  - destruct hi as[he|[he|[he|[]]]];try discriminate;inversion he;subst.
    exists(StoredEqFamily.datum C M H eqName eqReflName B.u);split;[left;reflexivity|exists 0;split;[cbn;lia|reflexivity]].
  - destruct hi as[he|[he|[he|[he|[]]]]];try discriminate;inversion he;subst.
    exists(StoredNatFamily.datum C M natName natZeroName natSuccName);split;[left;reflexivity|exists 0;split;[cbn;lia|reflexivity]].
  - destruct hi as[he|[he|[]]];try discriminate;inversion he;subst.
    exists(StoredZeroFamily.datum C M emptyName 1);split;[left;reflexivity|exists 0;split;[cbn;lia|reflexivity]].
  - destruct hi as[he|[he|[]]];try discriminate;inversion he;subst.
    exists(StoredZeroFamily.datum C M falseName 0);split;[left;reflexivity|exists 0;split;[cbn;lia|reflexivity]].
  - destruct hi as[he|[he|[he|[he|[he|[]]]]]];try discriminate;inversion he;subst;exfalso;apply nq;reflexivity.
Qed.
Theorem step:forall env kind out(old:list(D.Data V)),BS.check env kind=ret out->
  StoredContainerGrowth.ConstructorNames env->T.AllFamilies env old->T.Metadata env old->
  StoredContainerGrowth.ConstructorNames out /\
  T.AllFamilies out(old++SourceBasisStored.blocks C M H kind) /\
  T.Metadata out(old++SourceBasisStored.blocks C M H kind).
Proof.
  intros env kind out old run names families metadata.
  split;[exact(SourceContainerNames.basis env kind out names run)|].
  destruct(BS.run env kind out run)as[hp[fresh ->]].
  assert(lookup:forall n ci,Env_find env n=Some ci->Env_find(BS.installed env(BS.declarations kind))n=Some ci).
  { exact(BP.installed_keeps(BS.declarations kind)env fresh). }
  split.
  - apply(T.extend_families V env _ old _ lookup families).
    intros n cv caps hf none nq;destruct(BP.installed_inv _ env n(CIInd cv caps)hf)as[hi|hold];[|rewrite none in hold;discriminate].
    destruct(@Env_find_In _ n(CIInd cv caps)hf)as[_ hn];change(cv_name cv=n)in hn;subst n;exact(package kind cv caps hi nq).
  - apply(T.extend_metadata V env _ old _ lookup names metadata).
    exact(SourceBasisStored.metadata C M H _ kind(BP.installed_contents(BS.declarations kind)env fresh)).
Qed.
End Coverage.
End SourceBasisCoverage.
Print Assumptions SourceBasisCoverage.step.
