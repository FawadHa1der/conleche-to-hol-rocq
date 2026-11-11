(** A reached container's common level parameters and parameter count
    come from its recorded constructor reading. Constructor-free members
    use the exact no-constructor metadata retained by installation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BlockPositivity StoredLfpDatum StoredContainerCoverage StoredConstructorReading.
Import ListNotations.
Unset Implicit Arguments.
Module StoredConstructorFacts.
Import BlockInstallation BlockPositivity.
Section Facts.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variables(env:Env)(ctx:NestCtx)(datum:StoredLfpDatum.Data V).
Hypothesis readings:StoredConstructorReading.Holds C M H datum env.
Hypothesis metadata:StoredContainerCoverage.BlockOk env ctx datum.
Theorem block:forall m,m<StoredLfpDatum.members datum->forall cv caps np entries,
  Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps)->
  nestContainer ctx(StoredLfpDatum.member datum m)=Some(np,entries)->
  exists lps,
    (forall member,member<StoredLfpDatum.members datum->exists cvm capsm,
      Env_find env(StoredLfpDatum.member datum member)=Some(CIInd cvm capsm) /\cv_lparams cvm=lps) /\
    (forall psi,length(StoredLfpDatum.params datum psi)=np) /\cv_lparams cv=lps /\
    ((exists ctors,nestContainer ctx(StoredLfpDatum.member datum m)=Some(np,ctors) /\ctors<>[]) \/NoDup lps).
Proof.
  intros m bound cv caps np entries found container.
  destruct entries as[|[ctor nf]rest].
  - destruct(StoredContainerCoverage.no_constructors env ctx datum metadata m bound np container)
      as[cv'[caps'[found'[unique[count common]]]]].
    rewrite found in found';inversion found';subst cv' caps'.
    exists(cv_lparams cv);split;[exact common|split;[exact count|split;[reflexivity|right;exact unique]]].
  - destruct(StoredContainerCoverage.constructors env ctx datum metadata m bound)
      as[np'[ctors[container'[count ordered]]]].
    rewrite container in container';inversion container';subst np' ctors.
    assert(selected:0<StoredLfpDatum.constructorCount datum m)by(rewrite <-count;cbn;lia).
    destruct(StoredConstructorReading.constructors C M H datum env readings m bound 0 selected)
      as[cvC[npC[nfC recorded]]].
    pose proof(ordered 0 ctor nf eq_refl)as named.
    pose proof(StoredConstructorReading.lookup C M H datum env m 0 cvC npC nfC recorded)as named'.
    rewrite named in named';inversion named';subst cvC npC nfC.
    pose proof(StoredConstructorReading.common_levels C M H datum env m 0 ctor np nf recorded)as common.
    destruct(common m bound)as[cvm[capsm[foundm levels]]].
    rewrite found in foundm;inversion foundm;subst cvm capsm.
    exists(cv_lparams ctor);split;[exact common|split].
    + destruct(StoredConstructorReading.canonical C M H datum env m 0 ctor np nf recorded)
        as[crest[run[free data]]].
      intro psi;exact(proj1(data psi)).
    + split;[exact levels|left;exists((ctor,nf)::rest);split;[exact container|discriminate]].
Qed.
End Facts.
End StoredConstructorFacts.
Print Assumptions StoredConstructorFacts.block.
