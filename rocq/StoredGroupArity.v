(** A reached frame hole's full arity is the frozen index telescope's
    length. This is read from the actual stored former syntax and common
    parameter-count clause, never from semantic Pi-domain injectivity. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax BlockParts BlockPositivity
  FormerCheckFacts StoredLfpDatum StoredFormerSyntax StoredContainerGroup StoredGroupCoordinates.
Import ListNotations.
Unset Implicit Arguments.
Module StoredGroupArity.
Section Arity.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variables(env:Env)(ctx:BlockPositivity.NestCtx)(cval:Name->(Name->nat)->V)(datum:StoredLfpDatum.Data V).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Hypothesis lookup:forall n,BlockPositivity.ctxFind ctx n=Env_find env n.
Theorem member:forall m,m<StoredLfpDatum.members datum->forall psi,
  BlockPositivity.nestArity ctx(StoredLfpDatum.member datum m)=
    length(StoredLfpDatum.params datum psi)+length(StoredLfpDatum.indexFields datum m psi).
Proof.
  intros m bound psi;destruct(StoredFormerSyntax.telescope env cval datum syntax m bound)
    as[cv[caps[found[closed[bounded[declared[supported shape]]]]]]].
  destruct(shape psi)as[level[type level_read]].
  unfold BlockPositivity.nestArity;rewrite lookup,found,type.
  rewrite FormerCheckFacts.piBinders_mkPis_sort;cbn[fst];rewrite length_app.
  rewrite(StoredLfpDatum.parameter_length C M H datum cval clause m bound);reflexivity.
Qed.
Theorem group:forall hi us ds grp,
  length(StoredLfpDatum.names datum)=StoredLfpDatum.members datum->
  StoredContainerGroup.Facts ctx datum hi us ds grp->forall psi,
  length ds=length(StoredLfpDatum.params datum psi)->forall p,In p grp->
  BlockPositivity.nestArity ctx(fst p)-length ds=
    length(StoredLfpDatum.indexFields datum(StoredGroupCoordinates.index datum(fst p))psi).
Proof.
  intros hi us ds grp count facts psi params p inside.
  destruct(StoredGroupCoordinates.member V datum(fst p)count
    (proj1(StoredContainerGroup.complete _ _ _ _ _ _ facts(fst p))(in_map fst grp p inside)))as[bound name].
  rewrite <-name at 1;rewrite(member _ bound psi);lia.
Qed.
End Arity.
End StoredGroupArity.
Print Assumptions StoredGroupArity.group.
