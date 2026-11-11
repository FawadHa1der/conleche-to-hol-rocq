(** Every recorded constructor of a reached mutual member occurs in the
    actual group walk, and every walked row is one of those constructors.
    Parameter counts are derived from the executable nonempty-list guard. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BlockPositivity NestedPosDeriv NestedGroupConstructorFacts
  StoredLfpDatum StoredConstructorReading StoredContainerCoverage StoredContainerGroup.
Import ListNotations.
Unset Implicit Arguments.
Module StoredGroupConstructors.
Import BlockInstallation BlockPositivity.
Section Rows.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variables(env:Env)(ctx:NestCtx)(datum:StoredLfpDatum.Data V).
Hypothesis readings:StoredConstructorReading.Holds C M H datum env.
Hypothesis metadata:StoredContainerCoverage.BlockOk env ctx datum.
Theorem selected:forall hi us ds grp cs,
  StoredContainerGroup.Facts ctx datum hi us ds grp->NestedPositivity.groupCtors ctx(length ds)(map fst grp)=Some cs->
  forall c,c<StoredLfpDatum.members datum->forall j,j<StoredLfpDatum.constructorCount datum c->
  exists cv nf,In(cv,nf)cs/\StoredConstructorReading.Entry C M H datum env c j cv(length ds)nf.
Proof.
  intros hi us ds grp cs group run c bound j ctor.
  destruct(StoredContainerGroup.all_members V ctx datum hi us ds grp
    (StoredConstructorReading.names C M H datum env readings)group c bound)as[_ member].
  destruct(StoredContainerCoverage.constructors env ctx datum metadata c bound)as[np[entries[container[count named]]]].
  destruct(proj2(NestedGroupConstructorFacts.specification ctx(length ds)(map fst grp)cs run)_ member)
    as[np'[entries'[container'[params visited]]]].
  rewrite container in container';inversion container';subst np' entries'.
  destruct(nth_error entries j)as[[cv nf]|]eqn:entry;[|apply nth_error_None in entry;lia].
  assert(np=length ds)by(destruct params as[->|nil];[reflexivity|rewrite nil in entry;destruct j;discriminate]);subst np.
  exists cv,nf;split;[apply visited;eapply nth_error_In;exact entry|].
  destruct(StoredConstructorReading.constructors C M H datum env readings c bound j ctor)as[cv'[np'[nf' stored]]].
  pose proof(StoredConstructorReading.lookup C M H datum env c j cv' np' nf' stored)as found.
  rewrite(named j cv nf entry)in found;inversion found;subst cv' np' nf';exact stored.
Qed.
Theorem origin:forall hi us ds grp cs,
  StoredContainerGroup.Facts ctx datum hi us ds grp->NestedPositivity.groupCtors ctx(length ds)(map fst grp)=Some cs->
  forall cv nf,In(cv,nf)cs->exists c j,c<StoredLfpDatum.members datum/\j<StoredLfpDatum.constructorCount datum c/\
    StoredConstructorReading.Entry C M H datum env c j cv(length ds)nf.
Proof.
  intros hi us ds grp cs group run cv nf visited.
  destruct(proj1(NestedGroupConstructorFacts.specification ctx(length ds)(map fst grp)cs run)(cv,nf)visited)
    as[n[np[entries[member[container[params inside]]]]]].
  apply in_map_iff in member as[p[name belongs]].
  destruct(StoredContainerGroup.members _ _ _ _ _ _ group p belongs)as[c[bound recorded]].
  rewrite <-name,recorded in container.
  destruct(StoredContainerCoverage.constructors env ctx datum metadata c bound)as[np'[entries'[container'[count named]]]].
  rewrite container in container';inversion container';subst np' entries'.
  assert(np=length ds)by(destruct params as[->|nil];[reflexivity|rewrite nil in inside;contradiction]);subst np.
  apply In_nth_error in inside as[j entry].
  assert(ctor:j<StoredLfpDatum.constructorCount datum c)by(rewrite <-count;apply nth_error_Some;rewrite entry;discriminate).
  exists c,j;split;[exact bound|split;[exact ctor|]].
  destruct(StoredConstructorReading.constructors C M H datum env readings c bound j ctor)as[cv'[np'[nf' stored]]].
  pose proof(StoredConstructorReading.lookup C M H datum env c j cv' np' nf' stored)as found.
  rewrite(named j cv nf entry)in found;inversion found;subst cv' np' nf';exact stored.
Qed.
End Rows.
End StoredGroupConstructors.
Print Assumptions StoredGroupConstructors.selected.
Print Assumptions StoredGroupConstructors.origin.
