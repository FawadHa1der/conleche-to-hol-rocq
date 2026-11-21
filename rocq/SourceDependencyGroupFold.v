(** The source inner dependency loop contributes k exactly once to each
    of its distinct dependencies and contributes nothing to other groups. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourceDependencyGroups SourceDependencyGroupIndex SourceDependencyGroupRead.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDependencyGroupFold.
Module G:=SourceDependencyGroups.
Module K:=SourceDependencyGroupIndex.
Module R:=SourceDependencyGroupRead.
Definition run deps k s:=fold_left(fun s d=>G.add s d k)deps s.
Theorem indexed deps k s:G.Indexed s->G.Indexed(run deps k s).
Proof. apply K.fold. Qed.
Theorem read deps k:NoDup deps->forall s,G.Indexed s->forall key,
 R.read(run deps k s)key=if in_dec Nat.eq_dec key deps then R.read s key++[k]else R.read s key.
Proof.
 intro Unique;induction Unique as[|dep rest Absent Unique IH];intros s Valid key.
 - cbn[run fold_left];destruct(in_dec Nat.eq_dec key[]);[contradiction|reflexivity].
 - cbn[run fold_left];fold(run rest k(G.add s dep k));rewrite(IH(G.add s dep k)(K.step s dep k Valid)key),(R.step s dep k Valid key).
   destruct(Nat.eq_dec key dep)as[->|Different].
   + rewrite Nat.eqb_refl;destruct(in_dec Nat.eq_dec dep rest);[contradiction|].
     destruct(in_dec Nat.eq_dec dep(dep::rest));[reflexivity|exfalso;apply n0;left;reflexivity].
   + assert(Equal:(key=?dep)=false)by(apply Nat.eqb_neq;exact Different);rewrite Equal.
     destruct(in_dec Nat.eq_dec key rest), (in_dec Nat.eq_dec key(dep::rest));try reflexivity;exfalso;cbn[In]in *;intuition congruence.
Qed.
End SourceDependencyGroupFold.
Print Assumptions SourceDependencyGroupFold.read.
