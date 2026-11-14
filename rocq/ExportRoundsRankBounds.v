(** A finished run can only claim an index and rank within its recorded bounds. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ExportFindSome ExportRoundsRuns ExportRoundsRank ExportRoundsRunInvariant.
Import ListNotations ExportRoundsRuns ExportRoundsRunInvariant.
Unset Implicit Arguments.
Module ExportRoundsRankBounds.
Theorem present rs bound size j r:RunsOK rs bound size->ExportRoundsRank.findRank rs j=Some r->j<bound/\r<size.
Proof.
 intros[Sep All];induction All as[|x rs Range All IH];[discriminate|].
 unfold ExportRoundsRank.findRank in *;cbn[ExportFindSome.find];destruct(rank x j)as[value|]eqn:Here.
 - intro Equal;inversion Equal;subst value;apply rank_present in Here as[Interval Value];unfold ExportRoundsRunInvariant.Range in Range;lia.
 - destruct Sep as[Before Rest];apply IH;exact Rest.
Qed.
Theorem outside rs bound size j:RunsOK rs bound size->bound<=j->ExportRoundsRank.findRank rs j=None.
Proof.
 intros OK Above;destruct(ExportRoundsRank.findRank rs j)as[r|]eqn:Found;[|reflexivity].
 pose proof(present rs bound size j r OK Found);lia.
Qed.
End ExportRoundsRankBounds.
Print Assumptions ExportRoundsRankBounds.present.
