(** The source permutation fixes every intermediate output cursor. These
    bounds justify the complete physical emission, including each bucket. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia Sorting.Permutation.
From ConLeche Require Import SourceHoistTargetBounds SourceHoistBuckets SourceHoistBucketPermutation.
Import ListNotations.
Unset Implicit Arguments.
Module SourceHoistEmissionCursor.
Definition prefix targets size position:=flat_map(SourceHoistBuckets.row targets size)(seq 0 position).
Definition suffix targets size position:=flat_map(SourceHoistBuckets.row targets size)(seq position(size-position)).
Definition cursor targets size position:=List.length(prefix targets size position).
Theorem prefix_next targets size position:
 prefix targets size(S position)=prefix targets size position++SourceHoistBuckets.row targets size position.
Proof.
 unfold prefix;rewrite seq_S,flat_map_app;cbn[flat_map Nat.add];rewrite app_nil_r;reflexivity.
Qed.
Theorem split targets size position:position<=size->
 SourceHoistBuckets.emit targets size=prefix targets size position++suffix targets size position.
Proof.
 intro Inside;unfold SourceHoistBuckets.emit,prefix,suffix;rewrite <-flat_map_app.
 replace(seq position(size-position))with(seq(0+position)(size-position))by reflexivity.
 rewrite <-seq_app;replace(position+(size-position))with size by lia;reflexivity.
Qed.
Theorem emitted_size targets size:SourceHoistTargetBounds.TargetBelow size targets->
 List.length(SourceHoistBuckets.emit targets size)=size.
Proof.
 intro Bound;pose proof(Permutation_length(SourceHoistBucketPermutation.permutation targets size Bound))as Length.
 rewrite seq_length in Length;exact Length.
Qed.
Theorem bound targets size position:SourceHoistTargetBounds.TargetBelow size targets->position<=size->
 cursor targets size position<=size.
Proof.
 intros Bound Inside;pose proof(emitted_size targets size Bound)as Length.
 rewrite(split targets size position Inside),app_length in Length;unfold cursor;lia.
Qed.
Theorem row_room targets size position:SourceHoistTargetBounds.TargetBelow size targets->position<size->
 cursor targets size position+List.length(SourceHoistBuckets.row targets size position)<=size.
Proof.
 intros Bound Inside;pose proof(bound targets size(S position)Bound ltac:(lia))as Room.
 unfold cursor in *;rewrite prefix_next,app_length in Room;exact Room.
Qed.
Theorem bucket_room targets size position:SourceHoistTargetBounds.TargetBelow size targets->position<size->
 cursor targets size position+List.length(SourceHoistBuckets.bucket targets size position)<=size.
Proof.
 intros Bound Inside;pose proof(row_room targets size position Bound Inside)as Room.
 unfold SourceHoistBuckets.row in Room;rewrite app_length in Room;lia.
Qed.
Theorem next_cursor targets size position:
 cursor targets size(S position)=cursor targets size position+List.length(SourceHoistBuckets.row targets size position).
Proof. unfold cursor;rewrite prefix_next,app_length;reflexivity. Qed.
Theorem done targets size:SourceHoistTargetBounds.TargetBelow size targets->cursor targets size size=size.
Proof. apply emitted_size. Qed.
Theorem suffix_done targets size:suffix targets size size=[].
Proof. unfold suffix;rewrite Nat.sub_diag;reflexivity. Qed.
Theorem suffix_next targets size position:position<size->
 suffix targets size position=SourceHoistBuckets.row targets size position++suffix targets size(S position).
Proof.
 intro Inside;unfold suffix;replace(size-position)with(S(size-S position))by lia;reflexivity.
Qed.
Theorem suffix_bounded targets size position:Forall(fun node=>node<size)(suffix targets size position).
Proof.
 apply Forall_forall;intros node Member;unfold suffix in Member;apply in_flat_map in Member.
 destruct Member as[selected[Selected InRow]];apply in_seq in Selected.
 assert(Inside:selected<size)by lia.
 apply(SourceHoistBuckets.row_members targets size selected node Inside)in InRow;exact(proj1 InRow).
Qed.
Theorem suffix_room targets size position:SourceHoistTargetBounds.TargetBelow size targets->position<=size->
 cursor targets size position+List.length(suffix targets size position)=size.
Proof.
 intros Bound Inside;pose proof(emitted_size targets size Bound)as Length.
 rewrite(split targets size position Inside),app_length in Length;exact Length.
Qed.
End SourceHoistEmissionCursor.
Print Assumptions SourceHoistEmissionCursor.bucket_room.
