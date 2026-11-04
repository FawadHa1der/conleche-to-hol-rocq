(** Repartitioning certified source chunks does not change their decoded file.
    This connects bounded compiler comparisons to the already parsed artifact;
    the required equalities are about literal source bytes, not execution. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import X64 X64Parse X64Layout.
Import ListNotations X64 X64Parse X64Layout.
Open Scope list_scope.
Set Implicit Arguments.
Module X64ChunkComposition.
Lemma joins_source_app a b : joinsSource (a++b)=joinsSource a++joinsSource b.
Proof. induction a; cbn [app joinsSource]; [reflexivity|rewrite IHa,app_assoc; reflexivity]. Qed.
Lemma joins_file_app a b : joinsFile (a++b)=appendFile (joinsFile a) (joinsFile b).
Proof.
  induction a; cbn [app joinsFile]; [symmetry; apply appendFile_empty_l|].
  rewrite IHa,appendFile_assoc; reflexivity.
Qed.
Lemma joins_valid_app s t u a b : joinsValid s t a=true -> joinsValid t u b=true -> joinsValid s u (a++b)=true.
Proof.
  revert s; induction a; intros s A B; cbn [joinsValid app] in *.
  - apply sectionEq_spec in A; subst; exact B.
  - apply andb_true_iff in A as [A C]; rewrite A; cbn; apply IHa; assumption.
Qed.
Theorem certified_repartition s t u a b : joinsValid s t a=true -> joinsValid s u b=true ->
  joinsSource a=joinsSource b -> joinsFile a=joinsFile b.
Proof.
  intros A B Source; pose proof (certifiedChunks_parse _ _ _ A) as PA.
  pose proof (certifiedChunks_parse _ _ _ B) as PB.
  rewrite Source,PB in PA; inversion PA; reflexivity.
Qed.
Theorem chunks_middle_contains pre middle post :
  Contains (code (joinsFile middle)) (code (joinsFile (pre++middle++post))).
Proof.
  exists (code (joinsFile pre)),(code (joinsFile post)); rewrite !joins_file_app; reflexivity.
Qed.
Lemma contains_transitive a b c : Contains a b -> Contains b c -> Contains a c.
Proof.
  intros [pa [qa A]] [pb [qb B]]; exists (pb++pa),(qa++qb).
  rewrite B,A; repeat rewrite app_assoc; reflexivity.
Qed.
Theorem repartition_segment s t u original pre middle post block :
  joinsValid s t original=true -> joinsValid s u (pre++middle++post)=true ->
  joinsSource original=joinsSource (pre++middle++post) ->
  code (joinsFile middle)=block -> exists k, Segment (code (joinsFile original)) k block.
Proof.
  intros A B Source Code. rewrite (certified_repartition _ _ _ _ _ A B Source),<-Code.
  apply contains_segment,chunks_middle_contains.
Qed.
Print Assumptions repartition_segment.
End X64ChunkComposition.
