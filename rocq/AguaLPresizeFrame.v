(** Presizing changes only the first word of the selected persistent tables.
    All array lengths, globals, bytes and every other word are preserved. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLBceFacts AguaLBceState AguaLHeapUpdateDomains
  AguaLConsPresize AguaLPresizeTables.
Import ListNotations X64Words AguaL AguaLBceFacts AguaLBceState AguaLHeapUpdateDomains
  AguaLConsPresize AguaLPresizeTables.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLPresizeFrame.
Record HeaderFrame (allowed:list tiered) (m m':mem) : Prop := {
  header_bytes : forall a,bytes m' a=bytes m a;
  header_globals : forall g,globals m' g=globals m g;
  header_sizes : forall a,List.length (words m' a)=List.length (words m a);
  header_other : forall a,~In a allowed -> words m' a=words m a;
  header_nonzero : forall a i,i<>0 -> getZ (words m' a) i=getZ (words m a) i
}.
Lemma header_frame_refl allowed m : HeaderFrame allowed m m.
Proof. constructor; reflexivity. Qed.
Lemma header_frame_trans allowed m n o : HeaderFrame allowed m n -> HeaderFrame allowed n o ->
  HeaderFrame allowed m o.
Proof.
  intros First Second; constructor.
  - intro a; rewrite (header_bytes Second),(header_bytes First); reflexivity.
  - intro g; rewrite (header_globals Second),(header_globals First); reflexivity.
  - intro a; rewrite (header_sizes Second),(header_sizes First); reflexivity.
  - intros a Outside; rewrite (header_other Second a Outside),(header_other First a Outside); reflexivity.
  - intros a i Nonzero; rewrite (header_nonzero Second a Nonzero),(header_nonzero First a Nonzero); reflexivity.
Qed.
Lemma getZ_setZ_zero_other A (xs:list A) v i : i<>0 -> getZ (setZ xs 0 v) i=getZ xs i.
Proof.
  intro Nonzero; destruct xs; [reflexivity|].
  change (getZ (v::xs) i=getZ (a::xs) i).
  cbn [getZ]; destruct (Z.eqb i 0) eqn:Eq; [apply Z.eqb_eq in Eq; contradiction|reflexivity].
Qed.
Theorem presize_header_frame allowed m a n : In (tier0 a) allowed ->
  HeaderFrame allowed m (presizeMem m a n).
Proof.
  intro Member; unfold presizeMem; destruct (presizeOK m a n); [|apply header_frame_refl].
  constructor.
  - reflexivity.
  - reflexivity.
  - intro b; cbn [set64 words]; destruct (tierEq b (tier0 a)) eqn:Eq; [|reflexivity].
    apply tierEq_eq in Eq; subst b; apply setZ_length.
  - intros b Outside; apply (@word_update_other m _ (tier0 a) (set64_heap_update m (tier0 a) (W 0) _) b).
    intro Eq; subst b; contradiction.
  - intros b i Nonzero; cbn [set64 words]; destruct (tierEq b (tier0 a)) eqn:Eq; [|reflexivity].
    apply tierEq_eq in Eq; subst b.
    rewrite presize_zero_unsigned; apply getZ_setZ_zero_other,Nonzero.
Qed.
Theorem presize_tables_header_frame m input app lam all :
  HeaderFrame [tier0 app;tier0 lam;tier0 all] m (presizeTablesMem m input app lam all).
Proof.
  unfold presizeTablesMem.
  eapply header_frame_trans with (n:=presizeMem m app (presizeAmount m input 6)).
  - apply presize_header_frame; left; reflexivity.
  - eapply header_frame_trans with
      (n:=presizeMem (presizeMem m app (presizeAmount m input 6)) lam (presizeAmount m input 9)).
    + apply presize_header_frame; right; left; reflexivity.
    + apply presize_header_frame; right; right; left; reflexivity.
Qed.
Print Assumptions presize_tables_header_frame.
End AguaLPresizeFrame.
