(** Reindex live phase-B arrays into phase-A slots. The new header takes
    the former output slot; the now-empty output cannot alias another live
    array. The finite checked table supplies position uniqueness. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import AguaL AguaLBceFacts AguaLHeapWrites AguaLTable AguaLTableFacts
  AguaLAbiSequential AguaLAbiSequentialFacts.
Import AguaLBceFacts AguaLHeapWrites AguaLTable AguaLTableFacts
  AguaLAbiSequential AguaLAbiSequentialFacts.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLAbiSequentialIndex.
Definition seqSourceIndex t out hdrf p :=
  if AguaL.tierEq (wAt t p) (AguaL.tier0 hdrf) then pos64 t (AguaL.tier0 out) else p.
Lemma table_position_injective t p q : p<nb t+nw t -> q<nb t+nw t -> wAt t p=wAt t q -> p=q.
Proof.
  intros P Q Same; pose proof (@table_find_wAt t p P) as FP; pose proof (@table_find_wAt t q Q) as FQ.
  rewrite Same in FP; congruence.
Qed.
Lemma seq_source_bounds t out hdrf ctlf hw p : seqParamsOk t out hdrf ctlf hw=true ->
  nb t<=p -> p<nb t+nw t -> nb t<=seqSourceIndex t out hdrf p /\ seqSourceIndex t out hdrf p<nb t+nw t.
Proof.
  intros Params P B; unfold seqSourceIndex; destruct (AguaL.tierEq (wAt t p) (AguaL.tier0 hdrf)); [|auto].
  apply table_pos64_bounds; exact (proj1 (seq_params_spec t out hdrf ctlf hw Params)).
Qed.
Theorem seq_source_injective t out hdrf ctlf hw p q : seqParamsOk t out hdrf ctlf hw=true ->
  p<nb t+nw t -> q<nb t+nw t ->
  seqEmpty out ctlf (wAt t p)=false -> seqEmpty out ctlf (wAt t q)=false ->
  seqSourceIndex t out hdrf p=seqSourceIndex t out hdrf q -> p=q.
Proof.
  intros Params P Q EmptyP EmptyQ Same.
  pose proof (proj1 (seq_params_spec t out hdrf ctlf hw Params)) as Out.
  unfold seqSourceIndex in Same.
  destruct (AguaL.tierEq (wAt t p) (AguaL.tier0 hdrf)) eqn:HP;
    destruct (AguaL.tierEq (wAt t q) (AguaL.tier0 hdrf)) eqn:HQ.
  - apply tierEq_eq in HP,HQ; eapply table_position_injective; [exact P|exact Q|congruence].
  - exfalso; apply seq_empty_false in EmptyQ; destruct EmptyQ as [NotOut _]; apply NotOut.
    rewrite <-Same; apply table_wAt_pos64,Out.
  - exfalso; apply seq_empty_false in EmptyP; destruct EmptyP as [NotOut _]; apply NotOut.
    rewrite Same; apply table_wAt_pos64,Out.
  - exact Same.
Qed.
Print Assumptions seq_source_injective.
End AguaLAbiSequentialIndex.
