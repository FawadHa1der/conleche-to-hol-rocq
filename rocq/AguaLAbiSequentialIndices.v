(** Exact indices of the words emitted by ca_check_seq. The order matches
    the original setup, while the values implement the phase-B layout. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import AguaLTable AguaLAbiLayout AguaLAbiStores AguaLAbiValueIndices AguaLAbiSequential.
Import ListNotations AguaLTable AguaLAbiLayout AguaLAbiStores AguaLAbiValueIndices AguaLAbiSequential.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLAbiSequentialIndices.
Theorem seq_values_size t out hdrf ctlf hw : List.length (seqVals t out hdrf ctlf hw)=2+3*(nb t+nw t)+List.length (romVals (rom t)).
Proof. unfold seqVals; rewrite !length_app,!length_map,!length_seq; cbn [List.length]; lia. Qed.
Theorem seq_stack_high_at t out hdrf ctlf hw : nth_error (seqVals t out hdrf ctlf hw) 0=Some (SetupAddr (abiSlot+abiStack)).
Proof. reflexivity. Qed.
Theorem seq_stack_low_at t out hdrf ctlf hw : nth_error (seqVals t out hdrf ctlf hw) 1=Some (SetupAddr abiSlot).
Proof. reflexivity. Qed.
Theorem seq_base_at t out hdrf ctlf hw p : p<nb t+nw t -> nth_error (seqVals t out hdrf ctlf hw) (2+p)=Some (seqBase t out hdrf ctlf p).
Proof.
  intro Bound; change (nth_error (map (seqBase t out hdrf ctlf) (seq 0 (nb t+nw t))++map (seqLen t out hdrf ctlf hw) (seq 0 (nb t+nw t))++map (seqLen32 t out hdrf ctlf hw) (seq 0 (nb t+nw t))++romVals (rom t)) p=Some (seqBase t out hdrf ctlf p)).
  rewrite nth_error_app1 by (rewrite length_map,length_seq; exact Bound).
  apply mapped_seq_at,Bound.
Qed.
Theorem seq_length_at t out hdrf ctlf hw p : p<nb t+nw t -> nth_error (seqVals t out hdrf ctlf hw) (2+(nb t+nw t)+p)=Some (seqLen t out hdrf ctlf hw p).
Proof.
  intro Bound; replace (2+(nb t+nw t)+p) with (2+((nb t+nw t)+p)) by lia.
  change (nth_error (map (seqBase t out hdrf ctlf) (seq 0 (nb t+nw t))++map (seqLen t out hdrf ctlf hw) (seq 0 (nb t+nw t))++map (seqLen32 t out hdrf ctlf hw) (seq 0 (nb t+nw t))++romVals (rom t)) (nb t+nw t+p)=Some (seqLen t out hdrf ctlf hw p)).
  rewrite nth_error_app2 by (rewrite length_map,length_seq; lia).
  rewrite length_map,length_seq; replace (nb t+nw t+p-(nb t+nw t)) with p by lia.
  rewrite nth_error_app1 by (rewrite length_map,length_seq; exact Bound).
  apply mapped_seq_at,Bound.
Qed.
Theorem seq_halves_at t out hdrf ctlf hw p : p<nb t+nw t -> nth_error (seqVals t out hdrf ctlf hw) (2+2*(nb t+nw t)+p)=Some (seqLen32 t out hdrf ctlf hw p).
Proof.
  intro Bound; replace (2+2*(nb t+nw t)+p) with (2+(2*(nb t+nw t)+p)) by lia.
  change (nth_error (map (seqBase t out hdrf ctlf) (seq 0 (nb t+nw t))++map (seqLen t out hdrf ctlf hw) (seq 0 (nb t+nw t))++map (seqLen32 t out hdrf ctlf hw) (seq 0 (nb t+nw t))++romVals (rom t)) (2*(nb t+nw t)+p)=Some (seqLen32 t out hdrf ctlf hw p)).
  rewrite nth_error_app2 by (rewrite length_map,length_seq; lia).
  rewrite length_map,length_seq; replace (2*(nb t+nw t)+p-(nb t+nw t)) with (nb t+nw t+p) by lia.
  rewrite nth_error_app2 by (rewrite length_map,length_seq; lia).
  rewrite length_map,length_seq; replace (nb t+nw t+p-(nb t+nw t)) with p by lia.
  rewrite nth_error_app1 by (rewrite length_map,length_seq; exact Bound).
  apply mapped_seq_at,Bound.
Qed.
Theorem seq_rom_at t out hdrf ctlf hw i : nth_error (seqVals t out hdrf ctlf hw) (2+3*(nb t+nw t)+i)=nth_error (romVals (rom t)) i.
Proof.
  replace (2+3*(nb t+nw t)+i) with (2+(3*(nb t+nw t)+i)) by lia.
  change (nth_error (map (seqBase t out hdrf ctlf) (seq 0 (nb t+nw t))++map (seqLen t out hdrf ctlf hw) (seq 0 (nb t+nw t))++map (seqLen32 t out hdrf ctlf hw) (seq 0 (nb t+nw t))++romVals (rom t)) (3*(nb t+nw t)+i)=nth_error (romVals (rom t)) i).
  rewrite nth_error_app2 by (rewrite length_map,length_seq; lia).
  rewrite length_map,length_seq; replace (3*(nb t+nw t)+i-(nb t+nw t)) with (2*(nb t+nw t)+i) by lia.
  rewrite nth_error_app2 by (rewrite length_map,length_seq; lia).
  rewrite length_map,length_seq; replace (2*(nb t+nw t)+i-(nb t+nw t)) with (nb t+nw t+i) by lia.
  rewrite nth_error_app2 by (rewrite length_map,length_seq; lia).
  rewrite length_map,length_seq; f_equal; lia.
Qed.
Print Assumptions seq_rom_at.
End AguaLAbiSequentialIndices.
