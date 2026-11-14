(** Generic quotient/remainder facts for the source 4096-entry page layout. *)
From Stdlib Require Import Arith.PeanoNat micromega.Lia.
Unset Implicit Arguments.
Module ExportRoundsPageArithmetic.
Theorem ceiling width n q:0<width->(q<(n+(width-1))/width<->q*width<n).
Proof.
 intro Positive;pose proof(Nat.div_mod(n+(width-1))width ltac:(lia))as Div;
 pose proof(Nat.mod_upper_bound(n+(width-1))width ltac:(lia))as Rem;split;nia.
Qed.
Theorem ceiling_bound width n:0<width->n<=((n+(width-1))/width)*width.
Proof.
 intro Positive;pose proof(Nat.div_mod(n+(width-1))width ltac:(lia))as Div;
 pose proof(Nat.mod_upper_bound(n+(width-1))width ltac:(lia))as Rem;nia.
Qed.
Theorem floor_before width r lo:0<width->r/width<lo/width->r<lo.
Proof.
 intros Positive Before;pose proof(Nat.div_mod r width ltac:(lia))as R;
 pose proof(Nat.mod_upper_bound r width ltac:(lia))as Rem;
 pose proof(Nat.div_mod lo width ltac:(lia))as L;nia.
Qed.
Theorem floor_cut width lo hi:0<width->lo<=hi->lo/width<=(hi+(width-1))/width.
Proof.
 intros Positive Before;pose proof(Nat.div_mod lo width ltac:(lia))as L;
 pose proof(ceiling_bound width hi Positive)as H;nia.
Qed.
Theorem page_rank width r:0<width->r/width*width+r mod width=r/\r mod width<width.
Proof.
 intro Positive;pose proof(Nat.div_mod r width ltac:(lia))as Div;
 pose proof(Nat.mod_upper_bound r width ltac:(lia))as Rem;nia.
Qed.
End ExportRoundsPageArithmetic.
Print Assumptions ExportRoundsPageArithmetic.ceiling.
