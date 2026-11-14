(** Pinned Lean identifier character predicates used by Display.idShaped. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import DisplayEscape.
Import ListNotations.
Open Scope nat_scope.
Unset Implicit Arguments.
Module DisplayIdentifier.
Definition alpha c:=let v:=Z.of_nat c in
  (((65<=?v)&&(v<=?90))||((97<=?v)&&(v<=?122)))%Z.
Definition digit c:=let v:=Z.of_nat c in ((48<=?v)&&(v<=?57))%Z.
Definition letterLike c:=let v:=Z.of_nat c in (
  ((945<=?v)&&(v<=?969)&&negb(v=?955))||
  ((913<=?v)&&(v<=?937)&&negb(v=?928)&&negb(v=?931))||
  ((970<=?v)&&(v<=?1019))||((7936<=?v)&&(v<=?8190))||
  ((8448<=?v)&&(v<=?8527))||((119964<=?v)&&(v<=?120223))||
  ((192<=?v)&&(v<=?255)&&negb(v=?215)&&negb(v=?247))||
  ((256<=?v)&&(v<=?383)))%Z.
Definition subscript c:=let v:=Z.of_nat c in (
  ((8320<=?v)&&(v<=?8329))||((8336<=?v)&&(v<=?8348))||
  ((7522<=?v)&&(v<=?7530))||(v=?11388))%Z.
Definition first c:=alpha c||(Z.of_nat c=?95)%Z||letterLike c.
Definition rest c:=alpha c||digit c||(Z.of_nat c=?95)%Z||
  (Z.of_nat c=?39)%Z||(Z.of_nat c=?33)%Z||(Z.of_nat c=?63)%Z||letterLike c||subscript c.
Definition idShaped s:=match s with[]=>false|c::cs=>first c&&forallb rest cs end.
Ltac split_positive := repeat match goal with
 |H:(?a||?b)=true|-_=>apply orb_true_iff in H;destruct H
 |H:(?a&&?b)=true|-_=>apply andb_true_iff in H;destruct H
 |H:negb ?a=true|-_=>apply negb_true_iff in H
 |H:Z.leb _ _=true|-_=>apply Z.leb_le in H
 |H:Z.ltb _ _=true|-_=>apply Z.ltb_lt in H
 |H:Z.eqb _ _=true|-_=>apply Z.eqb_eq in H
 |H:Z.eqb _ _=false|-_=>apply Z.eqb_neq in H
 end.
Theorem first_is_rest c:first c=true->rest c=true.
Proof.
 unfold first,rest;intro H;apply orb_true_iff in H as[H|H];[apply orb_true_iff in H as[H|H]|].
 - rewrite H;reflexivity.
 - rewrite H;repeat rewrite orb_true_r;reflexivity.
 - rewrite H;repeat rewrite orb_true_r;reflexivity.
Qed.
Theorem rest_safe c:rest c=true->DisplayEscape.unsafeChar c=false.
Proof.
 intro H;apply Bool.not_true_is_false;intro U.
 unfold rest,alpha,digit,letterLike,subscript in H;unfold DisplayEscape.unsafeChar in U.
 split_positive;lia.
Qed.
Theorem rest_separators c:rest c=true->c<>46 /\ c<>92 /\ c<>171 /\ c<>187.
Proof.
 intro H;unfold rest,alpha,digit,letterLike,subscript in H;split_positive;lia.
Qed.
Theorem shaped_safe s:idShaped s=true->Forall(fun c=>DisplayEscape.unsafeChar c=false)s.
Proof.
 destruct s as[|c cs];[discriminate|];cbn[idShaped];intro H.
 apply andb_true_iff in H as[H T];constructor.
 - apply rest_safe;apply first_is_rest;assumption.
 - apply Forall_forall;intros x X;apply rest_safe.
   apply forallb_forall with(x:=x)in T;assumption.
Qed.
End DisplayIdentifier.
Print Assumptions DisplayIdentifier.shaped_safe.
