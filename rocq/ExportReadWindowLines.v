(** Completed owner-reader chunks end at a newline; the source window limit
    bounds the number of published chunks, independently of read partitioning. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportLastNewline ExportReadWindow.
Import ListNotations.
Unset Implicit Arguments.
Module ExportReadWindowLines.
Definition EndsLine(b:list nat):=exists prefix,b=prefix++[10].
Lemma firstn_last A k(xs:list A)default:k<length xs->firstn(S k)xs=firstn k xs++[nth k xs default].
Proof.
 revert xs;induction k as[|k IH];intros[|x xs]Bound;cbn[length]in Bound;try lia;[reflexivity|].
 cbn[firstn nth app];f_equal;apply IH;lia.
Qed.
Lemma cut tail buffer k:ExportLastNewline.below buffer(length buffer)=Some k->
 EndsLine(ExportReadWindow.carried tail(firstn(S k)buffer)).
Proof.
 intro Cut;destruct(ExportLastNewline.split buffer k Cut)as[Bound[Byte Rest]].
 exists(tail++firstn k buffer);rewrite ExportReadWindow.carried_append,firstn_last with(default:=0)by assumption.
 rewrite Byte,app_assoc;reflexivity.
Qed.
Theorem complete_lines reads:forall m acc tail eof window rest,Forall EndsLine acc->
 ExportReadWindow.run m acc tail eof reads=Some(window,rest)->Forall EndsLine(ExportReadWindow.buffers window).
Proof.
 induction reads as[|buffer reads IH];intros m acc tail eof window rest Lines;cbn[ExportReadWindow.run];
 destruct(eof||(m<=?length acc));intro Run;try(inversion Run;subst;exact Lines).
 destruct buffer as[|b buffer];[inversion Run;exact Lines|].
 destruct(ExportLastNewline.below(b::buffer)(length(b::buffer)))as[k|]eqn:Cut.
 - eapply IH;[apply Forall_app;split;[exact Lines|constructor;[apply cut;exact Cut|constructor]]|exact Run].
 - eapply IH;[exact Lines|exact Run].
Qed.
Theorem count reads:forall m acc tail eof window rest,length acc<=m->
 ExportReadWindow.run m acc tail eof reads=Some(window,rest)->length(ExportReadWindow.buffers window)<=m.
Proof.
 induction reads as[|buffer reads IH];intros m acc tail eof window rest Count;cbn[ExportReadWindow.run];
 destruct(eof||(m<=?length acc))eqn:Done;intro Run;try(inversion Run;subst;exact Count).
 destruct buffer as[|b buffer];[inversion Run;exact Count|].
 destruct(ExportLastNewline.below(b::buffer)(length(b::buffer)))as[k|]eqn:Cut.
 - apply Bool.orb_false_iff in Done as[_ Bound];apply Nat.leb_gt in Bound.
   eapply IH;[|exact Run];rewrite length_app;cbn[length];lia.
 - eapply IH;[exact Count|exact Run].
Qed.
End ExportReadWindowLines.
Print Assumptions ExportReadWindowLines.complete_lines.
Print Assumptions ExportReadWindowLines.count.
