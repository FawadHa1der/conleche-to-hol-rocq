(** Good initial entries survive both real and deferred round-zero appends. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax ExportRoundsCounterOrder ExportRoundsEmbedding ExportRoundsSelector
 ExportRoundsKeys ExportRoundsKeysRep ExportRoundsBuilder ExportRoundsChunkTable ExportRoundsZeroReferences.
Import ListNotations ExportRoundsEmbedding ExportRoundsSelector ExportRoundsZeroReferences.
Unset Implicit Arguments.
Module ExportRoundsZeroEntries.
Theorem blank A(Sel:Sel A)P c0 recs:Entries A Sel P c0 recs(ExportRoundsBuilder.blank A)[].
Proof. intros k v Found;destruct k;discriminate. Qed.
Theorem push A(Sel:Sel A)P c0 recs t values id value waiting:
 ExportRoundsBuilder.Inv A t values->Entries A Sel P c0 recs t values->
 (waiting=false->GoodIn P c0 recs id(inject A Sel value))->
 Entries A Sel P c0 recs(ExportRoundsBuilder.push A t id value waiting)(values++[id]).
Proof.
 intros I Old New k v Found Late;destruct I as[Rep Strict Last LateLength SlotLength Slots].
 destruct Rep as[Count Shape];cbn[ExportRoundsBuilder.keys ExportRoundsKeys.count]in Count.
 cbn[ExportRoundsBuilder.push ExportRoundsBuilder.data]in Found.
 cbn[ExportRoundsBuilder.push ExportRoundsBuilder.late]in Late;unfold ExportRoundsChunkTable.byteN in Late.
 assert(Inside:k<length(ExportRoundsBuilder.data t++[value]))by(apply nth_error_Some;rewrite Found;discriminate).
 rewrite length_app in Inside;cbn[length]in Inside.
 destruct(Nat.lt_ge_cases k(length(ExportRoundsBuilder.data t))).
 - rewrite nth_error_app1 in Found by exact H;rewrite app_nth1 in Late by lia;rewrite app_nth1 by lia.
   apply Old;assumption.
 - assert(k=length(ExportRoundsBuilder.data t))by lia;subst k.
   rewrite nth_error_app2 in Found by lia;rewrite Nat.sub_diag in Found;cbn[nth_error]in Found;inversion Found;subst v.
   rewrite<-LateLength,nth_middle in Late;destruct waiting;[contradiction|].
   rewrite Count,nth_middle;apply New;reflexivity.
Qed.
End ExportRoundsZeroEntries.
Print Assumptions ExportRoundsZeroEntries.push.
