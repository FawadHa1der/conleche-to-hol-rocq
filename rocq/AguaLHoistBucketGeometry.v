(** Bounds and disjointness for the four physical target/head/tail/next
    vectors. The enclosing allocator proof must supply these inequalities. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecordValue AguaLPrepFrontWriteMeaning
 AguaLPrepareUsedMeaning AguaLHoistSourceIndex AguaLHoistIndexWords AguaLHoistNote AguaLHoistBucketMemory.
Import ListNotations X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecordValue AguaLPrepFrontWriteMeaning
 AguaLPrepareUsedMeaning AguaLHoistSourceIndex AguaLHoistIndexWords AguaLHoistNote AguaLHoistBucketMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistBucketGeometry.
Record Workspace m target heads tails next total:Prop:={
 target_heads:U target+U total<=U heads;
 heads_tails:U heads+U total<=U tails;
 tails_next:U tails+U total<=U next;
 next_small:U next+U total<wordModulus;
 next_room:U next+U total<=Z.of_nat(List.length(words m(tier0 200)))
}.
Definition Slice m base total:=U base+U total<wordModulus/\
 U base+U total<=Z.of_nat(List.length(words m(tier0 200))).
Local Opaque U W add sub set64 readWord.
Theorem pair m target heads tails next total left right:
 Workspace m target heads tails next total->U left+U total<=U right->U right<=U next->
 PreparationWorkspace m left right total.
Proof. intros[Target Heads Tails Small Room] Separate Before;unfold PreparationWorkspace;repeat split;lia. Qed.
Theorem slice m target heads tails next total base:
 Workspace m target heads tails next total->U base<=U next->Slice m base total.
Proof. intros[Target Heads Tails Small Room] Before;unfold Slice;split;lia. Qed.
Theorem index_value total index:Z.of_nat index<U total->U(W(Z.of_nat index))=Z.of_nat index.
Proof. apply preparation_index_unsigned. Qed.
Theorem index_room m base total index:Slice m base total->Z.of_nat index<U total->
 bound(add base(W(Z.of_nat index)))(words m(tier0 200))=true.
Proof.
 intros[Small Room] Inside;unfold bound;apply Z.ltb_lt.
 rewrite(preparation_address base(W(Z.of_nat index))total Small)by(rewrite(index_value total index Inside);exact Inside).
 rewrite(index_value total index Inside);lia.
Qed.
Theorem index_distinct base total a b:U base+U total<wordModulus->Z.of_nat a<U total->Z.of_nat b<U total->
 a<>b->add base(W(Z.of_nat a))<>add base(W(Z.of_nat b)).
Proof.
 intros Small A B Different Equal;apply(f_equal U)in Equal.
 rewrite(preparation_address base(W(Z.of_nat a))total Small),(preparation_address base(W(Z.of_nat b))total Small)in Equal
  by(rewrite ?(index_value total a A),?(index_value total b B);assumption).
 rewrite(index_value total a A),(index_value total b B)in Equal;apply Different;lia.
Qed.
Theorem cell base index:bucketCell base(indexWord index)=add base(W(Z.of_nat index)).
Proof. change(AguaLHoistNote.targetAddress base(indexWord index)=add base(W(Z.of_nat index)));apply encoded_address. Qed.
Theorem read_written m base total chosen query value:Slice m base total->
 Z.of_nat chosen<U total->Z.of_nat query<U total->
 readWord(set64 m(tier0 200)(add base(W(Z.of_nat chosen)))value)(tier0 200)(add base(W(Z.of_nat query)))=
 if Nat.eqb query chosen then value else readWord m(tier0 200)(add base(W(Z.of_nat query))).
Proof.
 intros Geometry Chosen Query;destruct(Nat.eqb query chosen)eqn:Same.
 - apply Nat.eqb_eq in Same;subst query;apply read_word_here;exact(index_room m base total chosen Geometry Chosen).
 - apply Nat.eqb_neq in Same;apply read_word_set64_index;apply(index_distinct base total chosen query(proj1 Geometry)Chosen Query);congruence.
Qed.
Theorem write_frame m target heads tails next total address value:
 Workspace m target heads tails next total->Workspace(set64 m(tier0 200)address value)target heads tails next total.
Proof.
 intros[Target Heads Tails Small Room];constructor;try assumption;rewrite size_set64;exact Room.
Qed.
Theorem all_pairs m target heads tails next total:Workspace m target heads tails next total->
 PreparationWorkspace m target heads total/\PreparationWorkspace m target tails total/\PreparationWorkspace m target next total/\
 PreparationWorkspace m heads tails total/\PreparationWorkspace m heads next total/\PreparationWorkspace m tails next total.
Proof.
 intros[Target Heads Tails Small Room];unfold PreparationWorkspace;pose proof(U_range total);repeat split;lia.
Qed.
Theorem all_slices m target heads tails next total:Workspace m target heads tails next total->
 Slice m target total/\Slice m heads total/\Slice m tails total/\Slice m next total.
Proof.
 intros[Target Heads Tails Small Room];unfold Slice;pose proof(U_range total);repeat split;lia.
Qed.
End AguaLHoistBucketGeometry.
Print Assumptions AguaLHoistBucketGeometry.read_written.
