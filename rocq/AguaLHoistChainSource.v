(** The actual recursive chain consumes exactly its finite source list.
    The next pointer is justified in the post-write memory, preserving the
    original interpreter's read order. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLHoistSourceIndex AguaLHoistIndexWords
 SourceHoistLinks AguaLHoistBucketMemory AguaLHoistBucketGeometry AguaLHoistBucketState
 AguaLHoistChainLoop AguaLHoistEmissionFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLHoistSourceIndex AguaLHoistIndexWords
 AguaLHoistBucketMemory AguaLHoistBucketState AguaLHoistChainLoop AguaLHoistEmissionFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistChainSource.
Fixpoint copyRows m order out cursor(entries:list nat):mem:=match entries with
 |[]=>m
 |head::rest=>copyRows(chainMemory m order out cursor(indexWord head))order out(add cursor(W 1))rest
 end.
Definition Links m next size links:=forall position,(position<size)%nat->
 readWord m(tier0 200)(add next(W(Z.of_nat position)))=pointer(links position).
Local Opaque U W add set64 readWord.
Theorem trace order next out cursor link before finalCursor after:
 ChainRun order next out cursor link before finalCursor after->forall links slot entries size,
 SourceHoistLinks.Chain links slot entries->Forall(fun node=>(node<size)%nat)entries->
 Capacity before out size->U next+Z.of_nat size<=U out->
 U cursor+Z.of_nat(List.length entries)<=Z.of_nat size->
 link=pointer slot->Links before next size links->
 U finalCursor=U cursor+Z.of_nat(List.length entries)/\after=copyRows before order out cursor entries.
Proof.
 intro Run;induction Run as[cursor m|cursor link before finalCursor after Nonzero Rest IH];
  intros links slot entries size Source Bounds Geometry Separate Cursor Equal Cells.
 - inversion Source as[|head rest SourceRest];subst slot entries.
   + cbn[copyRows List.length];split;[lia|reflexivity].
   + pose proof(Forall_inv Bounds)as Inside.
     assert(Size:Z.of_nat size<wordModulus)by(destruct Geometry as[Small Room];pose proof(U_range out);lia).
     pose proof(encoded_nonzero size head Inside Size)as Nonzero.
     cbn[pointer]in Equal;rewrite <-Equal,X64Words.eqb_refl in Nonzero;discriminate.
 - inversion Source as[|head rest SourceRest];subst slot entries.
   + exfalso;apply Nonzero;exact Equal.
   + pose proof(Forall_inv Bounds)as Inside;pose proof(Forall_inv_tail Bounds)as Tail.
     cbn[pointer]in Equal;subst link.
     assert(Size:Z.of_nat size<wordModulus)by(destruct Geometry as[Small Room];pose proof(U_range out);lia).
     assert(Active:U cursor<Z.of_nat size)by(cbn[List.length]in Cursor;rewrite Nat2Z.inj_succ in Cursor;lia).
     assert(Next:readWord(chainMemory before order out cursor(indexWord head))(tier0 200)(bucketCell next(indexWord head))=pointer(links head)).
     { unfold chainMemory;rewrite(AguaLHoistBucketGeometry.cell next head).
       rewrite(input_retained before out size cursor _ next head Geometry Active Separate Inside);exact(Cells head Inside). }
     assert(NewCells:Links(chainMemory before order out cursor(indexWord head))next size links).
     { intros position Position;unfold chainMemory.
       rewrite(input_retained before out size cursor _ next position Geometry Active Separate Position);exact(Cells position Position). }
     assert(NewGeometry:Capacity(chainMemory before order out cursor(indexWord head))out size).
     { unfold chainMemory;apply capacity_write;exact Geometry. }
     assert(NewCursor:U(add cursor(W 1))+Z.of_nat(List.length rest)<=Z.of_nat size).
     { rewrite(next_cursor size cursor Active Size);cbn[List.length]in Cursor;rewrite Nat2Z.inj_succ in Cursor;lia. }
     destruct(IH links(links head)rest size SourceRest Tail NewGeometry Separate NewCursor Next NewCells)as[Final After].
     split.
     * rewrite(next_cursor size cursor Active Size)in Final;cbn[List.length];rewrite Nat2Z.inj_succ;lia.
     * exact After.
Qed.
End AguaLHoistChainSource.
Print Assumptions AguaLHoistChainSource.trace.
