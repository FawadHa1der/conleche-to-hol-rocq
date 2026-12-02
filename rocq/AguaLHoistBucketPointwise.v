(** The real append stores have exact pointwise effects on all four
    disjoint arrays. This is the physical side of the source-prefix update. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLHoistSourceIndex
 AguaLHoistBucketMemory AguaLHoistBucketGeometry AguaLHoistBucketWrite.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLHoistSourceIndex AguaLHoistBucketMemory
 AguaLHoistBucketGeometry AguaLHoistBucketWrite.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistBucketPointwise.
Local Opaque U W add set64 readWord.
Theorem empty_reads m target heads tails next total added position:
 Workspace m target heads tails next total->Z.of_nat position<U total->
 readWord m(tier0 200)(add heads(W(Z.of_nat position)))=W 0->forall query,Z.of_nat query<U total->
 let after:=appendMemory m heads tails next(W(Z.of_nat added))(indexWord position)in
 readWord after(tier0 200)(add target(W(Z.of_nat query)))=readWord m(tier0 200)(add target(W(Z.of_nat query)))/\
 readWord after(tier0 200)(add heads(W(Z.of_nat query)))=
  (if Nat.eqb query position then indexWord added else readWord m(tier0 200)(add heads(W(Z.of_nat query))))/\
 readWord after(tier0 200)(add tails(W(Z.of_nat query)))=
  (if Nat.eqb query position then indexWord added else readWord m(tier0 200)(add tails(W(Z.of_nat query))))/\
 readWord after(tier0 200)(add next(W(Z.of_nat query)))=readWord m(tier0 200)(add next(W(Z.of_nat query))).
Proof.
 intros Geometry Position Head query Query;cbn zeta.
 rewrite(empty_shape m heads tails next added position Head).
 assert(Middle:Workspace(put m heads position(indexWord added))target heads tails next total).
 { unfold put;apply write_frame;exact Geometry. }
 destruct(all_pairs m target heads tails next total Geometry)as[TH[TT[TN[HT[HN TNxt]]]]].
 destruct(all_pairs(put m heads position(indexWord added))target heads tails next total Middle)as[THm[TTm[TNm[HTm[HNm TNxtm]]]]].
 destruct(all_slices m target heads tails next total Geometry)as[ST[SH[STail SN]]].
 destruct(all_slices(put m heads position(indexWord added))target heads tails next total Middle)as[STm[SHm[STailm SNm]]].
 split;[|split;[|split]].
 - rewrite(put_earlier(put m heads position(indexWord added))target tails total position query(indexWord added)TTm Position Query).
   exact(put_earlier m target heads total position query(indexWord added)TH Position Query).
 - rewrite(put_earlier(put m heads position(indexWord added))heads tails total position query(indexWord added)HTm Position Query).
   exact(put_read m heads total position query(indexWord added)SH Position Query).
 - rewrite(put_read(put m heads position(indexWord added))tails total position query(indexWord added)STailm Position Query).
   rewrite(put_later m heads tails total position query(indexWord added)HT Position Query);reflexivity.
 - rewrite(put_later(put m heads position(indexWord added))tails next total position query(indexWord added)TNxtm Position Query).
   exact(put_later m heads next total position query(indexWord added)HN Position Query).
Qed.
Theorem nonempty_reads m target heads tails next total added position previous:
 Workspace m target heads tails next total->Z.of_nat position<U total->Z.of_nat previous<U total->
 eqb(readWord m(tier0 200)(add heads(W(Z.of_nat position))))(W 0)=false->
 readWord m(tier0 200)(add tails(W(Z.of_nat position)))=indexWord previous->forall query,Z.of_nat query<U total->
 let after:=appendMemory m heads tails next(W(Z.of_nat added))(indexWord position)in
 readWord after(tier0 200)(add target(W(Z.of_nat query)))=readWord m(tier0 200)(add target(W(Z.of_nat query)))/\
 readWord after(tier0 200)(add heads(W(Z.of_nat query)))=readWord m(tier0 200)(add heads(W(Z.of_nat query)))/\
 readWord after(tier0 200)(add tails(W(Z.of_nat query)))=
  (if Nat.eqb query position then indexWord added else readWord m(tier0 200)(add tails(W(Z.of_nat query))))/\
 readWord after(tier0 200)(add next(W(Z.of_nat query)))=
  (if Nat.eqb query previous then indexWord added else readWord m(tier0 200)(add next(W(Z.of_nat query)))).
Proof.
 intros Geometry Position Previous Head Tail query Query;cbn zeta.
 rewrite(nonempty_shape m heads tails next added position previous Head Tail).
 assert(Middle:Workspace(put m next previous(indexWord added))target heads tails next total).
 { unfold put;apply write_frame;exact Geometry. }
 destruct(all_pairs m target heads tails next total Geometry)as[TH[TT[TN[HT[HN TNxt]]]]].
 destruct(all_pairs(put m next previous(indexWord added))target heads tails next total Middle)as[THm[TTm[TNm[HTm[HNm TNxtm]]]]].
 destruct(all_slices m target heads tails next total Geometry)as[ST[SH[STail SN]]].
 destruct(all_slices(put m next previous(indexWord added))target heads tails next total Middle)as[STm[SHm[STailm SNm]]].
 split;[|split;[|split]].
 - rewrite(put_earlier(put m next previous(indexWord added))target tails total position query(indexWord added)TTm Position Query).
   exact(put_earlier m target next total previous query(indexWord added)TN Previous Query).
 - rewrite(put_earlier(put m next previous(indexWord added))heads tails total position query(indexWord added)HTm Position Query).
   exact(put_earlier m heads next total previous query(indexWord added)HN Previous Query).
 - rewrite(put_read(put m next previous(indexWord added))tails total position query(indexWord added)STailm Position Query).
   rewrite(put_earlier m tails next total previous query(indexWord added)TNxt Previous Query);reflexivity.
 - rewrite(put_later(put m next previous(indexWord added))tails next total position query(indexWord added)TNxtm Position Query).
   exact(put_read m next total previous query(indexWord added)SN Previous Query).
Qed.
End AguaLHoistBucketPointwise.
Print Assumptions AguaLHoistBucketPointwise.empty_reads.
Print Assumptions AguaLHoistBucketPointwise.nonempty_reads.
