(** Exact physical append shapes after decoding the original one-based
    pointers. These lemmas retain the real previous-tail write. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLHoistSourceIndex AguaLHoistIndexWords
 AguaLPrepFrontWriteMeaning AguaLHoistBucketMemory AguaLHoistBucketGeometry.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLHoistSourceIndex AguaLHoistIndexWords AguaLHoistBucketMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistBucketWrite.
Definition put m base position value:=set64 m(tier0 200)(add base(W(Z.of_nat position)))value.
Local Opaque U W add sub eqb set64 readWord.
Theorem empty_shape m heads tails next added position:
 readWord m(tier0 200)(add heads(W(Z.of_nat position)))=W 0->
 appendMemory m heads tails next(W(Z.of_nat added))(indexWord position)=
 put(put m heads position(indexWord added))tails position(indexWord added).
Proof.
 intro Head;unfold appendMemory;rewrite AguaLHoistBucketGeometry.cell,Head,X64Words.eqb_refl.
 rewrite AguaLHoistBucketGeometry.cell,<-encoded_add;reflexivity.
Qed.
Theorem nonempty_shape m heads tails next added position previous:
 eqb(readWord m(tier0 200)(add heads(W(Z.of_nat position))))(W 0)=false->
 readWord m(tier0 200)(add tails(W(Z.of_nat position)))=indexWord previous->
 appendMemory m heads tails next(W(Z.of_nat added))(indexWord position)=
 put(put m next previous(indexWord added))tails position(indexWord added).
Proof.
 intros Head Tail;unfold appendMemory;rewrite AguaLHoistBucketGeometry.cell,Head.
 rewrite !AguaLHoistBucketGeometry.cell,Tail,AguaLHoistBucketGeometry.cell,<-encoded_add;reflexivity.
Qed.
Theorem geometry m target heads tails next total index:
 AguaLHoistBucketGeometry.Workspace m target heads tails next total->
 AguaLHoistBucketGeometry.Workspace(bucketMemory m target heads tails next index)target heads tails next total.
Proof.
 intro Geometry;unfold bucketMemory;destruct(eqb(readWord m(tier0 200)(add target index))(W 0));[exact Geometry|].
 unfold appendMemory;destruct(eqb(readWord m(tier0 200)(bucketCell heads(readWord m(tier0 200)(add target index))))(W 0));
 apply AguaLHoistBucketGeometry.write_frame,AguaLHoistBucketGeometry.write_frame;exact Geometry.
Qed.
Theorem put_read m base total chosen query value:AguaLHoistBucketGeometry.Slice m base total->
 Z.of_nat chosen<U total->Z.of_nat query<U total->
 readWord(put m base chosen value)(tier0 200)(add base(W(Z.of_nat query)))=
 if Nat.eqb query chosen then value else readWord m(tier0 200)(add base(W(Z.of_nat query))).
Proof. unfold put;apply AguaLHoistBucketGeometry.read_written. Qed.
Theorem put_later m earlier later total chosen query value:
 AguaLPrepFrontWriteMeaning.PreparationWorkspace m earlier later total->
 Z.of_nat chosen<U total->Z.of_nat query<U total->
 readWord(put m earlier chosen value)(tier0 200)(add later(W(Z.of_nat query)))=
 readWord m(tier0 200)(add later(W(Z.of_nat query))).
Proof.
 intros Geometry Chosen Query;unfold put;apply read_word_set64_index.
 apply(AguaLPrepFrontWriteMeaning.preparation_addresses m earlier later total(W(Z.of_nat chosen))(W(Z.of_nat query))Geometry).
 - rewrite(AguaLHoistBucketGeometry.index_value total chosen Chosen);exact Chosen.
 - rewrite(AguaLHoistBucketGeometry.index_value total query Query);exact Query.
Qed.
Theorem put_earlier m earlier later total chosen query value:
 AguaLPrepFrontWriteMeaning.PreparationWorkspace m earlier later total->
 Z.of_nat chosen<U total->Z.of_nat query<U total->
 readWord(put m later chosen value)(tier0 200)(add earlier(W(Z.of_nat query)))=
 readWord m(tier0 200)(add earlier(W(Z.of_nat query))).
Proof.
 intros Geometry Chosen Query;unfold put;apply read_word_set64_index;intro Equal.
 apply(AguaLPrepFrontWriteMeaning.preparation_addresses m earlier later total(W(Z.of_nat query))(W(Z.of_nat chosen))Geometry
  ltac:(rewrite(AguaLHoistBucketGeometry.index_value total query Query);exact Query)
  ltac:(rewrite(AguaLHoistBucketGeometry.index_value total chosen Chosen);exact Chosen));symmetry;exact Equal.
Qed.
End AguaLHoistBucketWrite.
Print Assumptions AguaLHoistBucketWrite.nonempty_shape.
