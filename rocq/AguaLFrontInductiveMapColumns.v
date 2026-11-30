(** The map's ID-column and numeric-range premises follow from the actual
    parsed physical type and constructor records. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes X64Words AguaL AguaLArenaMemory
 AguaLFrontInductiveMapFields AguaLFrontInductiveTypeStored AguaLFrontInductiveCtorStored AguaLFrontInductiveTypeVector AguaLFrontInductiveCtorVector
 AguaLFrontInductiveRecTraversalSource AguaLFrontInductiveCtorCheckArithmetic.
Import ListNotations ScanTypes X64Words AguaL AguaLArenaMemory
 AguaLFrontInductiveMapFields AguaLFrontInductiveTypeStored AguaLFrontInductiveCtorStored AguaLFrontInductiveTypeVector AguaLFrontInductiveCtorVector
 AguaLFrontInductiveRecTraversalSource AguaLFrontInductiveCtorCheckArithmetic.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveMapColumns.
Local Opaque U W add mul.
Lemma map_fields_rows{A}m base stride offset(rows:list A)(field:A->nat):
 (forall index record,nth_error rows index=Some record->
 readWord m(tier0 70)(add(add base(mul stride(W(Z.of_nat index))))offset)=W(Z.of_nat(field record))/\Z.of_nat(field record)<wordModulus)->
 MapFields m base stride offset(map field rows).
Proof.
 intro Fields;split.
 - rewrite Forall_forall;intros id Member;apply in_map_iff in Member as[record[<- Member]].
   destruct(In_nth_error rows record Member)as[index Found];exact(proj2(Fields index record Found)).
 - intros index id Found;rewrite nth_error_map in Found.
   destruct(nth_error rows index)as[record|]eqn:Record;cbn in Found;[|discriminate].
   injection Found as <-;exact(proj1(Fields index record Record)).
Qed.
Theorem type_name_column m base records:TypeVector m base records->
 MapFields m base(W 11)(W 0)(map(fun record=>cvName(typeCV record))records).
Proof.
 intro Vector;apply map_fields_rows;intros index record Found.
 destruct(Vector index record Found)as[Owned Stored];rewrite type_address_word.
 exact(Stored 6%nat ltac:(lia)).
Qed.
Theorem type_expression_column m base records:TypeVector m base records->
 MapFields m base(W 11)(W 2)(map(fun record=>cvType(typeCV record))records).
Proof.
 intro Vector;apply map_fields_rows;intros index record Found.
 destruct(Vector index record Found)as[Owned Stored];rewrite type_address_word.
 exact(Stored 10%nat ltac:(lia)).
Qed.
Theorem ctor_name_column m base records:CtorVector m base records->
 MapFields m base(W 10)(W 0)(map(fun record=>cvName(ctorCV record))records).
Proof.
 intro Vector;apply map_fields_rows;intros index record Found.
 destruct(Vector index record Found)as[Owned Stored];rewrite ctor_address_word.
 exact(Stored 4%nat ltac:(lia)).
Qed.
End AguaLFrontInductiveMapColumns.
Print Assumptions AguaLFrontInductiveMapColumns.type_expression_column.
Print Assumptions AguaLFrontInductiveMapColumns.ctor_name_column.
