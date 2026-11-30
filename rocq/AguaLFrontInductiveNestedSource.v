(** Exact source nested-type predicate for any suffix of the stored record
    list, plus finite-word zero comparison at parser-bounded counts. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes X64Words AguaLFrontInductiveCtorCheckArithmetic.
Import ListNotations ScanTypes X64Words AguaLFrontInductiveCtorCheckArithmetic.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveNestedSource.
Definition nestedType record:=negb(Nat.eqb(typeNumNested record)0).
Definition nestedFrom records start:=existsb nestedType(skipn start records).
Lemma suffix_empty A(records:list A)start:(List.length records<=start)%nat->skipn start records=[].
Proof. apply skipn_all2. Qed.
Lemma suffix_current A(records:list A)start record:nth_error records start=Some record->
 skipn start records=record::skipn(Datatypes.S start)records.
Proof.
 revert records;induction start as[|start IH];intros records Found;destruct records as[|head tail];[discriminate| |discriminate|].
 - cbn[nth_error]in Found;injection Found as Same;subst head;reflexivity.
 - cbn[nth_error]in Found;cbn[skipn];exact(IH tail Found).
Qed.
Lemma nested_from_empty records start:(List.length records<=start)%nat->nestedFrom records start=false.
Proof. intro Bound;unfold nestedFrom;rewrite(suffix_empty _ records start Bound);reflexivity. Qed.
Lemma nested_from_current records start record:nth_error records start=Some record->
 nestedFrom records start=orb(nestedType record)(nestedFrom records(Datatypes.S start)).
Proof. intro Found;unfold nestedFrom;rewrite(suffix_current _ records start record Found);reflexivity. Qed.
Lemma bounded_natural_zero value:Z.of_nat value<wordModulus->eqb(W(Z.of_nat value))(W 0)=Nat.eqb value 0.
Proof.
 intro Bound;apply Bool.eq_true_iff_eq;rewrite eqb_spec,Nat.eqb_eq;split.
 - intro Equal;eapply natural_words_equal;[exact Bound|unfold wordModulus;lia|exact Equal].
 - intro Equal;subst value;reflexivity.
Qed.
End AguaLFrontInductiveNestedSource.
Print Assumptions AguaLFrontInductiveNestedSource.nested_from_current.
