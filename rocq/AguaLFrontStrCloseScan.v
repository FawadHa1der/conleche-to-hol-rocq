(** Exact literal closing-quote class and maximal safe plain run skipped
    by the optimized scanner: only control, quote or backslash stops it. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontInputSlice
  AguaLFrontEscapeRun AguaLFrontEscapeRunFacts AguaLFrontStrCloseCode.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontInputSlice
  AguaLFrontEscapeRun AguaLFrontEscapeRunFacts AguaLFrontStrCloseCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontStrCloseScan.
Definition closeStop b:=(UB b<?32)||(UB b=?34)||(UB b=?92).
Fixpoint closePlainCount input:=match input with
  | []=>O|b::rest=>if closeStop b then O else Datatypes.S(closePlainCount rest)end.
Local Opaque word byte U W B UB.
Lemma close_class_byte b : getD(B 0)stringCloseClasses(UB b)=if closeStop b then B 1 else B 0.
Proof.
  replace(UB b)with(Z.of_nat(Z.to_nat(UB b)))at 1 by(rewrite Z2Nat.id by apply(UB_range _);reflexivity).
  rewrite getD_natural;unfold stringCloseClasses.
  rewrite(@nth_indep byte(map(fun n=>if Nat.ltb n 32||Nat.eqb n 34||Nat.eqb n 92 then B 1 else B 0)(seq 0 256))
    (Z.to_nat(UB b))(B 0)(B 1))by(rewrite length_map,length_seq;pose proof(UB_range b);lia).
  transitivity ((fun n=>if Nat.ltb n 32||Nat.eqb n 34||Nat.eqb n 92 then B 1 else B 0)
    (nth (Z.to_nat(UB b)) (seq 0 256) 0%nat)).
  { exact (@map_nth nat byte(fun n=>if Nat.ltb n 32||Nat.eqb n 34||Nat.eqb n 92 then B 1 else B 0)
    (seq 0 256)0%nat(Z.to_nat(UB b))). }
  rewrite seq_nth by(pose proof(UB_range b);lia);unfold closeStop.
  change ((if Nat.ltb (Z.to_nat(UB b)) 32 || Nat.eqb (Z.to_nat(UB b)) 34 || Nat.eqb (Z.to_nat(UB b)) 92 then B 1 else B 0)=
    (if (UB b<?32)||(UB b=?34)||(UB b=?92) then B 1 else B 0)).
  assert(Low:Nat.ltb(Z.to_nat(UB b))32=Z.ltb(UB b)32).
  { destruct(Nat.ltb(Z.to_nat(UB b))32)eqn:N,(UB b<?32)eqn:Z;try reflexivity;
      apply Nat.ltb_lt in N||apply Nat.ltb_ge in N;apply Z.ltb_lt in Z||apply Z.ltb_ge in Z;pose proof(UB_range b);lia. }
  assert(Eq:forall n,(0<=n)%Z -> Nat.eqb(Z.to_nat(UB b))(Z.to_nat n)=Z.eqb(UB b)n).
  { intros n Nonnegative;destruct(Nat.eqb(Z.to_nat(UB b))(Z.to_nat n))eqn:N,(UB b=?n)eqn:Z;try reflexivity;
      apply Nat.eqb_eq in N||apply Nat.eqb_neq in N;apply Z.eqb_eq in Z||apply Z.eqb_neq in Z;pose proof(UB_range b);lia. }
  assert(E34:Nat.eqb (Z.to_nat(UB b)) 34=Z.eqb (UB b) 34)by exact(Eq 34 ltac:(lia)).
  assert(E92:Nat.eqb (Z.to_nat(UB b)) 92=Z.eqb (UB b) 92)by exact(Eq 92 ltac:(lia)).
  rewrite Low,E34,E92;reflexivity.
Qed.
Lemma close_class_zero b : (UB(getD(B 0)stringCloseClasses(UB b))=?0)=negb(closeStop b).
Proof. rewrite close_class_byte;destruct(closeStop b);reflexivity. Qed.
Lemma close_plain_length input : (closePlainCount input<=List.length input)%nat.
Proof. induction input;cbn[closePlainCount List.length];[lia|destruct(closeStop a);lia]. Qed.
Lemma close_plain_prefix input : Forall(fun b=>32<=UB b /\ UB b<>34 /\ UB b<>92)(firstn(closePlainCount input)input).
Proof.
  induction input as[|b rest IH];[constructor|].
  cbn[closePlainCount];destruct(closeStop b)eqn:Stop;[constructor|].
  cbn[firstn];constructor;[|exact IH].
  unfold closeStop in Stop;repeat rewrite orb_false_iff in Stop;destruct Stop as[[Low Quote]Slash].
  apply Z.ltb_ge in Low;apply Z.eqb_neq in Quote,Slash;auto.
Qed.
Lemma close_plain_stop input : (closePlainCount input<List.length input)%nat ->
  closeStop(nth(closePlainCount input)input(B 0))=true.
Proof.
  induction input as[|b rest IH];[cbn;lia|].
  cbn[closePlainCount];destruct(closeStop b)eqn:Stop;[intro Inside;exact Stop|].
  cbn[List.length nth];intro Inside;apply IH;lia.
Qed.
Theorem close_scan_tail input i ending : i<=ending -> scanTail input stringCloseClasses i ending=
  i+Z.of_nat(closePlainCount(firstn(Z.to_nat(ending-i))input)).
Proof.
  revert i;induction input as[|b rest IH];intros i Order.
  - rewrite firstn_nil;cbn[scanTail closePlainCount];lia.
  - cbn[scanTail];destruct(i<?ending)eqn:Before.
    + apply Z.ltb_lt in Before.
      assert(Length:Z.to_nat(ending-i)=Datatypes.S(Z.to_nat(ending-(i+1))))by lia.
      rewrite Length;cbn[firstn closePlainCount];rewrite close_class_zero.
      destruct(closeStop b);cbn[negb];[lia|rewrite IH by lia;rewrite Nat2Z.inj_succ;lia].
    + apply Z.ltb_ge in Before;assert(Eq:ending-i=0)by lia;rewrite Eq;change(Z.to_nat 0)with 0%nat;cbn[firstn closePlainCount];lia.
Qed.
Theorem close_scan_count m ending index : U index<=U ending ->
  U(escapeScan m stringCloseClasses ending index)=U index+Z.of_nat(closePlainCount(frontSlice m ending index)).
Proof. intro Order;rewrite escape_scan_unsigned by exact Order;unfold scanN;apply close_scan_tail;exact Order. Qed.
Print Assumptions close_scan_count.
End AguaLFrontStrCloseScan.
