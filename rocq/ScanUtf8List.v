(** List view of the pinned library's checked, classified UTF8 decoder.
    Its complete result is the scanner decoder, for arbitrary byte inputs. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Scan ScanUtf8ByteClass ScanUtf8Checked ScanUtf8CheckedRange ScanUtf8Scalar.
Import ListNotations.
Open Scope nat_scope.
Unset Implicit Arguments.
Module ScanUtf8List.
Definition step (l:list nat) : option(nat*nat) :=
  match l with []=>None|a::rest=>
  match ScanUtf8ByteClass.first a with
  | ScanUtf8ByteClass.Invalid=>None
  | ScanUtf8ByteClass.Done=>Some(a,1)
  | ScanUtf8ByteClass.OneMore=>match rest with b::_=>
      option_map(fun cp=>(cp,2))(option_map Z.to_nat(ScanUtf8Checked.assemble2 a b))|_=>None end
  | ScanUtf8ByteClass.TwoMore=>match rest with b::c::_=>
      option_map(fun cp=>(cp,3))(option_map Z.to_nat(ScanUtf8Checked.assemble3 a b c))|_=>None end
  | ScanUtf8ByteClass.ThreeMore=>match rest with b::c::d::_=>
      option_map(fun cp=>(cp,4))(option_map Z.to_nat(ScanUtf8Checked.assemble4 a b c d))|_=>None end
  end end.
Definition resume l r := match r with None=>None|Some(cp,n)=>
  option_map(cons cp)(Scan.decodeUTF8(skipn n l))end.
Lemma range_true lo hi a : lo<=a<=hi -> Scan.inRange lo hi a=true.
Proof. unfold Scan.inRange;rewrite andb_true_iff,!Nat.leb_le;tauto. Qed.
Lemma range_false lo hi a : a<lo \/ hi<a -> Scan.inRange lo hi a=false.
Proof. unfold Scan.inRange;rewrite andb_false_iff,!Nat.leb_gt;tauto. Qed.
Theorem scan_step a rest : Forall(fun c=>c<256)(a::rest) ->
  Scan.decodeUTF8(a::rest)=resume(a::rest)(step(a::rest)).
Proof.
  intro Bytes;inversion Bytes as[|? ? A Tail];subst.
  cbn [step Scan.decodeUTF8];rewrite ScanUtf8ByteClass.first_range by exact A.
  destruct(a<?128)eqn:P;[reflexivity|apply Nat.ltb_ge in P].
  destruct(a<?192)eqn:Q.
  - apply Nat.ltb_lt in Q;rewrite !range_false by lia;reflexivity.
  - apply Nat.ltb_ge in Q;destruct(a<?224)eqn:R.
    + apply Nat.ltb_lt in R;rewrite(range_false 224 239 a),(range_false 240 244 a)by lia.
      destruct rest as[|b tail];[destruct(Scan.inRange 194 223 a);reflexivity|].
      inversion Tail as[|? ? B More];subst.
      rewrite ScanUtf8Scalar.assemble2 by lia.
      destruct(Scan.inRange 194 223 a), (Scan.cont b);reflexivity.
    + apply Nat.ltb_ge in R;rewrite(range_false 194 223 a)by lia.
      destruct(a<?240)eqn:S.
      * apply Nat.ltb_lt in S;rewrite(range_true 224 239 a)by lia.
        destruct rest as[|b tail];[reflexivity|];destruct tail as[|c tail];[reflexivity|].
        inversion Tail as[|? ? B More];subst;inversion More as[|? ? C Last];subst.
        rewrite ScanUtf8Scalar.assemble3 by lia;unfold ScanUtf8CheckedRange.second3.
        destruct((if a=?224 then Scan.inRange 160 191 b else if a=?237 then Scan.inRange 128 159 b else Scan.cont b)&&Scan.cont c);
          reflexivity.
      * apply Nat.ltb_ge in S;rewrite(range_false 224 239 a)by lia.
        destruct(a<?248)eqn:T.
        -- apply Nat.ltb_lt in T;destruct rest as[|b tail];[destruct(Scan.inRange 240 244 a);reflexivity|].
           destruct tail as[|c tail];[destruct(Scan.inRange 240 244 a);reflexivity|].
           destruct tail as[|d tail];[destruct(Scan.inRange 240 244 a);reflexivity|].
           inversion Tail as[|? ? B More];subst;inversion More as[|? ? C Last];subst;
             inversion Last as[|? ? D Final];subst.
           rewrite ScanUtf8Scalar.assemble4 by lia;unfold ScanUtf8CheckedRange.second4.
           destruct(Scan.inRange 240 244 a),
             (if a=?240 then Scan.inRange 144 191 b else if a=?244 then Scan.inRange 128 143 b else Scan.cont b),
             (Scan.cont c),(Scan.cont d);reflexivity.
        -- apply Nat.ltb_ge in T;rewrite(range_false 240 244 a)by lia;reflexivity.
Qed.

Fixpoint decodeFuel fuel l := match fuel with
  | 0=>None
  | S fuel=>match l with []=>Some[]|_=>
      match step l with None=>None|Some(cp,n)=>option_map(cons cp)(decodeFuel fuel(skipn n l))end end
  end.
Definition decode l := decodeFuel(S(List.length l))l.
Lemma step_progress l cp n : step l=Some(cp,n) -> 1<=n<=4 /\ n<=List.length l.
Proof.
  destruct l as[|a rest];[discriminate|];unfold step.
  destruct(ScanUtf8ByteClass.first a);try discriminate.
  - intro H;inversion H;subst;cbn [List.length];lia.
  - destruct rest as[|b rest];[discriminate|].
    destruct(option_map Z.to_nat(ScanUtf8Checked.assemble2 a b));cbn [option_map];
      intro H;inversion H;subst;cbn [List.length];lia.
  - destruct rest as[|b rest];[discriminate|];destruct rest as[|c rest];[discriminate|].
    destruct(option_map Z.to_nat(ScanUtf8Checked.assemble3 a b c));cbn [option_map];
      intro H;inversion H;subst;cbn [List.length];lia.
  - destruct rest as[|b rest];[discriminate|];destruct rest as[|c rest];[discriminate|];
      destruct rest as[|d rest];[discriminate|].
    destruct(option_map Z.to_nat(ScanUtf8Checked.assemble4 a b c d));cbn [option_map];
      intro H;inversion H;subst;cbn [List.length];lia.
Qed.
Lemma bytes_skipn n l : Forall(fun c=>c<256)l -> Forall(fun c=>c<256)(skipn n l).
Proof.
  revert l;induction n as[|n IH];intros l H;[exact H|].
  destruct l as[|c l];[constructor|];inversion H;apply IH;assumption.
Qed.
Theorem decodeFuel_source fuel l : Forall(fun c=>c<256)l -> List.length l<fuel ->
  decodeFuel fuel l=Scan.decodeUTF8 l.
Proof.
  revert l;induction fuel as[|fuel IH];intros l Bytes Fuel;[lia|].
  destruct l as[|a rest];[reflexivity|].
  cbn [decodeFuel];rewrite(scan_step a rest Bytes);unfold resume.
  destruct(step(a::rest))as[[cp n]|]eqn:Step;[|reflexivity].
  rewrite IH;[reflexivity|apply bytes_skipn;exact Bytes|].
  pose proof(step_progress(a::rest)cp n Step);rewrite length_skipn;lia.
Qed.
Theorem source l : Forall(fun c=>c<256)l -> decode l=Scan.decodeUTF8 l.
Proof. intro B;apply decodeFuel_source;[exact B|lia]. Qed.
End ScanUtf8List.
Print Assumptions ScanUtf8List.scan_step.
Print Assumptions ScanUtf8List.source.
