(** Exact decoder concatenation at a byte that cannot continue a preceding
    character. Invalid/truncated left fragments cannot cross this boundary. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Scan ScanUtf8List.
Import ListNotations.
Unset Implicit Arguments.
Module ScanUtf8Boundary.
Definition Boundary bytes:=match bytes with[]=>True|b::_=>Scan.cont b=false end.
Definition join (left right:option(list nat)):=match left,right with
 |Some xs,Some ys=>Some(xs++ys)|_,_=>None end.
Lemma join_cons c left right:join(option_map(cons c)left)right=option_map(cons c)(join left right).
Proof. destruct left,right;reflexivity. Qed.
Lemma second3_cont a b:
 (if a=?224 then Scan.inRange 160 191 b else if a=?237 then Scan.inRange 128 159 b else Scan.cont b)=true->Scan.cont b=true.
Proof.
 destruct(a=?224),(a=?237);intro H;try exact H;
 unfold Scan.inRange in H;apply andb_true_iff in H as[Lo Hi];
 apply Nat.leb_le in Lo,Hi;unfold Scan.cont;apply ScanUtf8List.range_true;lia.
Qed.
Lemma second4_cont a b:
 (if a=?240 then Scan.inRange 144 191 b else if a=?244 then Scan.inRange 128 143 b else Scan.cont b)=true->Scan.cont b=true.
Proof.
 destruct(a=?240),(a=?244);intro H;try exact H;
 unfold Scan.inRange in H;apply andb_true_iff in H as[Lo Hi];
 apply Nat.leb_le in Lo,Hi;unfold Scan.cont;apply ScanUtf8List.range_true;lia.
Qed.
Lemma second3_false a b:Scan.cont b=false->
 (if a=?224 then Scan.inRange 160 191 b else if a=?237 then Scan.inRange 128 159 b else Scan.cont b)=false.
Proof. intro H;apply Bool.not_true_is_false;intro E;apply second3_cont in E;congruence. Qed.
Lemma second4_false a b:Scan.cont b=false->
 (if a=?240 then Scan.inRange 144 191 b else if a=?244 then Scan.inRange 128 143 b else Scan.cont b)=false.
Proof. intro H;apply Bool.not_true_is_false;intro E;apply second4_cont in E;congruence. Qed.
Theorem decode_append:forall left right,Boundary right->
 Scan.decodeUTF8(left++right)=join(Scan.decodeUTF8 left)(Scan.decodeUTF8 right).
Proof.
 fix IH 1;intros[|a rest]right Bound.
 - cbn[app Scan.decodeUTF8];destruct(Scan.decodeUTF8 right);reflexivity.
 - cbn[app Scan.decodeUTF8];destruct(a<?128).
   + rewrite IH by assumption;apply eq_sym;apply join_cons.
   + destruct(Scan.inRange 194 223 a).
     * destruct rest as[|b rest];cbn[app].
       -- destruct right as[|b right];[reflexivity|];cbn[Boundary]in Bound;rewrite Bound;reflexivity.
       -- destruct(Scan.cont b);[rewrite IH by assumption;apply eq_sym;apply join_cons|reflexivity].
     * destruct(Scan.inRange 224 239 a).
       -- destruct rest as[|b[|c rest]];cbn[app].
          ++ destruct right as[|b[|c right]];try reflexivity.
             cbn[Boundary]in Bound;rewrite(second3_false a b Bound);reflexivity.
          ++ destruct right as[|c right];[reflexivity|].
             cbn[Boundary]in Bound;rewrite Bound,andb_false_r;reflexivity.
          ++ destruct((if a=?224 then Scan.inRange 160 191 b else if a=?237 then Scan.inRange 128 159 b else Scan.cont b)&&Scan.cont c);
               [rewrite IH by assumption;apply eq_sym;apply join_cons|reflexivity].
       -- destruct(Scan.inRange 240 244 a);[|reflexivity].
          destruct rest as[|b[|c[|d rest]]];cbn[app].
          ++ destruct right as[|b[|c[|d right]]];try reflexivity.
             cbn[Boundary]in Bound;rewrite(second4_false a b Bound);reflexivity.
          ++ destruct right as[|c[|d right]];try reflexivity.
             cbn[Boundary]in Bound;rewrite Bound,andb_false_r;reflexivity.
          ++ destruct right as[|d right];[reflexivity|].
             cbn[Boundary]in Bound;rewrite Bound,andb_false_r;reflexivity.
          ++ destruct((if a=?240 then Scan.inRange 144 191 b else if a=?244 then Scan.inRange 128 143 b else Scan.cont b)&&Scan.cont c&&Scan.cont d);
               [rewrite IH by assumption;apply eq_sym;apply join_cons|reflexivity].
Qed.
Theorem valid_append left right:Boundary right->
 Scan.validUTF8(left++right)=Scan.validUTF8 left&&Scan.validUTF8 right.
Proof.
 intro B;unfold Scan.validUTF8;rewrite decode_append by assumption.
 destruct(Scan.decodeUTF8 left),(Scan.decodeUTF8 right);reflexivity.
Qed.
Theorem encoded_start n tail:Boundary(Scan.utf8Of n++tail).
Proof.
 unfold Scan.utf8Of;destruct(n<?128)eqn:A;
   [apply Nat.ltb_lt in A|apply Nat.ltb_ge in A].
 - cbn[app Boundary];unfold Scan.cont;apply ScanUtf8List.range_false;lia.
 - destruct(n<?2048), (n<?65536);cbn[app Boundary];unfold Scan.cont;
     apply ScanUtf8List.range_false;lia.
Qed.
End ScanUtf8Boundary.
Print Assumptions ScanUtf8Boundary.decode_append.
Print Assumptions ScanUtf8Boundary.valid_append.
