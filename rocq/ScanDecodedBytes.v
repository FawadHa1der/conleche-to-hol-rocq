(** Successful reference UTF8 decoding itself excludes non-byte naturals.
    This discharges the byte premise of library String operations on every
    validated scanner output, independently of how that output was built. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Scan.
Import ListNotations.
Unset Implicit Arguments.
Module ScanDecodedBytes.
Lemma range_byte lo hi b:hi<256->Scan.inRange lo hi b=true->b<256.
Proof. unfold Scan.inRange;rewrite andb_true_iff,!Nat.leb_le;lia. Qed.
Lemma continuation_byte b:Scan.cont b=true->b<256.
Proof. apply range_byte;lia. Qed.
Lemma second3_byte a b:
 (if a=?224 then Scan.inRange 160 191 b else if a=?237 then Scan.inRange 128 159 b else Scan.cont b)=true->b<256.
Proof.
 destruct(a=?224), (a=?237);intro H;
 unfold Scan.cont,Scan.inRange in H;apply andb_true_iff in H as[H J];apply Nat.leb_le in J;lia.
Qed.
Lemma second4_byte a b:
 (if a=?240 then Scan.inRange 144 191 b else if a=?244 then Scan.inRange 128 143 b else Scan.cont b)=true->b<256.
Proof.
 destruct(a=?240), (a=?244);intro H;
 unfold Scan.cont,Scan.inRange in H;apply andb_true_iff in H as[H J];apply Nat.leb_le in J;lia.
Qed.
Theorem decoded:forall b cs,Scan.decodeUTF8 b=Some cs->Forall(fun c=>c<256)b.
Proof.
 fix IH 1;intros[|a rest]cs Dec;[constructor|].
 cbn[Scan.decodeUTF8]in Dec;destruct(a<?128)eqn:A.
 - destruct(Scan.decodeUTF8 rest)as[tail|]eqn:Tail;[|discriminate].
   constructor;[apply Nat.ltb_lt in A;lia|eapply IH;exact Tail].
 - destruct(Scan.inRange 194 223 a)eqn:B.
   + destruct rest as[|b rest];[discriminate|];destruct(Scan.cont b)eqn:C;[|discriminate].
     destruct(Scan.decodeUTF8 rest)as[tail|]eqn:Tail;[|discriminate].
     constructor;[eapply range_byte with(lo:=194)(hi:=223);[lia|exact B]|].
     constructor;[apply continuation_byte;exact C|eapply IH;exact Tail].
   + destruct(Scan.inRange 224 239 a)eqn:C.
     * destruct rest as[|b[|c rest]];try discriminate.
       destruct((if a=?224 then Scan.inRange 160 191 b else if a=?237 then Scan.inRange 128 159 b else Scan.cont b)&&Scan.cont c)eqn:D;[|discriminate].
       apply andb_true_iff in D as[D E].
       destruct(Scan.decodeUTF8 rest)as[tail|]eqn:Tail;[|discriminate].
       constructor;[eapply range_byte with(lo:=224)(hi:=239);[lia|exact C]|].
       constructor;[eapply second3_byte;exact D|].
       constructor;[apply continuation_byte;exact E|eapply IH;exact Tail].
     * destruct(Scan.inRange 240 244 a)eqn:D;[|discriminate].
       destruct rest as[|b[|c[|d rest]]];try discriminate.
       destruct((if a=?240 then Scan.inRange 144 191 b else if a=?244 then Scan.inRange 128 143 b else Scan.cont b)&&Scan.cont c&&Scan.cont d)eqn:E;[|discriminate].
       apply andb_true_iff in E as[E F];apply andb_true_iff in E as[E G].
       destruct(Scan.decodeUTF8 rest)as[tail|]eqn:Tail;[|discriminate].
       constructor;[eapply range_byte with(lo:=240)(hi:=244);[lia|exact D]|].
       constructor;[eapply second4_byte;exact E|].
       constructor;[apply continuation_byte;exact G|].
       constructor;[apply continuation_byte;exact F|eapply IH;exact Tail].
Qed.
Theorem valid b:Scan.validUTF8 b=true->Forall(fun c=>c<256)b.
Proof. unfold Scan.validUTF8;destruct(Scan.decodeUTF8 b)eqn:D;[intro;eapply decoded;exact D|discriminate]. Qed.
End ScanDecodedBytes.
Print Assumptions ScanDecodedBytes.valid.
