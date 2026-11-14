(** A successful byte decoder produces only Unicode scalars; together with
    the encoding roundtrip this supplies the source String storage witness. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Scan ScanUtf8ByteClass ScanUtf8Assembly ScanUtf8Checked ScanUtf8List ScanUtf8Size ScanDecodedBytes ScanUtf8Roundtrip.
Import ListNotations.
Open Scope nat_scope.
Unset Implicit Arguments.
Module ScanDecodedScalars.
Lemma no_surrogate3 a b c cp:ScanUtf8Checked.assemble3 a b c=Some cp->
 (cp<55296 \/ 57343<cp)%Z.
Proof.
 unfold ScanUtf8Checked.assemble3.
 destruct(ScanUtf8ByteClass.invalidContinuation b||ScanUtf8ByteClass.invalidContinuation c);[discriminate|].
 destruct(ScanUtf8Assembly.assemble3 a b c<?2048)%Z;[discriminate|].
 destruct((55296<=?ScanUtf8Assembly.assemble3 a b c)&&(ScanUtf8Assembly.assemble3 a b c<=?57343))%Z eqn:E;[discriminate|].
 intro H;inversion H;subst cp;apply andb_false_iff in E;rewrite !Z.leb_gt in E;lia.
Qed.
Theorem step a rest cp n:a<256->ScanUtf8List.step(a::rest)=Some(cp,n)->ScanUtf8Roundtrip.Scalar cp.
Proof.
 intro Byte;unfold ScanUtf8List.step;destruct(ScanUtf8ByteClass.first a)eqn:Class;try discriminate.
 - intro H;inversion H;subst cp n;unfold ScanUtf8Roundtrip.Scalar.
   rewrite ScanUtf8ByteClass.first_range in Class by assumption.
   destruct(a<?128)eqn:A;[apply Nat.ltb_lt in A;lia|].
   destruct(a<?192),(a<?224),(a<?240),(a<?248);discriminate.
 - destruct rest as[|b rest];[discriminate|].
   destruct(ScanUtf8Checked.assemble2 a b)as[z|]eqn:D;cbn[option_map];[|discriminate].
   intro H;inversion H;subst cp n;pose proof(ScanUtf8Size.bounds2 a b z D)as Bounds.
   unfold ScanUtf8Roundtrip.Scalar;rewrite Z2Nat.id by lia;lia.
 - destruct rest as[|b[|c rest]];try discriminate.
   destruct(ScanUtf8Checked.assemble3 a b c)as[z|]eqn:D;cbn[option_map];[|discriminate].
   intro H;inversion H;subst cp n;pose proof(ScanUtf8Size.bounds3 a b c z D)as Bounds.
   pose proof(no_surrogate3 a b c z D)as Surrogate.
   unfold ScanUtf8Roundtrip.Scalar;rewrite Z2Nat.id by lia;lia.
 - destruct rest as[|b[|c[|d rest]]];try discriminate.
   destruct(ScanUtf8Checked.assemble4 a b c d)as[z|]eqn:D;cbn[option_map];[|discriminate].
   intro H;inversion H;subst cp n;pose proof(ScanUtf8Size.bounds4 a b c d z D)as Bounds.
   unfold ScanUtf8Roundtrip.Scalar;rewrite Z2Nat.id by lia;lia.
Qed.
Lemma fuel_scalars fuel bytes cs:Forall(fun c=>c<256)bytes->
 ScanUtf8List.decodeFuel fuel bytes=Some cs->Forall ScanUtf8Roundtrip.Scalar cs.
Proof.
 revert bytes cs;induction fuel as[|fuel IH];intros bytes cs Bytes Run;[discriminate|].
 destruct bytes as[|a rest];[inversion Run;constructor|].
 cbn[ScanUtf8List.decodeFuel]in Run.
 destruct(ScanUtf8List.step(a::rest))as[[cp n]|]eqn:Step;[|discriminate].
 destruct(ScanUtf8List.decodeFuel fuel(skipn n(a::rest)))as[tail|]eqn:Tail;[|discriminate].
 inversion Run;subst cs;constructor.
 - apply(step a rest cp n);[inversion Bytes;assumption|exact Step].
 - eapply IH;[apply ScanUtf8List.bytes_skipn;exact Bytes|exact Tail].
Qed.
Theorem decoded bytes cs:Scan.decodeUTF8 bytes=Some cs->Forall ScanUtf8Roundtrip.Scalar cs.
Proof.
 intro Dec;pose proof(ScanDecodedBytes.decoded bytes cs Dec)as Bytes.
 rewrite <-ScanUtf8List.source in Dec by assumption.
 eapply fuel_scalars;[exact Bytes|exact Dec].
Qed.
End ScanDecodedScalars.
Print Assumptions ScanDecodedScalars.decoded.
