(** The source-shaped byte-list parser from Verify/Frontend/Lines.lean.
    Unlike ExportC.parseLines, this reads the remaining byte stream directly;
    it does not split off a newline before calling the recognizer. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Frontend ScanTypes Scan ExportC ExportLocated ExportFastDriver.
Import ListNotations ScanTypes.
Unset Implicit Arguments.
Module ExportByteLines.
Definition scanError(input:Bytes)(number:nat)(tag:ErrTag)(rest:Bytes):ExportLocated.Failure:=
 ExportLocated.Located number(Some(length input-length rest))(ExportC.ScanFailure tag rest).
Fixpoint parseFuel(fuel:nat)(st:StateD)(input:Bytes)(number:nat):ExportLocated.Result StateD:=
 match fuel with
 |0=>inl(ExportLocated.Located(S number)None(ExportC.ScanFailure noProgress input))
 |S fuel=>match Scan.naiveLine input with
   |err tag rest=>inl(scanError input(S number)tag rest)
   |ok(record,next) _=>match ExportFastDriver.applyRecord st(S number)record with
     |inl reason=>inl reason|inr st'=>match next with
       |None=>inr st'|Some rest=>if length rest<?length input then parseFuel fuel st' rest(S number)
         else inl(ExportLocated.Located(S number)None(ExportC.ScanFailure noProgress input))end end end end.
Definition parseLines st input number:=parseFuel(S(length input))st input number.
Theorem fuel_irrelevant:forall fuel1 fuel2 st input number,
 length input<fuel1->length input<fuel2->parseFuel fuel1 st input number=parseFuel fuel2 st input number.
Proof.
 induction fuel1 as[|fuel1 ih];intros fuel2 st input number enough1 enough2;[lia|].
 destruct fuel2 as[|fuel2];[lia|];cbn[parseFuel].
 destruct(Scan.naiveLine input)as[[record[next|]]suffix|tag suffix];try reflexivity;
 destruct(ExportFastDriver.applyRecord st(S number)record)as[reason|nextst];try reflexivity.
 destruct(length next<?length input)eqn:advance;[|reflexivity];apply Nat.ltb_lt in advance;apply ih;lia.
Qed.
Theorem source:forall st input number,
 parseLines st input number=match Scan.naiveLine input with
   |err tag rest=>inl(scanError input(S number)tag rest)
   |ok(record,next) _=>match ExportFastDriver.applyRecord st(S number)record with
     |inl reason=>inl reason|inr st'=>match next with
       |None=>inr st'|Some rest=>if length rest<?length input then parseLines st' rest(S number)
         else inl(ExportLocated.Located(S number)None(ExportC.ScanFailure noProgress input))end end end.
Proof.
 intros st input number;unfold parseLines at 1;cbn[parseFuel].
 destruct(Scan.naiveLine input)as[[record[next|]]suffix|tag suffix];try reflexivity;
 destruct(ExportFastDriver.applyRecord st(S number)record)as[reason|nextst];try reflexivity.
 destruct(length next<?length input)eqn:advance;[|reflexivity];apply Nat.ltb_lt in advance;apply fuel_irrelevant;lia.
Qed.
Theorem empty:forall st number,parseLines st[]number=inr st.
Proof. reflexivity. Qed.
End ExportByteLines.
Print Assumptions ExportByteLines.source.
