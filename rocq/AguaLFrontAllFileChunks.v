(** Complete newline chunks can be checked independently and then joined;
    this preserves the actual scanner's exact suffix semantics. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Frontend ScanTypes Scan ScanLineExtension
 AguaLFrontAllFileRecord AguaLFrontAllFileInput AguaLFrontAllFileSuffix.
Import ListNotations ScanTypes AguaLFrontAllFileRecord AguaLFrontAllFileInput AguaLFrontAllFileSuffix.
Unset Implicit Arguments.
Module AguaLFrontAllFileChunks.
Definition chunkRecord input:option allFileRecord:=
 match Scan.naiveLine input with
 |ok(value,Some[])[]=>allFileRecordOf value
 |_=>None end.
Fixpoint scanAllFileChunks chunks:option(list allFileRecord):=match chunks with
 |[]=>Some[]
 |chunk::chunks=>match chunkRecord chunk,scanAllFileChunks chunks with
 |Some record,Some records=>Some(record::records)|_,_=>None end end.
Lemma chunk_record_complete input record:
 chunkRecord input=Some record->exists value,
 Scan.naiveLine input=ok(value,Some[])[] /\ allFileRecordOf value=Some record.
Proof.
 unfold chunkRecord;destruct(Scan.naiveLine input)as[[value next]leftover|tag leftover]eqn:Run;[|discriminate].
 destruct next as[rest|];[|discriminate];destruct rest;[|discriminate];destruct leftover;[|discriminate].
 intro Record;exists value;split;[reflexivity|exact Record].
Qed.
Theorem chunks_suffix chunks records:
 scanAllFileChunks chunks=Some records->
 scanAllFileSuffix(S(List.length chunks))(Frontend.concatBytes chunks)=Some records.
Proof.
 revert records;induction chunks as[|chunk chunks IH];intros records Run.
 - cbn[scanAllFileChunks]in Run;injection Run as Same;subst records;reflexivity.
 - cbn[scanAllFileChunks]in Run.
   destruct(chunkRecord chunk)as[record|]eqn:Record;[|discriminate].
   destruct(scanAllFileChunks chunks)as[rest|]eqn:Rest;[|discriminate].
   injection Run as Same;subst records.
   destruct(chunk_record_complete chunk record Record)as[value[Line Value]].
   destruct chunk as[|head tail];[discriminate Line|].
   pose proof(ScanLineExtension.complete(head::tail)value[][]Line(Frontend.concatBytes chunks))as Extended.
   cbn[app]in Extended.
   change(scanAllFileSuffix(S(S(List.length chunks)))(head::tail++Frontend.concatBytes chunks)=Some(record::rest)).
   unfold scanAllFileSuffix at 1;fold scanAllFileSuffix.
   rewrite Extended,Value.
   change(match scanAllFileSuffix(S(List.length chunks))(Frontend.concatBytes chunks)with Some xs=>Some(record::xs)|None=>None end=Some(record::rest)).
   rewrite(IH rest eq_refl);reflexivity.
Qed.
Theorem chunks_input chunks records:
 scanAllFileChunks chunks=Some records->AllFileInputLines(Frontend.concatBytes chunks)0 records.
Proof.
 intro Run;apply(all_file_suffix_sound(S(List.length chunks))(Frontend.concatBytes chunks)0 records).
 exact(chunks_suffix chunks records Run).
Qed.
End AguaLFrontAllFileChunks.
Print Assumptions AguaLFrontAllFileChunks.chunks_input.
