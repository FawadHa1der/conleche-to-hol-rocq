(** The already-proved indexed/list scanner refinement turns efficient
    suffix scanning into the exact original forward-cursor input history. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Scan ScanTypes ScanCursorResult ScanCursorLineForward ScanFastLineNatural
 AguaLFrontAllFileRecord AguaLFrontAllFileInput.
Import ListNotations ScanTypes ScanCursorResult AguaLFrontAllFileRecord AguaLFrontAllFileInput.
Unset Implicit Arguments.
Module AguaLFrontAllFileSuffix.
Fixpoint scanAllFileSuffix fuel input:option(list allFileRecord):=match fuel with
 |0=>None|S fuel=>match input with
 |[]=>Some[]|_::_=>match Scan.naiveLine input with
 |err _ _=>None
 |ok(value,next)_=>match allFileRecordOf value with
 |None=>None|Some record=>match next with
 |None=>Some[record]
 |Some rest=>match scanAllFileSuffix fuel rest with None=>None|Some records=>Some(record::records)end end end end end end.
Theorem all_file_suffix_sound fuel input cursor records:
 scanAllFileSuffix fuel(skipn cursor input)=Some records->AllFileInputLines input cursor records.
Proof.
 revert cursor records;induction fuel as[|fuel IH];intros cursor records;[discriminate|].
 cbn[scanAllFileSuffix];destruct(skipn cursor input)as[|head tail]eqn:Suffix.
 - intro Run;injection Run as Same;subst records;apply AllFileInputDone.
   pose proof(skipn_length cursor input)as Length;rewrite Suffix in Length;cbn[List.length]in Length;lia.
 - intro Run.
   assert(Inside:cursor<List.length input).
   { pose proof(skipn_length cursor input)as Length;rewrite Suffix in Length;cbn[List.length]in Length;lia. }
   pose proof(ScanFastLineNatural.refines input cursor)as Refines;rewrite Suffix in Refines.
   destruct(ScanFastLineNatural.scanLineFwd input cursor)as[value ending|tag position]eqn:Scanned.
   + destruct ending as[|ending];cbn[ScanCursorLineForward.eraseLine]in Refines;rewrite <-Refines in Run.
     * destruct(allFileRecordOf value)as[record|]eqn:Record;[|discriminate].
       injection Run as Same;subst records;apply AllFileInputEof;[exact Inside|].
       rewrite(all_file_record_of value record Record);exact Scanned.
     * destruct(allFileRecordOf value)as[record|]eqn:Record;[|discriminate].
       destruct(scanAllFileSuffix fuel(skipn(S ending)input))as[rest|]eqn:Rest;[|discriminate].
       injection Run as Same;subst records;apply AllFileInputNext with(ending:=S ending).
       -- exact Inside.
       -- discriminate.
       -- rewrite(all_file_record_of value record Record);exact Scanned.
       -- exact(IH(S ending)rest Rest).
   + cbn[ScanCursorLineForward.eraseLine]in Refines;rewrite <-Refines in Run;discriminate.
Qed.
End AguaLFrontAllFileSuffix.
Print Assumptions AguaLFrontAllFileSuffix.all_file_suffix_sound.
