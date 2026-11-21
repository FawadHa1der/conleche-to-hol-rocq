(** Successful direct source scanning itself establishes string-literal
    UTF-8 validity. No decoded string is supplied by the runtime caller. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import ScanTypes Scan ScanCursorResult ScanCursorLineForward ScanFastLineNatural ScanStringValidity.
Import ScanTypes ScanCursorResult.
Unset Implicit Arguments.
Module AguaLFrontSourceUtf8Validity.
Theorem source_record_utf8 input cursor record ending:
 ScanFastLineNatural.scanLineFwd input cursor=Success record ending->ScanStringValidity.record record.
Proof.
 intro Parsed;pose proof(ScanFastLineNatural.refines input cursor)as Reading.
 pose proof(ScanStringValidity.line(skipn cursor input))as Valid.
 rewrite <-Reading,Parsed in Valid;destruct ending;exact Valid.
Qed.
Theorem source_literal_utf8 input cursor i bytes ending:
 ScanFastLineNatural.scanLineFwd input cursor=Success(LRExpr i(ERStrVal bytes))ending->
 exists chars,Scan.decodeUTF8 bytes=Some chars.
Proof.
 intro Parsed;pose proof(source_record_utf8 _ _ _ _ Parsed)as Valid.
 change(Scan.validUTF8 bytes=true)in Valid;unfold Scan.validUTF8 in Valid.
 destruct(Scan.decodeUTF8 bytes)as[chars|]eqn:Read;[eauto|discriminate].
Qed.
End AguaLFrontSourceUtf8Validity.
Print Assumptions AguaLFrontSourceUtf8Validity.source_literal_utf8.
