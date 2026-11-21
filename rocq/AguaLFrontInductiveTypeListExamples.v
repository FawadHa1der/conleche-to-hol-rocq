(** Strict source type lists retain ordered distinct full metadata,
    including empty versus nonempty constructor-ID and parameter lists. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import ScanTypes ScanCursorResult ScanCursorIndTypeList AguaLFrontInductiveTypeSourceExamples.
Import ListNotations ScanTypes ScanCursorResult AguaLFrontInductiveTypeSourceExamples.
Module AguaLFrontInductiveTypeListExamples.
Definition secondType:=mkIndTypeRec(mkCVRec 20 [] 25)[]false true false 21 22 23.
Definition secondBytes:Bytes:=[123;34;99;116;111;114;115;34;58;91;93;44;34;105;115;82;101;99;34;58;102;97;108;115;101;44;34;105;115;82;101;102;108;101;120;105;118;101;34;58;116;114;117;101;44;34;105;115;85;110;115;97;102;101;34;58;102;97;108;115;101;44;34;108;101;118;101;108;80;97;114;97;109;115;34;58;91;93;44;34;110;97;109;101;34;58;50;48;44;34;110;117;109;73;110;100;105;99;101;115;34;58;50;49;44;34;110;117;109;78;101;115;116;101;100;34;58;50;50;44;34;110;117;109;80;97;114;97;109;115;34;58;50;51;44;34;116;121;112;101;34;58;50;53;125].
Definition twoTypes:Bytes:=[91;32]++withoutAll++[44;32]++secondBytes++[32;93].
Example ordered_distinct_metadata:
 ScanCursorIndTypeList.scanIndTypes twoTypes 0=Success[expectedType;secondType](List.length twoTypes).
Proof. vm_compute;reflexivity. Qed.
Example empty_type_list:ScanCursorIndTypeList.scanIndTypes[91;32;93]0=Success[]3.
Proof. vm_compute;reflexivity. Qed.
End AguaLFrontInductiveTypeListExamples.
Print Assumptions AguaLFrontInductiveTypeListExamples.ordered_distinct_metadata.
