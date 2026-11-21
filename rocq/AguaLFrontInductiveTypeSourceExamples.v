(** Strict source type objects retain full CV, flags, cardinalities and
    constructor-ID lists, with the optional ignored all field absent/present. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import ScanTypes ScanCursorResult ScanCursorIndType.
Import ListNotations ScanTypes ScanCursorResult.
Module AguaLFrontInductiveTypeSourceExamples.
Definition expectedType:=mkIndTypeRec(mkCVRec 3[1;2]11)[12;13]true false true 4 5 6.
Definition withoutAll:Bytes:=[123;34;99;116;111;114;115;34;58;91;49;50;44;49;51;93;44;34;105;115;82;101;99;34;58;116;114;117;101;44;34;105;115;82;101;102;108;101;120;105;118;101;34;58;102;97;108;115;101;44;34;105;115;85;110;115;97;102;101;34;58;116;114;117;101;44;34;108;101;118;101;108;80;97;114;97;109;115;34;58;91;49;44;50;93;44;34;110;97;109;101;34;58;51;44;34;110;117;109;73;110;100;105;99;101;115;34;58;52;44;34;110;117;109;78;101;115;116;101;100;34;58;53;44;34;110;117;109;80;97;114;97;109;115;34;58;54;44;34;116;121;112;101;34;58;49;49;125].
Example withoutAll_accepted:ScanCursorIndType.scanIndType withoutAll 0=Success expectedType 148.
Proof. vm_compute;reflexivity. Qed.
Definition withAllReordered:Bytes:=[123;34;97;108;108;34;58;91;57;57;93;44;34;116;121;112;101;34;58;49;49;44;34;110;117;109;80;97;114;97;109;115;34;58;54;44;34;110;117;109;78;101;115;116;101;100;34;58;53;44;34;110;117;109;73;110;100;105;99;101;115;34;58;52;44;34;110;97;109;101;34;58;51;44;34;108;101;118;101;108;80;97;114;97;109;115;34;58;91;49;44;50;93;44;34;105;115;85;110;115;97;102;101;34;58;116;114;117;101;44;34;105;115;82;101;102;108;101;120;105;118;101;34;58;102;97;108;115;101;44;34;105;115;82;101;99;34;58;116;114;117;101;44;34;99;116;111;114;115;34;58;91;49;50;44;49;51;93;125].
Example withAllReordered_accepted:ScanCursorIndType.scanIndType withAllReordered 0=Success expectedType 159.
Proof. vm_compute;reflexivity. Qed.
End AguaLFrontInductiveTypeSourceExamples.
Print Assumptions AguaLFrontInductiveTypeSourceExamples.withoutAll_accepted.
