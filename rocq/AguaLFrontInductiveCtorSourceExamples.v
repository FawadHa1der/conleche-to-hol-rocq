(** Strict source constructor examples distinguish absence from Some 0 and retain both optional fields. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import ScanTypes ScanCursorResult ScanCursorIndCtor.
Import ListNotations ScanTypes ScanCursorResult.
Module AguaLFrontInductiveCtorSourceExamples.
Definition absent:Bytes:=[123;34;105;115;85;110;115;97;102;101;34;58;116;114;117;101;44;34;108;101;118;101;108;80;97;114;97;109;115;34;58;91;50;44;52;93;44;34;110;97;109;101;34;58;51;44;34;110;117;109;70;105;101;108;100;115;34;58;55;44;34;110;117;109;80;97;114;97;109;115;34;58;50;44;34;116;121;112;101;34;58;49;49;125].
Example absent_accepted:ScanCursorIndCtor.scanIndCtor absent 0=Success(mkIndCtorRec(mkCVRec 3[2;4]11)true 7 2 None None) 84.
Proof. vm_compute;reflexivity. Qed.
Definition presentZero:Bytes:=[123;34;105;115;85;110;115;97;102;101;34;58;116;114;117;101;44;34;108;101;118;101;108;80;97;114;97;109;115;34;58;91;50;44;52;93;44;34;110;97;109;101;34;58;51;44;34;110;117;109;70;105;101;108;100;115;34;58;55;44;34;110;117;109;80;97;114;97;109;115;34;58;50;44;34;116;121;112;101;34;58;49;49;44;34;99;105;100;120;34;58;48;125].
Example presentZero_accepted:ScanCursorIndCtor.scanIndCtor presentZero 0=Success(mkIndCtorRec(mkCVRec 3[2;4]11)true 7 2 (Some 0) None) 93.
Proof. vm_compute;reflexivity. Qed.
Definition bothPresent:Bytes:=[123;34;105;110;100;117;99;116;34;58;49;57;44;34;99;105;100;120;34;58;48;44;34;105;115;85;110;115;97;102;101;34;58;116;114;117;101;44;34;108;101;118;101;108;80;97;114;97;109;115;34;58;91;50;44;52;93;44;34;110;97;109;101;34;58;51;44;34;110;117;109;70;105;101;108;100;115;34;58;55;44;34;110;117;109;80;97;114;97;109;115;34;58;50;44;34;116;121;112;101;34;58;49;49;125].
Example bothPresent_accepted:ScanCursorIndCtor.scanIndCtor bothPresent 0=Success(mkIndCtorRec(mkCVRec 3[2;4]11)true 7 2 (Some 0)(Some 19)) 105.
Proof. vm_compute;reflexivity. Qed.
End AguaLFrontInductiveCtorSourceExamples.
Print Assumptions AguaLFrontInductiveCtorSourceExamples.bothPresent_accepted.
