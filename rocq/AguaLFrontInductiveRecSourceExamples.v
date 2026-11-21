(** Concrete source cases distinguish the exact 2046 required mask from
    the stronger 2047 sufficient condition, retaining all nested metadata. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import ScanTypes ScanCursorResult ScanCursorIndRec.
Import ListNotations ScanTypes ScanCursorResult.
Module AguaLFrontInductiveRecSourceExamples.
Definition expectedRec:=mkIndRecRec(mkCVRec 3[1;2]11)true false 4 5 6 7[mkRuleRec 8 9 10].
Definition withoutAll:Bytes:=[123;34;105;115;85;110;115;97;102;101;34;58;116;114;117;101;44;34;107;34;58;102;97;108;115;101;44;34;108;101;118;101;108;80;97;114;97;109;115;34;58;91;49;44;50;93;44;34;110;97;109;101;34;58;51;44;34;110;117;109;73;110;100;105;99;101;115;34;58;52;44;34;110;117;109;77;105;110;111;114;115;34;58;53;44;34;110;117;109;77;111;116;105;118;101;115;34;58;54;44;34;110;117;109;80;97;114;97;109;115;34;58;55;44;34;114;117;108;101;115;34;58;91;123;34;99;116;111;114;34;58;56;44;34;110;102;105;101;108;100;115;34;58;57;44;34;114;104;115;34;58;49;48;125;93;44;34;116;121;112;101;34;58;49;49;125].
Example withoutAll_accepted:ScanCursorIndRec.scanIndRec withoutAll 0=Success expectedRec 166.
Proof. vm_compute;reflexivity. Qed.
Definition withAllReordered:Bytes:=[123;34;97;108;108;34;58;91;49;50;93;44;34;116;121;112;101;34;58;49;49;44;34;114;117;108;101;115;34;58;91;123;34;99;116;111;114;34;58;56;44;34;110;102;105;101;108;100;115;34;58;57;44;34;114;104;115;34;58;49;48;125;93;44;34;110;117;109;80;97;114;97;109;115;34;58;55;44;34;110;117;109;77;111;116;105;118;101;115;34;58;54;44;34;110;117;109;77;105;110;111;114;115;34;58;53;44;34;110;117;109;73;110;100;105;99;101;115;34;58;52;44;34;110;97;109;101;34;58;51;44;34;108;101;118;101;108;80;97;114;97;109;115;34;58;91;49;44;50;93;44;34;107;34;58;102;97;108;115;101;44;34;105;115;85;110;115;97;102;101;34;58;116;114;117;101;125].
Example withAllReordered_accepted:ScanCursorIndRec.scanIndRec withAllReordered 0=Success expectedRec 177.
Proof. vm_compute;reflexivity. Qed.
End AguaLFrontInductiveRecSourceExamples.
Print Assumptions AguaLFrontInductiveRecSourceExamples.withoutAll_accepted.
