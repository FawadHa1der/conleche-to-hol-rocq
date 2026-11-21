(** Strict source lists retain ordered, distinct full recursor metadata,
    including empty versus nonempty parameter and rule lists. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import ScanTypes ScanCursorResult ScanCursorIndRecList AguaLFrontInductiveRecSourceExamples.
Import ListNotations ScanTypes ScanCursorResult AguaLFrontInductiveRecSourceExamples.
Module AguaLFrontInductiveRecListExamples.
Definition secondRec:=mkIndRecRec(mkCVRec 20 [] 25)false true 21 22 23 24 [].
Definition secondBytes:Bytes:=[123;34;105;115;85;110;115;97;102;101;34;58;102;97;108;115;101;44;34;107;34;58;116;114;117;101;44;34;108;101;118;101;108;80;97;114;97;109;115;34;58;91;93;44;34;110;97;109;101;34;58;50;48;44;34;110;117;109;73;110;100;105;99;101;115;34;58;50;49;44;34;110;117;109;77;105;110;111;114;115;34;58;50;50;44;34;110;117;109;77;111;116;105;118;101;115;34;58;50;51;44;34;110;117;109;80;97;114;97;109;115;34;58;50;52;44;34;114;117;108;101;115;34;58;91;93;44;34;116;121;112;101;34;58;50;53;125].
Definition twoRecs:Bytes:=[91;32]++withoutAll++[44;32]++secondBytes++[32;93].
Example ordered_distinct_metadata:
 ScanCursorIndRecList.scanIndRecs twoRecs 0=Success[expectedRec;secondRec](List.length twoRecs).
Proof. vm_compute;reflexivity. Qed.
Example empty_rec_list:ScanCursorIndRecList.scanIndRecs[91;32;93]0=Success[]3.
Proof. vm_compute;reflexivity. Qed.
Example newline_is_rejected:ScanCursorIndRecList.scanIndRecs[91;10;93]0=Failure expectedList 1.
Proof. vm_compute;reflexivity. Qed.
End AguaLFrontInductiveRecListExamples.
Print Assumptions AguaLFrontInductiveRecListExamples.ordered_distinct_metadata.
