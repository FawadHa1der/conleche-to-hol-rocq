(** A concrete five-line input exercises all basic constructors, actual
    child IDs, newline progress, and the final zero EOF sentinel. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import AguaLArenaExprPackedUpdate AguaLFrontBasicSourceState AguaLFrontBasicInput AguaLFrontBasicParse.
Import ListNotations AguaLArenaExprPackedUpdate AguaLFrontBasicSourceState AguaLFrontBasicInput AguaLFrontBasicParse.
Module AguaLFrontBasicParseExample.
(* Input:
{"ie":1,"bvar":0}
{"ie":2,"sort":0}
{"ie":3,"app":{"fn":1,"arg":2}}
{"ie":4,"lam":{"binderInfo":"default","body":3,"name":0,"type":2}}
{"ie":5,"forallE":{"binderInfo":"default","body":4,"name":0,"type":2}}
*)
Definition mixedBasicInput:list nat:=[123;34;105;101;34;58;49;44;34;98;118;97;114;34;58;48;125;10;123;34;105;101;34;58;50;44;34;115;111;114;116;34;58;48;125;10;123;34;105;101;34;58;51;44;34;97;112;112;34;58;123;34;102;110;34;58;49;44;34;97;114;103;34;58;50;125;125;10;123;34;105;101;34;58;52;44;34;108;97;109;34;58;123;34;98;105;110;100;101;114;73;110;102;111;34;58;34;100;101;102;97;117;108;116;34;44;34;98;111;100;121;34;58;51;44;34;110;97;109;101;34;58;48;44;34;116;121;112;101;34;58;50;125;125;10;123;34;105;101;34;58;53;44;34;102;111;114;97;108;108;69;34;58;123;34;98;105;110;100;101;114;73;110;102;111;34;58;34;100;101;102;97;117;108;116;34;44;34;98;111;100;121;34;58;52;44;34;110;97;109;101;34;58;48;44;34;116;121;112;101;34;58;50;125;125].
Definition mixedBasicRecords:=[(1,BasicBvar 0);(2,BasicSort 0);(3,BasicPacked PApp 1 2);
 (4,BasicPacked PLam 2 3);(5,BasicPacked PForall 2 4)].
Theorem mixed_basic_parse:scanBasicInput 6 mixedBasicInput 0=Some mixedBasicRecords.
Proof. vm_compute;reflexivity. Qed.
Theorem mixed_basic_input:BasicInputLines mixedBasicInput 0 mixedBasicRecords.
Proof. apply scan_basic_input_sound with(fuel:=6);exact mixed_basic_parse. Qed.
End AguaLFrontBasicParseExample.
Print Assumptions AguaLFrontBasicParseExample.mixed_basic_input.
