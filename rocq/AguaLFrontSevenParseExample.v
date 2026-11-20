(** The executable scanner accepts all seven constructors with actual
    backward source-ID references, required dropped fields and final EOF. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import AguaLArenaExprPackedUpdate AguaLArenaTripleExprLayout AguaLFrontSevenSourceState AguaLFrontSevenInput AguaLFrontSevenParse.
Import ListNotations AguaLArenaExprPackedUpdate AguaLArenaTripleExprLayout AguaLFrontSevenSourceState AguaLFrontSevenInput AguaLFrontSevenParse.
Module AguaLFrontSevenParseExample.
(* Input:
{"ie":1,"bvar":0}
{"ie":2,"sort":0}
{"ie":3,"app":{"fn":1,"arg":2}}
{"ie":4,"lam":{"binderInfo":"default","body":3,"name":0,"type":2}}
{"ie":5,"forallE":{"binderInfo":"default","body":4,"name":0,"type":2}}
{"ie":6,"letE":{"body":5,"name":0,"nondep":false,"type":2,"value":3}}
{"ie":7,"proj":{"idx":1,"struct":6,"typeName":0}}
*)
Definition mixedSevenInput:list nat:=[123;34;105;101;34;58;49;44;34;98;118;97;114;34;58;48;125;10;123;34;105;101;34;58;50;44;34;115;111;114;116;34;58;48;125;10;123;34;105;101;34;58;51;44;34;97;112;112;34;58;123;34;102;110;34;58;49;44;34;97;114;103;34;58;50;125;125;10;123;34;105;101;34;58;52;44;34;108;97;109;34;58;123;34;98;105;110;100;101;114;73;110;102;111;34;58;34;100;101;102;97;117;108;116;34;44;34;98;111;100;121;34;58;51;44;34;110;97;109;101;34;58;48;44;34;116;121;112;101;34;58;50;125;125;10;123;34;105;101;34;58;53;44;34;102;111;114;97;108;108;69;34;58;123;34;98;105;110;100;101;114;73;110;102;111;34;58;34;100;101;102;97;117;108;116;34;44;34;98;111;100;121;34;58;52;44;34;110;97;109;101;34;58;48;44;34;116;121;112;101;34;58;50;125;125;10;123;34;105;101;34;58;54;44;34;108;101;116;69;34;58;123;34;98;111;100;121;34;58;53;44;34;110;97;109;101;34;58;48;44;34;110;111;110;100;101;112;34;58;102;97;108;115;101;44;34;116;121;112;101;34;58;50;44;34;118;97;108;117;101;34;58;51;125;125;10;123;34;105;101;34;58;55;44;34;112;114;111;106;34;58;123;34;105;100;120;34;58;49;44;34;115;116;114;117;99;116;34;58;54;44;34;116;121;112;101;78;97;109;101;34;58;48;125;125].
Definition mixedSevenRecords:=[(1,SevenBvar 0);(2,SevenSort 0);(3,SevenPacked PApp 1 2);
 (4,SevenPacked PLam 2 3);(5,SevenPacked PForall 2 4);(6,SevenTriple TLet 2 3 5);(7,SevenTriple TProj 0 1 6)].
Theorem mixed_seven_parse:scanSevenInput 8 mixedSevenInput 0=Some mixedSevenRecords.
Proof. vm_compute;reflexivity. Qed.
Theorem mixed_seven_input:SevenInputLines mixedSevenInput 0 mixedSevenRecords.
Proof. apply scan_seven_input_sound with(fuel:=8);exact mixed_seven_parse. Qed.
End AguaLFrontSevenParseExample.
Print Assumptions AguaLFrontSevenParseExample.mixed_seven_input.
