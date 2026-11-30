(** Finite physical name readback exposes the exact top record and decoded
    parent, without a supplied graph interpretation or a totality oracle. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaNameGraph AguaLArenaNameDenotation
 AguaLArenaNameSyntax AguaLArenaNamePhysicalView AguaLArenaNameMemoryReadback AguaLArenaNameMemorySyntax AguaLFrontNameMeaning.
Import X64Words AguaL AguaLArenaNameGraph AguaLArenaNameDenotation AguaLArenaNameSyntax
 AguaLArenaNamePhysicalView AguaLArenaNameMemoryReadback AguaLArenaNameMemorySyntax AguaLFrontNameMeaning.
Unset Implicit Arguments.
Module AguaLFrontNameReadbackView.
Definition NameSourcePayload m node name:=match node,name with
 |NodeAnon,Syntax.NAnon=>True
 |NodeStr p bytes,Syntax.NStr parent component=>bytes=component/\FrontNameMeaning m p parent
 |NodeNum p number,Syntax.NNum parent n=>Z.to_nat(U number)=n/\FrontNameMeaning m p parent
 |_,_=>False end.
Theorem name_readback_view m h name:FrontNameMeaning m h name->
 exists node,physicalNameView m h=Some node/\NameSourcePayload m node name.
Proof.
 intros[fuel Readback];destruct fuel as[|fuel];[discriminate|].
 unfold denoteMemorySyntaxName in Readback;cbn[denoteMemoryName]in Readback.
 destruct(physicalNameView m h)as[node|]eqn:View;[|discriminate].
 exists node;split;[reflexivity|].
 destruct node as[|p bytes|p number].
 - injection Readback as Name;subst name;exact I.
 - destruct(denoteMemoryName m fuel p)as[parent|]eqn:Parent;[|discriminate].
   cbn[option_map nameToSyntax]in Readback;injection Readback as Name;subst name;split;[reflexivity|].
   exists fuel;unfold denoteMemorySyntaxName;rewrite Parent;reflexivity.
 - destruct(denoteMemoryName m fuel p)as[parent|]eqn:Parent;[|discriminate].
   cbn[option_map nameToSyntax]in Readback;injection Readback as Name;subst name;split;[reflexivity|].
   exists fuel;unfold denoteMemorySyntaxName;rewrite Parent;reflexivity.
Qed.
End AguaLFrontNameReadbackView.
Print Assumptions AguaLFrontNameReadbackView.name_readback_view.
