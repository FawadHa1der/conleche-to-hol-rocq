(** Finite decoding of the exact reserved-name traversal. Both recursive
    source calls consume the same smaller interpreter fuel. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLRomNameModel.
Import ListNotations X64Words AguaL AguaLRomNameModel.
Unset Implicit Arguments.
Module AguaLRomNamesModel.
Fixpoint romNamesDecode fuel input start count:=match fuel with
 |O=>None
 |Datatypes.S fuel=>if eqb count(W 0)then Some([],start)else
   match romNameDecode fuel input start with
   |None=>None
   |Some(name,next)=>match romNamesDecode fuel input next(sub count(W 1))with
     |None=>None
     |Some(names,last)=>Some(name::names,last)
     end
   end
 end.
Theorem rom_names_decode_monotone fuel input start count result:
 romNamesDecode fuel input start count=Some result->forall larger,(fuel<=larger)%nat->
 romNamesDecode larger input start count=Some result.
Proof.
 revert start count result;induction fuel as[|fuel IH];intros start count result Run larger Bound;[discriminate|].
 destruct larger as[|larger];[lia|];cbn[romNamesDecode]in Run|-*.
 destruct(eqb count(W 0))eqn:Empty;[exact Run|].
 destruct(romNameDecode fuel input start)as[[name next]|]eqn:Name;[|discriminate].
 rewrite(rom_name_decode_monotone fuel input start(name,next)Name larger ltac:(lia)).
 destruct(romNamesDecode fuel input next(sub count(W 1)))as[[names last]|]eqn:Rest;[|discriminate].
 rewrite(IH _ _ _ Rest larger ltac:(lia));exact Run.
Qed.
End AguaLRomNamesModel.
Print Assumptions AguaLRomNamesModel.rom_names_decode_monotone.
