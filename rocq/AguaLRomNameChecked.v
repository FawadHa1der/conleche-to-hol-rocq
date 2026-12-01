(** A finite ROM certificate additionally checks each copied string slice.
    Its computation certifies the ordinary decoder for any trailing bytes. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLRomNameModel AguaLRomNamesModel AguaLRomInputPrefix.
Import ListNotations X64Words AguaL AguaLRomNameModel AguaLRomNamesModel AguaLRomInputPrefix.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLRomNameChecked.
Fixpoint romCheckedName fuel input start:=match fuel with
 |O=>None
 |Datatypes.S fuel=>match getZ input(U start)with
   |None=>None
   |Some tag=>if eqb(W(UB tag))(W 0)then Some(Syntax.NAnon,add start(W 1))else
     match romCheckedName fuel input(add start(W 1))with
     |None=>None
     |Some(parent,next)=>match romWord input next with
       |None=>None
       |Some payload=>if eqb(W(UB tag))(W 1)then
         if U(add next(W 8))+U payload<=?Z.of_nat(List.length input)then
           Some(Syntax.NStr parent(romNameBytes input(add next(W 8))payload),add(add next(W 8))payload)
         else None
         else if eqb(W(UB tag))(W 2)then Some(Syntax.NNum parent(Z.to_nat(U payload)),add next(W 8))else None
       end
     end
   end
 end.
Theorem rom_checked_name_append fuel input start result:
 romCheckedName fuel input start=Some result->forall tail,
 romNameDecode fuel(input++tail)start=Some result.
Proof.
 revert start result;induction fuel as[|fuel IH];intros start result Run tail;[discriminate|].
 cbn[romCheckedName]in Run;cbn[romNameDecode].
 destruct(getZ input(U start))as[tag|]eqn:Tag;[|discriminate].
 rewrite(rom_getZ_append input tail(U start)tag Tag).
 destruct(eqb(W(UB tag))(W 0));[exact Run|].
 destruct(romCheckedName fuel input(add start(W 1)))as[[parent next]|]eqn:Child;[|discriminate].
 rewrite(IH _ _ Child tail).
 destruct(romWord input next)as[payload|]eqn:Word;[|discriminate].
 rewrite(rom_word_append input tail next payload Word).
 destruct(eqb(W(UB tag))(W 1));[|exact Run].
 destruct(U(add next(W 8))+U payload<=?Z.of_nat(List.length input))eqn:Room;[|discriminate].
 apply Z.leb_le in Room;rewrite rom_name_bytes_append by exact Room;exact Run.
Qed.
Fixpoint romCheckedNames fuel input start count:=match fuel with
 |O=>None
 |Datatypes.S fuel=>if eqb count(W 0)then Some([],start)else
   match romCheckedName fuel input start with
   |None=>None
   |Some(name,next)=>match romCheckedNames fuel input next(sub count(W 1))with
     |None=>None
     |Some(names,last)=>Some(name::names,last)
     end
   end
 end.
Theorem rom_checked_names_append fuel input start count result:
 romCheckedNames fuel input start count=Some result->forall tail,
 romNamesDecode fuel(input++tail)start count=Some result.
Proof.
 revert start count result;induction fuel as[|fuel IH];intros start count result Run tail;[discriminate|].
 cbn[romCheckedNames]in Run;cbn[romNamesDecode].
 destruct(eqb count(W 0));[exact Run|].
 destruct(romCheckedName fuel input start)as[[name next]|]eqn:Name;[|discriminate].
 rewrite(rom_checked_name_append fuel input start(name,next)Name tail).
 destruct(romCheckedNames fuel input next(sub count(W 1)))as[[names last]|]eqn:Rest;[|discriminate].
 rewrite(IH _ _ _ Rest tail);exact Run.
Qed.
Theorem rom_names_decode_unique fuel other input start count result result':
 romNamesDecode fuel input start count=Some result->
 romNamesDecode other input start count=Some result'->result=result'.
Proof.
 intros First Second.
 pose proof(rom_names_decode_monotone fuel input start count result First(Nat.max fuel other)(Nat.le_max_l _ _)).
 pose proof(rom_names_decode_monotone other input start count result' Second(Nat.max fuel other)(Nat.le_max_r _ _));congruence.
Qed.
Theorem rom_checked_names_identify checkedFuel input start count known tail fuel result:
 romCheckedNames checkedFuel input start count=Some known->
 romNamesDecode fuel(input++tail)start count=Some result->result=known.
Proof.
 intros Checked Run;exact(rom_names_decode_unique fuel checkedFuel(input++tail)start count result known Run
 (rom_checked_names_append checkedFuel input start count known Checked tail)).
Qed.
End AguaLRomNameChecked.
Print Assumptions AguaLRomNameChecked.rom_checked_names_identify.
