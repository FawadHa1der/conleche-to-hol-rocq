(** Finite reserved-name decoding with the original checked byte/word reads
    and machine cursor arithmetic. A source execution refinement will recover
    this value; the model does not assert that every decoding is accepted. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL.
Import ListNotations X64Words AguaL.
Unset Implicit Arguments.
Module AguaLRomNameModel.
Definition romNameBytes input start count:=
 List.map(fun index=>Z.to_nat(UB(getD(B 0)input(U start+Z.of_nat index))))(seq 0(Z.to_nat(U count))).
Definition romWord input start:=if (U start+8<=?Z.of_nat(List.length input))%Z
 then Some(le64 input(U start))else None.
Fixpoint romNameDecode fuel input start:=match fuel with
 |O=>None
 |Datatypes.S fuel=>match getZ input(U start)with
   |None=>None
   |Some tag=>if eqb(W(UB tag))(W 0) then Some(Syntax.NAnon,add start(W 1))else
     match romNameDecode fuel input(add start(W 1))with
     |None=>None
     |Some(parent,next)=>match romWord input next with
       |None=>None
       |Some payload=>if eqb(W(UB tag))(W 1) then
         Some(Syntax.NStr parent(romNameBytes input(add next(W 8))payload),add(add next(W 8))payload)
         else if eqb(W(UB tag))(W 2) then Some(Syntax.NNum parent(Z.to_nat(U payload)),add next(W 8))else None
       end
     end
   end
 end.
Theorem rom_word_checked m start value:
 ld8x8 m(ArrBytes 244)start=Ok value->romWord(bytes m 244)start=Some value.
Proof.
 unfold ld8x8,romWord;cbn[src8];destruct((U start+8<=?Z.of_nat(List.length(bytes m 244)))%Z);intro Run;[injection Run as Value;subst value;reflexivity|discriminate].
Qed.
Theorem rom_byte_checked m start value:
 ld8 m 244 start=Ok value->exists tag,getZ(bytes m 244)(U start)=Some tag/\value=W(UB tag).
Proof.
 unfold ld8,checked;destruct(getZ(bytes m 244)(U start))as[tag|]eqn:Read;cbn[mapResult bind];intro Run;[injection Run as Value;exists tag;split;[reflexivity|symmetry;exact Value]|discriminate].
Qed.
Theorem rom_name_decode_monotone fuel input start result:
 romNameDecode fuel input start=Some result->forall larger,(fuel<=larger)%nat->romNameDecode larger input start=Some result.
Proof.
 revert start result;induction fuel as[|fuel IH];intros start result Run larger Bound;[discriminate|].
 destruct larger as[|larger];[lia|];cbn[romNameDecode]in Run|-*.
 destruct(getZ input(U start))as[tag|]eqn:Read;[|discriminate].
 destruct(eqb(W(UB tag))(W 0))eqn:Anon;[exact Run|].
 destruct(romNameDecode fuel input(add start(W 1)))as[[parent next]|]eqn:Child;[|discriminate].
 rewrite(IH _ _ Child larger ltac:(lia));exact Run.
Qed.
End AguaLRomNameModel.
Print Assumptions AguaLRomNameModel.rom_name_decode_monotone.
