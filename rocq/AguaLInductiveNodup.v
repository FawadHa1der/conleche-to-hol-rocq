(** The original duplicate scan calls the actual membership scan and agrees
    exactly with source Name_nodup on the remaining physical name vector. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax ScanTypes X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFirstCallAccepted
 AguaLArenaNameGraph AguaLArenaNameStores AguaLFrontNameMeaning AguaLFrontPersistentNameEquality
 AguaLFrontIdGet AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveDuplicateCode AguaLFrontInductiveDuplicateSource AguaLInductiveTelescope AguaLInductiveContains.
Import ListNotations ScanTypes X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFirstCallAccepted
 AguaLArenaNameGraph AguaLArenaNameStores AguaLFrontNameMeaning AguaLFrontPersistentNameEquality
 AguaLFrontIdGet AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveDuplicateCode AguaLFrontInductiveDuplicateSource AguaLInductiveTelescope AguaLInductiveContains.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInductiveNodup.
Local Opaque U W add eqb ld64 exec invoke.
Theorem inductive_nodup p fuel:lookup p "ifl_nodup"=Some exactIflNodup->lookup p "ifl_contains"=Some exactIflContains->
 forall graph s base names start returned final,
 NameStores graph(heap s)->nameScratchOpen graph=false->NameVector(heap s)base names->
 Z.of_nat(List.length names)<wordModulus->Z.of_nat start<wordModulus->
 invoke p(exec p fuel)"ifl_nodup"[base;W(Z.of_nat(List.length names));W(Z.of_nat start)]s=Ok(returned,final)->
 final=s/\returned=[if namesNodupFrom names start then W 1 else W 0].
Proof.
 intros Lookup Contains;induction fuel as[|fuel IH];intros graph s base names start returned final Stores Closed Names CountBound StartBound Run.
 - exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run).
 - apply invoke_body with(fd:=exactIflNodup)in Run;[|exact Lookup].
   destruct Run as[signal[last[Body[Returned Final]]]].
   change(step p(exec p fuel)iflNodupBody(State(heap s)(localsInit[base;W(Z.of_nat(List.length names));W(Z.of_nat start)]))=Ok(signal,last))in Body.
   set(initial:=State(heap s)(localsInit[base;W(Z.of_nat(List.length names));W(Z.of_nat start)]))in *.
   unfold iflNodupBody in Body;cbn[step evalC evalCmp evalE evalBin evalArgs bind initial heap locals localsInit nth]in Body.
   rewrite !U_W,!Z.mod_small in Body by lia.
   destruct(Z.leb(Z.of_nat(List.length names))(Z.of_nat start))eqn:Done;cbn[bind]in Body.
   + apply Z.leb_le in Done;injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned.
     split;[destruct s;reflexivity|rewrite(names_nodup_empty names start ltac:(lia));exact Returned].
   + apply Z.leb_gt in Done;destruct(nth_error names start)as[current|]eqn:Current;[|apply nth_error_None in Current;lia].
     pose proof(Names start current Current)as Meaning.
     cbn[initial heap locals localsInit nth]in Body.
     destruct(ld64(heap s)(tier0 71)(add base(W(Z.of_nat start))))as[value|error]eqn:Read;cbn[bind]in Body;[|discriminate].
     pose proof(front_id_ld64 _ _ _ _ Read)as Value;subst value.
     cbn[initial heap locals localsInit nth]in Body;rewrite successor_word in Body.
     match type of Body with context[invoke ?program ?continuation "ifl_contains" ?args ?state]=>
      destruct(invoke program continuation "ifl_contains" args state)as[[values after]|error]eqn:Call
     end;cbn[bind]in Body;[|discriminate].
     destruct(inductive_contains p fuel Contains graph initial base _ current names(Datatypes.S start)values after Stores Closed Meaning Names CountBound ltac:(rewrite Nat2Z.inj_succ;lia)Call)
      as[After Values];subst after values.
     cbn[setLocs setLoc heap locals Nat.eqb hd tl]in Body.
     rewrite(names_nodup_current names start current Current).
     destruct(namesMemberFrom current names(Datatypes.S start))eqn:Present;cbn[negb andb]in Body|-*.
     * change(eqb(W 1)(W 0))with false in Body;cbn[negb bind]in Body.
       injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned;split;[destruct s;reflexivity|exact Returned].
     * rewrite X64Words.eqb_refl in Body;cbn[negb bind setLoc initial heap locals localsInit nth Nat.eqb]in Body;rewrite successor_word in Body.
       match type of Body with context[invoke ?program ?continuation "ifl_nodup" ?args ?state]=>
        destruct(invoke program continuation "ifl_nodup" args state)as[[values after]|error]eqn:Recur
       end;cbn[bind]in Body;[|discriminate].
       match type of Recur with invoke _ _ _ _ ?state=_=>
        destruct(IH graph state base names(Datatypes.S start)values after Stores Closed Names CountBound ltac:(rewrite Nat2Z.inj_succ;lia)Recur)as[After Values]
       end.
       subst after values;cbn[setLocs setLoc heap locals Nat.eqb hd tl]in Body.
       injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned;split;[destruct s;reflexivity|exact Returned].
Qed.
End AguaLInductiveNodup.
Print Assumptions AguaLInductiveNodup.inductive_nodup.
