(** Actual forward membership scan, with physical name comparisons justified by
    the canonical persistent stores. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax ScanTypes X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFirstCallAccepted
 AguaLArenaNameGraph AguaLArenaNameStores AguaLFrontNameMeaning AguaLFrontPersistentNameEquality
 AguaLFrontIdGet AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveDuplicateCode AguaLFrontInductiveDuplicateSource AguaLInductiveTelescope.
Import ListNotations ScanTypes X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFirstCallAccepted
 AguaLArenaNameGraph AguaLArenaNameStores AguaLFrontNameMeaning AguaLFrontPersistentNameEquality
 AguaLFrontIdGet AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveDuplicateCode AguaLFrontInductiveDuplicateSource AguaLInductiveTelescope.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInductiveContains.
Local Opaque U W add eqb ld64 exec invoke.
Theorem inductive_contains p fuel:lookup p "ifl_contains"=Some exactIflContains->
 forall graph s base target name names start returned final,
 NameStores graph(heap s)->nameScratchOpen graph=false->FrontNameMeaning(heap s)target name->NameVector(heap s)base names->
 Z.of_nat(List.length names)<wordModulus->Z.of_nat start<wordModulus->
 invoke p(exec p fuel)"ifl_contains"[base;W(Z.of_nat(List.length names));target;W(Z.of_nat start)]s=Ok(returned,final)->
 final=s/\returned=[if namesMemberFrom name names start then W 1 else W 0].
Proof.
 intro Lookup;induction fuel as[|fuel IH];intros graph s base target name names start returned final Stores Closed Target Names CountBound StartBound Run.
 - exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run).
 - apply invoke_body with(fd:=exactIflContains)in Run;[|exact Lookup].
   destruct Run as[signal[last[Body[Returned Final]]]].
   change(step p(exec p fuel)iflContainsBody(State(heap s)(localsInit[base;W(Z.of_nat(List.length names));target;W(Z.of_nat start)]))=Ok(signal,last))in Body.
   set(initial:=State(heap s)(localsInit[base;W(Z.of_nat(List.length names));target;W(Z.of_nat start)]))in *.
   unfold iflContainsBody in Body;cbn[step evalC evalCmp evalE evalBin evalArgs bind initial heap locals localsInit nth]in Body.
   rewrite !U_W,!Z.mod_small in Body by lia.
   destruct(Z.leb(Z.of_nat(List.length names))(Z.of_nat start))eqn:Done;cbn[bind]in Body.
   + apply Z.leb_le in Done;injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned.
     split;[destruct s;reflexivity|rewrite(names_member_empty name names start ltac:(lia));exact Returned].
   + apply Z.leb_gt in Done;destruct(nth_error names start)as[current|]eqn:Current;[|apply nth_error_None in Current;lia].
     pose proof(Names start current Current)as Meaning.
     cbn[initial heap locals localsInit nth]in Body.
     destruct(ld64(heap s)(tier0 71)(add base(W(Z.of_nat start))))as[value|error]eqn:Read;cbn[bind]in Body;[|discriminate].
     pose proof(front_id_ld64 _ _ _ _ Read)as Value;subst value.
     rewrite(comparison graph(heap s)_ target current name Stores Closed Meaning Target)in Body.
     rewrite(names_member_current name names start current Current).
     destruct(Syntax.Name_eqb current name)eqn:Equal;cbn[orb bind]in Body|-*.
     * injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned;split;[destruct s;reflexivity|exact Returned].
     * cbn[initial heap locals localsInit nth]in Body;rewrite successor_word in Body.
       match type of Body with context[invoke ?program ?continuation "ifl_contains" ?args ?state]=>
        destruct(invoke program continuation "ifl_contains" args state)as[[values after]|error]eqn:Call
       end;cbn[bind]in Body;[|discriminate].
       destruct(IH graph initial base target name names(Datatypes.S start)values after Stores Closed Target Names CountBound ltac:(rewrite Nat2Z.inj_succ;lia)Call)
        as[After Values];subst after values;cbn[setLocs setLoc heap locals Nat.eqb hd tl]in Body.
       injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned;split;[destruct s;reflexivity|exact Returned].
Qed.
End AguaLInductiveContains.
Print Assumptions AguaLInductiveContains.inductive_contains.
