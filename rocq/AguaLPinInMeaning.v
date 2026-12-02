(** A successful literal pin scan returns precisely source-name membership.
    Canonical physical name stores justify each concrete handle comparison. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
 AguaLFirstCallAccepted AguaLArenaNameGraph AguaLArenaNameStores AguaLFrontNameMeaning
 AguaLFrontPersistentNameEquality AguaLFrontInductiveDuplicateSource AguaLFrontIdGet
 AguaLRomNamePins AguaLRomNamesPins AguaLPinInCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
 AguaLFirstCallAccepted AguaLArenaNameGraph AguaLArenaNameStores AguaLFrontNameMeaning
 AguaLFrontPersistentNameEquality AguaLFrontInductiveDuplicateSource AguaLFrontIdGet
 AguaLRomNamePins AguaLRomNamesPins AguaLPinInCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPinInMeaning.
Local Opaque U W add eqb ld64 exec invoke.
Theorem execution_from p fuel:lookup p "pin_in"=Some exactPinIn->
 forall before graph s key name base limit names values final,
 NameStores graph before->nameScratchOpen graph=false->FrontNameMeaning before key name->
 NamesPinned before base names->
 (forall index,readWord(heap s)(tier0 128)index=readWord before(tier0 128)index)->
 U limit=U base+Z.of_nat(List.length names)->
 invoke p(exec p fuel)"pin_in"[key;base;limit]s=Ok(values,final)->
 final=s/\values=[if Syntax.Name_mem name names then W 1 else W 0].
Proof.
 intro Lookup;induction fuel as[|fuel IH];intros before graph s key name base limit names values final Stores Closed Key Pins PinReads Range Run.
 - exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run).
 - apply invoke_body with(fd:=exactPinIn)in Run;[|exact Lookup].
   destruct Run as[signal[last[Body[Returned Final]]]].
   change(step p(exec p fuel)pinInBody(State(heap s)(localsInit[key;base;limit]))=Ok(signal,last))in Body.
   set(initial:=State(heap s)(localsInit[key;base;limit]))in *.
   unfold pinInBody in Body;cbn[step evalC evalCmp evalE evalBin evalArgs bind initial heap locals localsInit nth]in Body.
   destruct(ld64(heap s)(tier0 128)(W 0))as[ready|error]eqn:Ready;cbn[bind]in Body;[|discriminate].
   destruct(eqb ready(W 0))eqn:Initialized;cbn[step evalC evalCmp evalE evalBin evalArgs bind initial heap locals localsInit nth]in Body;[discriminate|].
   destruct names as[|current rest].
   + assert(Done:Z.leb(U limit)(U base)=true)by(apply Z.leb_le;cbn[List.length]in Range;lia).
     rewrite Done in Body;cbn[bind]in Body;injection Body as Signal Last;subst signal last final.
     cbn[retVal]in Returned;split;[destruct s;reflexivity|exact Returned].
   + assert(More:Z.leb(U limit)(U base)=false)by(apply Z.leb_gt;cbn[List.length]in Range;rewrite Nat2Z.inj_succ in Range;lia).
     rewrite More in Body;cbn[step evalC evalCmp evalE evalBin evalArgs bind initial heap locals localsInit nth]in Body;destruct Pins as[Current Rest].
     destruct(ld64(heap s)(tier0 128)base)as[value|error]eqn:Read;cbn[step evalC evalCmp evalE evalBin evalArgs bind initial heap locals localsInit nth]in Body;[|discriminate].
     pose proof(front_id_ld64 _ _ _ _ Read)as Value;subst value;unfold NamePinAt in Current.
     rewrite(PinReads base)in Body.
     rewrite(comparison graph before _ key current name Stores Closed Current Key)in Body.
     rewrite(name_comparison_symmetric current name)in Body.
     cbn[Syntax.Name_mem];destruct(Syntax.Name_eqb name current)eqn:Equal;cbn[orb step evalC evalCmp evalE evalBin evalArgs bind initial heap locals localsInit nth]in Body|-*.
     * injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned.
       split;[destruct s;reflexivity|exact Returned].
     * assert(Advance:U(add base(W 1))=U base+1).
       { rewrite add_unsigned;change((U base+1)mod wordModulus=U base+1);apply Z.mod_small.
         pose proof(U_range base);pose proof(U_range limit);cbn[List.length]in Range;rewrite Nat2Z.inj_succ in Range;lia. }
       match type of Body with context[invoke ?program ?continuation "pin_in" ?args ?state]=>
         destruct(invoke program continuation "pin_in" args state)as[[returned after]|error]eqn:Call
       end;cbn[bind]in Body;[|discriminate].
       assert(Remaining:U limit=U(add base(W 1))+Z.of_nat(List.length rest)).
       { rewrite Advance;cbn[List.length]in Range;rewrite Nat2Z.inj_succ in Range;lia. }
       destruct(IH before graph initial key name(add base(W 1))limit rest returned after Stores Closed Key Rest PinReads Remaining Call)
         as[After Values];subst after returned;cbn[step evalC evalCmp evalE evalBin evalArgs bind initial heap locals localsInit nth setLocs setLoc Nat.eqb hd tl]in Body.
       injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned.
       split;[destruct s;reflexivity|exact Returned].
Qed.
Theorem execution p fuel:lookup p "pin_in"=Some exactPinIn->
 forall graph s key name base limit names values final,
 NameStores graph(heap s)->nameScratchOpen graph=false->FrontNameMeaning(heap s)key name->
 NamesPinned(heap s)base names->U limit=U base+Z.of_nat(List.length names)->
 invoke p(exec p fuel)"pin_in"[key;base;limit]s=Ok(values,final)->
 final=s/\values=[if Syntax.Name_mem name names then W 1 else W 0].
Proof.
 intros Lookup graph s key name base limit names values final Stores Closed Key Pins Range Run.
 exact(execution_from p fuel Lookup(heap s)graph s key name base limit names values final
  Stores Closed Key Pins(fun _=>eq_refl)Range Run).
Qed.
End AguaLPinInMeaning.
Print Assumptions AguaLPinInMeaning.execution_from.
Print Assumptions AguaLPinInMeaning.execution.
