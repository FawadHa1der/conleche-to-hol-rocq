(** The original vi_nested traversal returns exactly whether the remaining
    physical source type records contain a nonzero nested-type count. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFirstCallAccepted
 AguaLFrontIdGet AguaLFrontInductiveTypeStored AguaLFrontInductiveTypeVector AguaLFrontInductiveRecTraversalCode
 AguaLFrontInductiveRecTraversalSource AguaLFrontInductiveNestedSource AguaLInductiveTelescope.
Import ListNotations ScanTypes X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFirstCallAccepted
 AguaLFrontIdGet AguaLFrontInductiveTypeStored AguaLFrontInductiveTypeVector AguaLFrontInductiveRecTraversalCode
 AguaLFrontInductiveRecTraversalSource AguaLFrontInductiveNestedSource AguaLInductiveTelescope.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInductiveNested.
Local Opaque U W add mul eqb ld64 exec invoke.
Theorem inductive_nested p fuel:lookup p "vi_nested"=Some exactViNested->
 forall s base records start returned final,TypeVector(heap s)base records->
 Z.of_nat(List.length records)<wordModulus->Z.of_nat start<wordModulus->
 invoke p(exec p fuel)"vi_nested"[base;W(Z.of_nat(List.length records));W(Z.of_nat start)]s=Ok(returned,final)->
 final=s/\returned=[if nestedFrom records start then W 1 else W 0].
Proof.
 intro Lookup;induction fuel as[|fuel IH];intros s base records start returned final Records CountBound StartBound Run.
 - exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run).
 - apply invoke_body with(fd:=exactViNested)in Run;[|exact Lookup].
   destruct Run as[signal[last[Body[Returned Final]]]].
   change(step p(exec p fuel)viNestedBody(State(heap s)(localsInit[base;W(Z.of_nat(List.length records));W(Z.of_nat start)]))=Ok(signal,last))in Body.
   set(initial:=State(heap s)(localsInit[base;W(Z.of_nat(List.length records));W(Z.of_nat start)]))in *.
   unfold viNestedBody in Body;cbn[step evalC evalCmp evalE evalBin evalArgs bind initial heap locals localsInit nth]in Body.
   rewrite !U_W,!Z.mod_small in Body by lia.
   destruct(Z.leb(Z.of_nat(List.length records))(Z.of_nat start))eqn:Done;cbn[bind]in Body.
   + apply Z.leb_le in Done;injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned.
     split;[destruct s;reflexivity|rewrite(nested_from_empty records start ltac:(lia));exact Returned].
   + apply Z.leb_gt in Done;destruct(nth_error records start)as[record|]eqn:Record;[|apply nth_error_None in Record;lia].
     destruct(Records start record Record)as[Owned Stored].
     pose proof(Stored 8%nat ltac:(lia))as[Cell Bound];cbn[TypeFieldStored typeFieldValue typeFieldOffset]in Cell,Bound.
     change(readWord(heap s)(tier0 70)(add(typeAddress base start)(W 9))=W(Z.of_nat(typeNumNested record)))in Cell.
     cbn[initial heap locals localsInit nth]in Body;rewrite type_address_word in Body.
     destruct(ld64(heap s)(tier0 70)(add(typeAddress base start)(W 9)))as[value|error]eqn:Read;cbn[bind]in Body;[|discriminate].
     pose proof(front_id_ld64 _ _ _ _ Read)as Value;rewrite Cell in Value;subst value.
     rewrite(bounded_natural_zero(typeNumNested record)Bound)in Body.
     rewrite(nested_from_current records start record Record);unfold nestedType.
     destruct(Nat.eqb(typeNumNested record)0)eqn:Zero;cbn[negb orb bind]in Body|-*.
     * cbn[initial heap locals localsInit nth]in Body;rewrite successor_word in Body.
       match type of Body with context[invoke ?program ?continuation "vi_nested" ?args ?state]=>
        destruct(invoke program continuation "vi_nested" args state)as[[values after]|error]eqn:Call
       end;cbn[bind]in Body;[|discriminate].
       destruct(IH initial base records(Datatypes.S start)values after Records CountBound ltac:(rewrite Nat2Z.inj_succ;lia)Call)
        as[After Values];subst after values;cbn[setLocs setLoc heap locals Nat.eqb hd tl]in Body.
       injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned;split;[destruct s;reflexivity|exact Returned].
     * injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned;split;[destruct s;reflexivity|exact Returned].
Qed.
End AguaLInductiveNested.
Print Assumptions AguaLInductiveNested.inductive_nested.
