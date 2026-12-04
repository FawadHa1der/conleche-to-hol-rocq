(** Source-only successful-execution decomposition of exact pi_nstr/Fn1282.
    The optional actual pool_copy0 call occurs BEFORE saving/clearing CTL[1].
    The actual intern_nstr call then runs with the flag cleared, and success
    restores the exact saved word. Both store bounds come from execution.

    Callee return lists are arbitrary here: the source Call takes headD 0.
    No callee postcondition, endpoint equivalence, final heap, or invariant
    is a premise. This is not typed persistent interning, full ArenaD/NWF,
    an abort-restoration guarantee, termination, or physical scratch reset. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLCoreGrowth
 AguaLArenaPool AguaLArenaWriteRecordValue AguaLArenaMemory AguaLFrontIdGet
 AguaCheckerSourcePart040.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLCoreGrowth
 AguaLArenaPool AguaLArenaWriteRecordValue AguaLArenaMemory AguaLFrontIdGet.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNameStringPromotionBracket.

Definition piNStrCopyHead :=
 Ite(Compare Ne(Binary BShr(Var 1)(Const(W 40)))(Const(W 0)))
   (Call[1%nat]"pool_copy0"[Var 1;Var 2])Skip.
Definition piNStrTail :=
 Seq(Assign 3(Ld64 1(Const(W 1))))
 (Seq(St64 1(Const(W 1))(Const(W 0)))
 (Seq(Call[4%nat]"intern_nstr"[Var 0;Var 1;Var 2])
 (Seq(St64 1(Const(W 1))(Var 3))(Return[Var 4])))).
Definition piNStrBody := Seq piNStrCopyHead piNStrTail.
Definition exactPiNStr := FunDecl 3 5 piNStrBody.
Theorem pi_nstr_literal : exactPiNStr=AguaCheckerSourceFn1282.
Proof. reflexivity. Qed.

Definition piNStrLow offset := eqb(poolTier offset)(W 0).
Definition piNStrCleared s saved :=
 setHeap(setLoc s 3 saved)(set64(heap s)(tier0 1)(W 1)(W 0)).
Definition piNStrRestored after values saved :=
 setHeap(setLocs after[4%nat]values)(set64(heap after)(tier0 1)(W 1)saved).

(** These cases are observations of the actual copy-head execution.
    In the taken case the complete successful invocation is retained. *)
Inductive PiNStrCopyReady p k s : state->Prop :=
| PiNStrCopySkipped : piNStrLow(locals s 1)=true -> PiNStrCopyReady p k s s
| PiNStrCopyTaken values after : piNStrLow(locals s 1)=false ->
   invoke p k "pool_copy0"[locals s 1;locals s 2]s=Ok(values,after) ->
   PiNStrCopyReady p k s(setLocs after[1%nat]values).

Record PiNStrBracket p k ready saved values after : Prop := {
 pi_nstr_saved_load : ld64(heap ready)(tier0 1)(W 1)=Ok saved;
 pi_nstr_clear_bound : bound(W 1)(words(heap ready)(tier0 1))=true;
 pi_nstr_actual_intern :
  invoke p k "intern_nstr"[locals ready 0;locals ready 1;locals ready 2]
   (piNStrCleared ready saved)=Ok(values,after);
 pi_nstr_restore_bound : bound(W 1)(words(heap after)(tier0 1))=true
}.
Local Opaque word byte U W ld64 set64 bound poolTier.

Theorem pi_nstr_copy_head_success p k s signal ready :
 step p k piNStrCopyHead s=Ok(signal,ready) ->
 signal=Normal /\ PiNStrCopyReady p k s ready.
Proof.
 intro Run;cbn[piNStrCopyHead step evalC evalCmp evalE evalArgs bind]in Run.
 change(evalBin BShr(locals s 1)(W 40))with(poolTier(locals s 1))in Run.
 change(eqb(poolTier(locals s 1))(W 0))with(piNStrLow(locals s 1))in Run.
 destruct(piNStrLow(locals s 1))eqn:Low;cbn[negb bind step evalE evalArgs]in Run.
 - injection Run as Signal Ready;subst signal ready;split;[reflexivity|].
   apply PiNStrCopySkipped;exact Low.
 - destruct(invoke p k "pool_copy0"[locals s 1;locals s 2]s)
     as[[values after]|error]eqn:Call;cbn[bind]in Run;[|discriminate].
   injection Run as Signal Ready;subst signal ready;split;[reflexivity|].
   exact(PiNStrCopyTaken p k s values after Low Call).
Qed.

Theorem pi_nstr_copy_caller_fields p k s ready : PiNStrCopyReady p k s ready ->
 locals ready 0=locals s 0 /\ locals ready 2=locals s 2.
Proof.
 intro Copy;destruct Copy as[Low|values after Low Call];[split;reflexivity|].
 pose proof(@invoke_locals _ _ _ _ _ _ _ Call)as Locals.
 cbn[setLocs hd tl setLoc locals Nat.eqb];rewrite Locals;split;reflexivity.
Qed.

Theorem pi_nstr_tail_success p k ready signal final :
 step p k piNStrTail ready=Ok(signal,final) ->
 exists saved values after,PiNStrBracket p k ready saved values after /\
 signal=Returned[hd(W 0)values] /\ final=piNStrRestored after values saved.
Proof.
 intro Run;cbn[piNStrTail step evalE evalArgs bind]in Run.
 destruct(ld64(heap ready)(tier0 1)(W 1))as[saved|error]eqn:Read;
 cbn[bind step evalE evalArgs setLoc locals heap Nat.eqb]in Run;[|discriminate].
 destruct(bound(W 1)(words(heap ready)(tier0 1)))eqn:Clear;
 cbn[bind step evalE evalArgs setHeap setLoc locals heap Nat.eqb]in Run;[|discriminate].
 change(invoke p k "intern_nstr"[locals ready 0;locals ready 1;locals ready 2]
   (setHeap(setLoc ready 3 saved)(set64(heap ready)(tier0 1)(W 1)(W 0))))
   with(invoke p k "intern_nstr"[locals ready 0;locals ready 1;locals ready 2]
   (piNStrCleared ready saved))in Run.
 destruct(invoke p k "intern_nstr"[locals ready 0;locals ready 1;locals ready 2]
   (piNStrCleared ready saved))as[[values after]|error]eqn:Call;
 cbn[bind step evalE evalArgs setLocs hd tl setHeap setLoc locals heap Nat.eqb]in Run;[|discriminate].
 pose proof(@invoke_locals _ _ _ _ _ _ _ Call)as Locals.
 assert(Saved:locals after 3=saved).
 { rewrite Locals;unfold piNStrCleared;reflexivity. }
 rewrite Saved in Run.
 destruct(bound(W 1)(words(heap after)(tier0 1)))eqn:Restore;
 cbn[bind step evalE evalArgs setHeap setLoc locals heap Nat.eqb]in Run;[|discriminate].
 injection Run as Signal Final;subst signal final.
 exists saved,values,after;split;[constructor;assumption|].
 split;[reflexivity|unfold piNStrRestored;reflexivity].
Qed.

(** Derived readback facts, including the exact raw saved word rather than
    only its nonzero Boolean interpretation. *)
Theorem pi_nstr_bracket_words p k ready saved values after :
 PiNStrBracket p k ready saved values after ->
 scratchFlag(heap ready)=saved /\
 scratchFlag(heap(piNStrCleared ready saved))=W 0 /\
 scratchFlag(heap(piNStrRestored after values saved))=saved.
Proof.
 intros[Read Clear Call Restore];split.
 - exact(front_id_ld64(heap ready)(tier0 1)(W 1)saved Read).
 - split;unfold scratchFlag,piNStrCleared,piNStrRestored;
   cbn[heap setHeap];apply read_word_here;assumption.
Qed.

Theorem pi_nstr_body_success p k s signal final :
 step p k piNStrBody s=Ok(signal,final) ->
 exists ready saved values after,PiNStrCopyReady p k s ready /\
 PiNStrBracket p k ready saved values after /\
 signal=Returned[hd(W 0)values] /\ final=piNStrRestored after values saved.
Proof.
 intro Run;change(bind(step p k piNStrCopyHead s)
   (fun result=>let '(sig,ready):=result in
     match sig with Normal=>step p k piNStrTail ready|_=>Ok(sig,ready)end)
   =Ok(signal,final))in Run.
 destruct(step p k piNStrCopyHead s)as[[copySignal ready]|error]eqn:Head;
 cbn[bind]in Run;[|discriminate].
 destruct(pi_nstr_copy_head_success p k s copySignal ready Head)as[NormalCopy Copy].
 subst copySignal;cbn in Run.
 destruct(pi_nstr_tail_success p k ready signal final Run)
   as[saved[values[after[Bracket[Signal Final]]]]].
 exists ready,saved,values,after.
 split;[exact Copy|split;[exact Bracket|split;assumption]].
Qed.

(** All fuel values. Actual nested calls use exec fuel after the one outer
    successor. A successful outer invocation restores its caller locals. *)
Theorem pi_nstr_literal_success p totalFuel state parent offset length returned final :
 lookup p "pi_nstr"=Some AguaCheckerSourceFn1282 ->
 invoke p(exec p totalFuel)"pi_nstr"[parent;offset;length]state=Ok(returned,final) ->
 locals final=locals state /\
 exists fuel ready saved values after,totalFuel=Datatypes.S fuel /\
 PiNStrCopyReady p(exec p fuel)(State(heap state)(localsInit[parent;offset;length]))ready /\
 PiNStrBracket p(exec p fuel)ready saved values after /\
 locals ready 0=parent /\ locals ready 2=length /\
 returned=[hd(W 0)values] /\
 heap final=set64(heap after)(tier0 1)(W 1)saved.
Proof.
 intros Lookup Run;pose proof(@invoke_locals _ _ _ _ _ _ _ Run)as Locals;split;[exact Locals|].
 rewrite <-pi_nstr_literal in Lookup.
 destruct totalFuel as[|fuel];
 [unfold invoke in Run;rewrite Lookup in Run;discriminate|].
 apply invoke_body with(fd:=exactPiNStr)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Values Final]]]].
 change(step p(exec p fuel)piNStrBody
   (State(heap state)(localsInit[parent;offset;length]))=Ok(signal,last))in Body.
 destruct(pi_nstr_body_success p(exec p fuel)
   (State(heap state)(localsInit[parent;offset;length]))signal last Body)
   as[ready[saved[values[after[Copy[Bracket[Signal Last]]]]]]].
 pose proof(pi_nstr_copy_caller_fields p(exec p fuel)
   (State(heap state)(localsInit[parent;offset;length]))ready Copy)as[Parent Length].
 cbn[locals localsInit nth]in Parent,Length.
 exists fuel,ready,saved,values,after.
 split;[reflexivity|split;[exact Copy|split;[exact Bracket|]]].
 split;[exact Parent|split;[exact Length|split]].
 - rewrite Signal in Values;exact Values.
 - rewrite Final,Last;reflexivity.
Qed.

End AguaLArenaNameStringPromotionBracket.
Print Assumptions AguaLArenaNameStringPromotionBracket.pi_nstr_literal_success.
Print Assumptions AguaLArenaNameStringPromotionBracket.pi_nstr_bracket_words.
