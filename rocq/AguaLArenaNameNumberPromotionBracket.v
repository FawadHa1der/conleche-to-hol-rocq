(** Source-only exact pi_nnum/Fn1281 execution decomposition. The real call
    saves arbitrary CTL[1], clears it, invokes intern_nnum and restores the
    identical word. Successful execution supplies both store bounds. No
    interner postcondition, endpoint frame or typed invariant is a premise. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLCoreGrowth
 AguaLArenaPool AguaLArenaWriteRecordValue AguaLArenaMemory AguaLFrontIdGet
 AguaCheckerSourcePart040.
Import ListNotations X64Words AguaL AguaLStage AguaLCoreGrowth
 AguaLArenaPool AguaLArenaWriteRecordValue AguaLArenaMemory AguaLFrontIdGet.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNameNumberPromotionBracket.

Definition piNNumBody :=
 Seq(Assign 2(Ld64 1(Const(W 1))))
 (Seq(St64 1(Const(W 1))(Const(W 0)))
 (Seq(Call[3%nat]"intern_nnum"[Var 0;Var 1])
 (Seq(St64 1(Const(W 1))(Var 2))(Return[Var 3])))).
Definition exactPiNNum := FunDecl 2 4 piNNumBody.
Theorem pi_nnum_literal : exactPiNNum=AguaCheckerSourceFn1281.
Proof. reflexivity. Qed.

Definition piNNumCleared s saved :=
 setHeap(setLoc s 2 saved)(set64(heap s)(tier0 1)(W 1)(W 0)).
Definition piNNumRestored after values saved :=
 setHeap(setLocs after[3%nat]values)(set64(heap after)(tier0 1)(W 1)saved).
Record PiNNumBracket p k ready saved values after : Prop := {
 pi_nnum_saved_load:ld64(heap ready)(tier0 1)(W 1)=Ok saved;
 pi_nnum_clear_bound:bound(W 1)(words(heap ready)(tier0 1))=true;
 pi_nnum_actual_intern:invoke p k "intern_nnum"[locals ready 0;locals ready 1]
  (piNNumCleared ready saved)=Ok(values,after);
 pi_nnum_restore_bound:bound(W 1)(words(heap after)(tier0 1))=true
}.
Local Opaque word byte U W ld64 set64 bound.

Theorem pi_nnum_body_success p k ready signal final :
 step p k piNNumBody ready=Ok(signal,final) ->
 exists saved values after,PiNNumBracket p k ready saved values after /\
 signal=Returned[hd(W 0)values] /\ final=piNNumRestored after values saved.
Proof.
 intro Run;cbn[piNNumBody step evalE evalArgs bind]in Run.
 destruct(ld64(heap ready)(tier0 1)(W 1))as[saved|error]eqn:Read;
 cbn[bind step evalE evalArgs setLoc locals heap Nat.eqb]in Run;[|discriminate].
 destruct(bound(W 1)(words(heap ready)(tier0 1)))eqn:Clear;
 cbn[bind step evalE evalArgs setHeap setLoc locals heap Nat.eqb]in Run;[|discriminate].
 change(invoke p k "intern_nnum"[locals ready 0;locals ready 1]
   (setHeap(setLoc ready 2 saved)(set64(heap ready)(tier0 1)(W 1)(W 0))))
   with(invoke p k "intern_nnum"[locals ready 0;locals ready 1](piNNumCleared ready saved))in Run.
 destruct(invoke p k "intern_nnum"[locals ready 0;locals ready 1](piNNumCleared ready saved))
  as[[values after]|error]eqn:Call;
 cbn[bind step evalE evalArgs setLocs hd tl setHeap setLoc locals heap Nat.eqb]in Run;[|discriminate].
 pose proof(@invoke_locals _ _ _ _ _ _ _ Call)as Locals.
 assert(Saved:locals after 2=saved).
 { rewrite Locals;unfold piNNumCleared;reflexivity. }
 rewrite Saved in Run.
 destruct(bound(W 1)(words(heap after)(tier0 1)))eqn:Restore;
 cbn[bind step evalE evalArgs setHeap setLoc locals heap Nat.eqb]in Run;[|discriminate].
 injection Run as Signal Final;subst signal final.
 exists saved,values,after;split;[constructor;assumption|].
 split;[reflexivity|unfold piNNumRestored;reflexivity].
Qed.

Theorem pi_nnum_bracket_words p k ready saved values after :
 PiNNumBracket p k ready saved values after ->
 scratchFlag(heap ready)=saved /\
 scratchFlag(heap(piNNumCleared ready saved))=W 0 /\
 scratchFlag(heap(piNNumRestored after values saved))=saved.
Proof.
 intros[Read Clear Call Restore];split.
 - exact(front_id_ld64(heap ready)(tier0 1)(W 1)saved Read).
 - split;unfold scratchFlag,piNNumCleared,piNNumRestored;
   cbn[heap setHeap];apply read_word_here;assumption.
Qed.

Theorem pi_nnum_literal_success p totalFuel state parent num returned final :
 lookup p "pi_nnum"=Some AguaCheckerSourceFn1281 ->
 invoke p(exec p totalFuel)"pi_nnum"[parent;num]state=Ok(returned,final) ->
 locals final=locals state /\ exists fuel saved values after,totalFuel=Datatypes.S fuel /\
 PiNNumBracket p(exec p fuel)(State(heap state)(localsInit[parent;num]))saved values after /\
 returned=[hd(W 0)values] /\ heap final=set64(heap after)(tier0 1)(W 1)saved.
Proof.
 intros Lookup Run;pose proof(@invoke_locals _ _ _ _ _ _ _ Run)as Locals;split;[exact Locals|].
 rewrite <-pi_nnum_literal in Lookup.
 destruct totalFuel as[|fuel];[unfold invoke in Run;rewrite Lookup in Run;discriminate|].
 apply invoke_body with(fd:=exactPiNNum)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Values Final]]]].
 change(step p(exec p fuel)piNNumBody(State(heap state)(localsInit[parent;num]))=Ok(signal,last))in Body.
 destruct(pi_nnum_body_success p(exec p fuel)(State(heap state)(localsInit[parent;num]))signal last Body)
  as[saved[values[after[Bracket[Signal Last]]]]].
 exists fuel,saved,values,after;split;[reflexivity|split;[exact Bracket|split]].
 - rewrite Signal in Values;exact Values.
 - rewrite Final,Last;reflexivity.
Qed.

End AguaLArenaNameNumberPromotionBracket.
Print Assumptions AguaLArenaNameNumberPromotionBracket.pi_nnum_literal.
Print Assumptions AguaLArenaNameNumberPromotionBracket.pi_nnum_body_success.
Print Assumptions AguaLArenaNameNumberPromotionBracket.pi_nnum_bracket_words.
Print Assumptions AguaLArenaNameNumberPromotionBracket.pi_nnum_literal_success.
