(** Source-only exact pi_nanon/Fn1280 execution decomposition. The real call
    saves arbitrary CTL[1], clears it, invokes intern_nanon and restores the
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
Module AguaLArenaNameAnonPromotionBracket.

Definition piNAnonBody :=
 Seq(Assign 0(Ld64 1(Const(W 1))))
 (Seq(St64 1(Const(W 1))(Const(W 0)))
 (Seq(Call[1%nat]"intern_nanon"[])
 (Seq(St64 1(Const(W 1))(Var 0))(Return[Var 1])))).
Definition exactPiNAnon := FunDecl 0 2 piNAnonBody.
Theorem pi_nanon_literal : exactPiNAnon=AguaCheckerSourceFn1280.
Proof. reflexivity. Qed.

Definition piNAnonCleared s saved :=
 setHeap(setLoc s 0 saved)(set64(heap s)(tier0 1)(W 1)(W 0)).
Definition piNAnonRestored after values saved :=
 setHeap(setLocs after[1%nat]values)(set64(heap after)(tier0 1)(W 1)saved).
Record PiNAnonBracket p k ready saved values after : Prop := {
 pi_nanon_saved_load:ld64(heap ready)(tier0 1)(W 1)=Ok saved;
 pi_nanon_clear_bound:bound(W 1)(words(heap ready)(tier0 1))=true;
 pi_nanon_actual_intern:invoke p k "intern_nanon"[]
  (piNAnonCleared ready saved)=Ok(values,after);
 pi_nanon_restore_bound:bound(W 1)(words(heap after)(tier0 1))=true
}.
Local Opaque word byte U W ld64 set64 bound.

Theorem pi_nanon_body_success p k ready signal final :
 step p k piNAnonBody ready=Ok(signal,final) ->
 exists saved values after,PiNAnonBracket p k ready saved values after /\
 signal=Returned[hd(W 0)values] /\ final=piNAnonRestored after values saved.
Proof.
 intro Run;cbn[piNAnonBody step evalE evalArgs bind]in Run.
 destruct(ld64(heap ready)(tier0 1)(W 1))as[saved|error]eqn:Read;
 cbn[bind step evalE evalArgs setLoc locals heap Nat.eqb]in Run;[|discriminate].
 destruct(bound(W 1)(words(heap ready)(tier0 1)))eqn:Clear;
 cbn[bind step evalE evalArgs setHeap setLoc locals heap Nat.eqb]in Run;[|discriminate].
 change(invoke p k "intern_nanon"[]
   (setHeap(setLoc ready 0 saved)(set64(heap ready)(tier0 1)(W 1)(W 0))))
   with(invoke p k "intern_nanon"[](piNAnonCleared ready saved))in Run.
 destruct(invoke p k "intern_nanon"[](piNAnonCleared ready saved))
  as[[values after]|error]eqn:Call;
 cbn[bind step evalE evalArgs setLocs hd tl setHeap setLoc locals heap Nat.eqb]in Run;[|discriminate].
 pose proof(@invoke_locals _ _ _ _ _ _ _ Call)as Locals.
 assert(Saved:locals after 0=saved).
 { rewrite Locals;unfold piNAnonCleared;reflexivity. }
 rewrite Saved in Run.
 destruct(bound(W 1)(words(heap after)(tier0 1)))eqn:Restore;
 cbn[bind step evalE evalArgs setHeap setLoc locals heap Nat.eqb]in Run;[|discriminate].
 injection Run as Signal Final;subst signal final.
 exists saved,values,after;split;[constructor;assumption|].
 split;[reflexivity|unfold piNAnonRestored;reflexivity].
Qed.

Theorem pi_nanon_bracket_words p k ready saved values after :
 PiNAnonBracket p k ready saved values after ->
 scratchFlag(heap ready)=saved /\
 scratchFlag(heap(piNAnonCleared ready saved))=W 0 /\
 scratchFlag(heap(piNAnonRestored after values saved))=saved.
Proof.
 intros[Read Clear Call Restore];split.
 - exact(front_id_ld64(heap ready)(tier0 1)(W 1)saved Read).
 - split;unfold scratchFlag,piNAnonCleared,piNAnonRestored;
   cbn[heap setHeap];apply read_word_here;assumption.
Qed.

Theorem pi_nanon_literal_success p totalFuel state returned final :
 lookup p "pi_nanon"=Some AguaCheckerSourceFn1280 ->
 invoke p(exec p totalFuel)"pi_nanon"[]state=Ok(returned,final) ->
 locals final=locals state /\ exists fuel saved values after,totalFuel=Datatypes.S fuel /\
 PiNAnonBracket p(exec p fuel)(State(heap state)(localsInit[]))saved values after /\
 returned=[hd(W 0)values] /\ heap final=set64(heap after)(tier0 1)(W 1)saved.
Proof.
 intros Lookup Run;pose proof(@invoke_locals _ _ _ _ _ _ _ Run)as Locals;split;[exact Locals|].
 rewrite <-pi_nanon_literal in Lookup.
 destruct totalFuel as[|fuel];[unfold invoke in Run;rewrite Lookup in Run;discriminate|].
 apply invoke_body with(fd:=exactPiNAnon)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Values Final]]]].
 change(step p(exec p fuel)piNAnonBody(State(heap state)(localsInit[]))=Ok(signal,last))in Body.
 destruct(pi_nanon_body_success p(exec p fuel)(State(heap state)(localsInit[]))signal last Body)
  as[saved[values[after[Bracket[Signal Last]]]]].
 exists fuel,saved,values,after;split;[reflexivity|split;[exact Bracket|split]].
 - rewrite Signal in Values;exact Values.
 - rewrite Final,Last;reflexivity.
Qed.

End AguaLArenaNameAnonPromotionBracket.
Print Assumptions AguaLArenaNameAnonPromotionBracket.pi_nanon_literal.
Print Assumptions AguaLArenaNameAnonPromotionBracket.pi_nanon_body_success.
Print Assumptions AguaLArenaNameAnonPromotionBracket.pi_nanon_bracket_words.
Print Assumptions AguaLArenaNameAnonPromotionBracket.pi_nanon_literal_success.
