(* Source-only fail-closed context operations. No theorem, definition or axiom
   is introduced by this module. Every requested premise must already be an
   actual local theorem, modulo alpha-renaming only. *)
open Con_leche;;
let source_context_theorem (asl,_) tm =
 try snd(List.find(fun(_,th)->aconv(concl th)tm)asl)
 with Not_found -> failwith("Missing exact local premise: "^string_of_term tm);;
let source_context_tactic build goal = build(source_context_theorem goal)goal;;
let source_context_abbrev tm =
 ABBREV_TAC tm THEN SUBGOAL_THEN tm ASSUME_TAC THENL
  [CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC];;
