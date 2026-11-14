(* Exact occurrence coordinates under a source frame truncation.  The
   argument list is retained, including proof-valued index arguments. *)
open Con_leche;;
open Source_recursive_occurrence_slots;;
let SOURCE_DROP_FRAME = new_definition
 `source_dropFrame n (rho:num->V) = \i. rho(i+n)`;;
let SOURCE_DROP_REL = new_definition
 `source_dropRel n (r:(num->V)->(num->V)->bool) sigma sigma' <=>
   ?rho rho'. r rho rho' /\ sigma=source_dropFrame n rho /\ sigma'=source_dropFrame n rho'`;;
let SOURCE_LIFT_OCCURRENCE = new_definition
 `source_liftOccurrence n (occ:num#V list#V)=(FST occ+n,SND occ)`;;
let SOURCE_RAISE_OCCURRENCE = new_definition
 `source_raiseOccurrence n (q:num->num->bool) i arity <=> ?j. i=j+n /\ q j arity`;;
let SOURCE_DROP_FRAME_SHIFT = prove
 (`!n. !rho:num->V. source_dropFrame n rho=shiftE n 0 rho`,
  REWRITE_TAC[FUN_EQ_THM;SOURCE_DROP_FRAME;shiftE;LT]);;
let SOURCE_DROP_FRAME_CONS = prove
 (`!xs:V list. !rho:num->V. source_dropFrame(LENGTH xs)(source_consValues xs rho)=rho`,
  REWRITE_TAC[FUN_EQ_THM;SOURCE_DROP_FRAME] THEN MESON_TAC[SOURCE_CONS_VALUES_OUTER;ADD_SYM]);;
let SOURCE_OCC_HOLDS_DROP = prove
 (`!S n rho occ. source_occHolds S(source_dropFrame n rho)occ <=>
   source_occHolds S rho(source_liftOccurrence n occ)`,
  REWRITE_TAC[SOURCE_OCC_HOLDS;SOURCE_DROP_FRAME;SOURCE_LIFT_OCCURRENCE;FST;SND]);;
let SOURCE_OCC_ADM_RAISE = prove
 (`!q n occ. source_occAdm(source_raiseOccurrence n q)(source_liftOccurrence n occ) <=> source_occAdm q occ`,
  REWRITE_TAC[SOURCE_OCC_ADM;SOURCE_RAISE_OCCURRENCE;SOURCE_LIFT_OCCURRENCE;FST;SND;EQ_ADD_RCANCEL] THEN MESON_TAC[]);;
let SOURCE_CLOSED_OCCURRENCE_ADD = prove
 (`!ctx prog d n i arity. source_closedOccurrence ctx prog d i arity ==>
   source_closedOccurrence ctx prog(d+n)(i+n)arity`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLOSED_OCCURRENCE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(d+n)-1-(i+n)=d-1-i` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM SOURCE_SUB_ASSOC] THEN ASM_SIMP_TAC[SOURCE_OFFSET_ADD;ADD_SUB];
    ASM_REWRITE_TAC[LT_ADD_RCANCEL] THEN EXISTS_TAC `h:source_nest_hole` THEN ASM_REWRITE_TAC[]]);;
let SOURCE_DROP_REL_PAIR = prove
 (`!n r rho rho'. r rho rho' ==>
   source_dropRel n r(source_dropFrame n rho)(source_dropFrame n rho')`,
  REWRITE_TAC[SOURCE_DROP_REL] THEN MESON_TAC[]);;
let SOURCE_DROP_REL_SYMM = prove
 (`!n. !r:(num->V)->(num->V)->bool.
   (!rho rho'. r rho rho' ==> r rho' rho) ==>
   !s s'. source_dropRel n r s s' ==> source_dropRel n r s' s`,
  REWRITE_TAC[SOURCE_DROP_REL] THEN MESON_TAC[]);;
let SOURCE_DROP_REL_LEFT_REFL = prove
 (`!n. !r:(num->V)->(num->V)->bool.
   (!rho rho'. r rho rho' ==> r rho rho) ==>
   !s s'. source_dropRel n r s s' ==> source_dropRel n r s s`,
  REWRITE_TAC[SOURCE_DROP_REL] THEN MESON_TAC[]);;
let SOURCE_OCC_PT_FREE_DROP = prove
 (`!S n q r. source_occPtFree S(source_raiseOccurrence n q)r ==>
   source_occPtFree S q(source_dropRel n r)`,
  REWRITE_TAC[SOURCE_OCC_PT_FREE;SOURCE_DROP_REL;SOURCE_DROP_FRAME;SOURCE_RAISE_OCCURRENCE] THEN
  MESON_TAC[]);;

let source_recursive_frame_shift_theorems = [
 "SOURCE_DROP_FRAME_SHIFT",SOURCE_DROP_FRAME_SHIFT;
 "SOURCE_DROP_FRAME_CONS",SOURCE_DROP_FRAME_CONS;
 "SOURCE_OCC_HOLDS_DROP",SOURCE_OCC_HOLDS_DROP;
 "SOURCE_OCC_ADM_RAISE",SOURCE_OCC_ADM_RAISE;
 "SOURCE_CLOSED_OCCURRENCE_ADD",SOURCE_CLOSED_OCCURRENCE_ADD;
 "SOURCE_DROP_REL_PAIR",SOURCE_DROP_REL_PAIR;
 "SOURCE_DROP_REL_SYMM",SOURCE_DROP_REL_SYMM;
 "SOURCE_DROP_REL_LEFT_REFL",SOURCE_DROP_REL_LEFT_REFL;
 "SOURCE_OCC_PT_FREE_DROP",SOURCE_OCC_PT_FREE_DROP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE FRAME SHIFT VERIFIED] %s\n%!" name)source_recursive_frame_shift_theorems;;
