(* A concrete parameter valuation extended by the block's hole values.
   The constructor theorem now derives frame coherence from the actual
   pushes; no semantic frame-preservation premise remains. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_tuple;;
open Set_model_access;;
open Source_hole_frames;;
open Source_hole_spines;;
open Source_hole_closing;;
open Source_hole_assignments;;
open Source_ctor_operator;;
open Source_ctor_access;;
open Source_nonrecursive_fields;;
open Source_nonrecursive_bounds;;
let SOURCE_PUSHED_CTOR_FRAME = new_definition
 `source_pushedCtorFrame(holeVals:(num->V)->V list)(rho:num->V)x=source_consValues(holeVals x)rho`;;
let SOURCE_PUSHED_CTOR_FRAME_AGREE = prove
 (`!n k holeVals rho x y. (!z:num->V. LENGTH(holeVals z)=k) ==>
   source_agreeOff(source_closedHoles(n+k)n(n+k))
    (source_pushedCtorFrame holeVals rho x)(source_pushedCtorFrame holeVals rho y)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_PUSHED_CTOR_FRAME] THEN
  MATCH_MP_TAC SOURCE_PUSHED_HOLES_AGREE THEN ASM_REWRITE_TAC[]);;
let SOURCE_PUSHED_NONRECURSIVE_CONSTRUCTOR = prove
 (`!S cval env phi w n k iws indices holeVals rho fields results m idx j fs xs. SetTheory S /\
   (!z:num->V. LENGTH(holeVals z)=k) /\
   (!m j fs. m<k /\ source_nthOption(fields m)j=SOME fs ==>
    source_teleNoHoles(source_closedHoles(n+k)n(n+k))fs /\
    ALL(source_noHoles(source_afterHoles(source_closedHoles(n+k)n(n+k))fs))(source_getDefault(results m)j[])) /\
   (!m j fs. m<k /\ source_nthOption(fields m)j=SOME fs /\ ~(w=0) ==>
    source_fieldBounds S cval env phi
     (source_pushedCtorFrame holeVals rho(c_emptyTup(st_core S)indices))w fs) /\
   m<k /\ st_mem S idx(indices m) /\
   source_ctorFitsAt S cval env phi iws(source_pushedCtorFrame holeVals rho)fields results
    (source_ctorCarrier S cval env phi w k iws indices(source_pushedCtorFrame holeVals rho)fields results)m idx j fs xs ==>
   st_mem S(source_injection S w j xs)
    (st_app S(source_ctorCarrier S cval env phi w k iws indices(source_pushedCtorFrame holeVals rho)fields results m)idx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_NONRECURSIVE_SEED_CONSTRUCTOR THEN
  MAP_EVERY EXISTS_TAC[`source_closedHoles(n+k)n(n+k)`;`fs:kexpr list`] THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_PUSHED_CTOR_FRAME_AGREE THEN ASM_REWRITE_TAC[]);;
let source_pushed_ctor_values_theorems = [
 "SOURCE_PUSHED_CTOR_FRAME_AGREE",SOURCE_PUSHED_CTOR_FRAME_AGREE;
 "SOURCE_PUSHED_NONRECURSIVE_CONSTRUCTOR",SOURCE_PUSHED_NONRECURSIVE_CONSTRUCTOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PUSHED CTOR VALUES VERIFIED] %s\n%!" name)source_pushed_ctor_values_theorems;;
