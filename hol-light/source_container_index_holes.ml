(* The executed N2 guard excludes hole positions from each actual raw
   index domain. Closing tracks every dependent binder, without recovering
   domain information from a semantic Pi or proof-value membership. *)
open Con_leche;;
open Source_hole_closing;;
open Source_nonrecursive_fields;;
open Source_closed_field_telescope;;
let SOURCE_CLOSED_FIELDS_NO_HOLES = prove
 (`!fs d k body names lo hi p.
   source_fvarRange(source_mkPis fs body)<=d /\ source_bvarBound(source_mkPis fs body)<=k /\
   ALL(\A. ~source_nestOcc names lo hi A)fs /\
   (!i. i<k ==> ~p i) /\ (!i. i<d /\ ~(lo<=i /\ i<hi) ==> ~p(k+(d-1-i))) ==>
   source_teleNoHoles p(source_closedFields d k fs)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CLOSED_FIELDS;SOURCE_TELE_NO_HOLES];ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_MK_PIS;SOURCE_FVARRANGE;SOURCE_BVARBOUND;UC_MAX_LE;SOURCE_PRE_LE;ALL;
    SOURCE_CLOSED_FIELDS;SOURCE_TELE_NO_HOLES] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_CLOSE_NO_HOLES THEN
    MAP_EVERY EXISTS_TAC[`names:kname list`;`lo:num`;`hi:num`] THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MATCH_MP_TAC o SPECL[`d:num`;`SUC k`;`body:kexpr`;`names:kname list`;
      `lo:num`;`hi:num`;`source_shiftHole p`]) THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_HOLE_BOUND_SHIFT;SOURCE_HOLE_FREE_SHIFT]]);;
let SOURCE_READ_PI_FIELDS_NO_HOLES = prove
 (`!e d names lo hi. source_fvarRange e<=d /\ source_bvarBound e=0 /\
   ~EX(source_nestOcc names lo hi)(FST(source_piBinders e)) ==>
   source_teleNoHoles(source_closedHoles d lo hi)
    (source_readCtorFields d(LENGTH(FST(source_piBinders e)))e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`FST(source_piBinders e)`;`d:num`;`SND(source_piBinders e)`]SOURCE_READ_CTOR_MK_PIS) THEN
  REWRITE_TAC[SOURCE_PI_BINDERS_REBUILD] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `ALL(\A. ~source_nestOcc names lo hi A)(FST(source_piBinders e))` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALL_MEM;EX_MEM];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_CLOSED_FIELDS_NO_HOLES THEN
  MAP_EVERY EXISTS_TAC[`SND(source_piBinders e)`;`names:kname list`;`lo:num`;`hi:num`] THEN
  ASM_REWRITE_TAC[SOURCE_PI_BINDERS_REBUILD;LE_REFL;LT;ADD_CLAUSES] THEN
  REWRITE_TAC[SOURCE_CLOSED_HOLES] THEN MESON_TAC[SOURCE_HOLE_REVERSE_INDEX]);;
let SOURCE_NEST_INDEX_GUARD = prove
 (`!ctx hi key ni ty. source_nestInstType ctx hi key=INR(ni,ty) ==>
   ~EX(source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)hi)(FST(source_piBinders ty))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_INST_TYPE;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;
    SOURCE_GUARD_RUN;injectivity "sum";PAIR_EQ] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;
let SOURCE_NEST_INDEX_CLOSED_HOLES = prove
 (`!ctx hi key ni ty d. source_nestInstType ctx hi key=INR(ni,ty) /\
   source_fvarRange ty<=d /\ source_bvarBound ty=0 ==>
   source_teleNoHoles(source_closedHoles d(source_ctxNumParams ctx)hi)(source_readCtorFields d ni ty)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ni=LENGTH(FST(source_piBinders ty))` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_INST_TYPE_SORT];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_READ_PI_FIELDS_NO_HOLES THEN EXISTS_TAC `source_ctxNames ctx` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_NEST_INDEX_GUARD]);;
let source_container_index_holes_theorems=[
 "SOURCE_CLOSED_FIELDS_NO_HOLES",SOURCE_CLOSED_FIELDS_NO_HOLES;
 "SOURCE_READ_PI_FIELDS_NO_HOLES",SOURCE_READ_PI_FIELDS_NO_HOLES;
 "SOURCE_NEST_INDEX_GUARD",SOURCE_NEST_INDEX_GUARD;
 "SOURCE_NEST_INDEX_CLOSED_HOLES",SOURCE_NEST_INDEX_CLOSED_HOLES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER INDEX HOLES VERIFIED] %s\n%!" name)source_container_index_holes_theorems;;
