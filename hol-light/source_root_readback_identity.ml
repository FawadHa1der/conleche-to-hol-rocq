(* Root restoration reads the actual installed named member prefixes.
   Their values replace exactly the canonical member slots. *)
open Con_leche;;
open Source_readback_identity;;
open Source_partial_reading;;
open Source_nest_context;;
open Source_bound_variables;;
open Source_ctor_position_metadata;;
open Source_nat_reduction;;
let SOURCE_BOUND_PARAMETER_VALUES = prove
 (`!ds holes S cval env phi d rho.
   source_boundVariables(APPEND ds holes) ==>
   MAP(\a. interp S cval env(source_readAt d a)phi rho)ds=
    list_of_seq(\i. rho(d-1-i))(LENGTH ds)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LIST_EQ;LENGTH_MAP;LENGTH_LIST_OF_SEQ] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[EL_MAP;EL_LIST_OF_SEQ] THEN
  SUBGOAL_THEN `source_nthOption(APPEND(ds:kexpr list)holes)i=SOME(EL i ds)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_NTH_OPTION_RUN;EL_APPEND;LENGTH_APPEND] THEN ASM_MESON_TAC[LTE_TRANS;LE_ADD];ALL_TAC] THEN
  SUBGOAL_THEN `?ty. EL i(ds:kexpr list)=EFVar i ty` (X_CHOOSE_THEN `ty:kexpr` SUBST1_TAC) THENL
   [ASM_MESON_TAC[SOURCE_BOUND_VARIABLES];
    REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSEN;interp;ADD_CLAUSES]]);;
let SOURCE_ROOT_READBACK_SELF = prove
 (`!S cval env phi ctx holes rho.
   source_nameNodup(source_ctxNames ctx) /\
   source_boundVariables(APPEND(source_ctxParams ctx)holes) /\
   LENGTH(source_ctxParams ctx)=source_ctxNumParams ctx /\
   (!c m. source_findIndex c(source_ctxNames ctx)=SOME m ==>
     spine_apps S(interp S cval env(EConst c(MAP LParam(source_ctxLps ctx)))phi rho)
      (list_of_seq(\i. rho(source_hiAt ctx 0-1-i))(source_ctxNumParams ctx))=
     rho(source_hiAt ctx 0-1-(source_ctxNumParams ctx+m))) ==>
   source_readbackFrame S cval env phi(source_nestHoleImg ctx[])(source_hiAt ctx 0)(source_hiAt ctx 0)rho=rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_READBACK_FRAME_SELF THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[SOURCE_NEST_HOLE_IMG] THEN ASM_CASES_TAC `source_ctxNumParams ctx<=i` THEN
  ASM_REWRITE_TAC[SOURCE_PARTIAL_IMAGE;SOURCE_NEST_HOLE_IMG] THENL
   [SUBGOAL_THEN `i-source_ctxNumParams ctx<LENGTH(source_ctxNames ctx)` ASSUME_TAC THENL
     [UNDISCH_TAC `i<source_hiAt ctx 0` THEN
      REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES] THEN ASM_MESON_TAC[SUB_ADD;LT_ADD_LCANCEL;ADD_SYM];ALL_TAC] THEN
    SUBGOAL_THEN `source_findIndex(EL(i-source_ctxNumParams ctx)(source_ctxNames ctx))(source_ctxNames ctx)=
      SOME(i-source_ctxNumParams ctx)` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_NTH_FIND_INDEX THEN ASM_REWRITE_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_GET_DEFAULT;SOURCE_READ_MKAPPN;SOURCE_READ_AT;SOURCE_CLOSEN;SPINE_INTERP_APPS;GSYM MAP_o;o_DEF] THEN
    REWRITE_TAC[GSYM SOURCE_READ_AT] THEN
    MP_TAC(SPECL[`source_ctxParams ctx`;`holes:kexpr list`;`S:st_ops`;`cval:kname->(kname->num)->V`;
      `env:kenv`;`phi:kname->num`;`source_hiAt ctx 0`;`rho:num->V`]SOURCE_BOUND_PARAMETER_VALUES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `source_ctxNumParams ctx+(i-source_ctxNumParams ctx)=i` ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[ADD_SYM] THEN ASM_SIMP_TAC[SUB_ADD];ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL[`EL(i-source_ctxNumParams ctx)(source_ctxNames ctx)`;`i-source_ctxNumParams ctx`]) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSEN;interp;ADD_CLAUSES]]);;
let source_root_readback_identity_theorems=[
 "SOURCE_BOUND_PARAMETER_VALUES",SOURCE_BOUND_PARAMETER_VALUES;
 "SOURCE_ROOT_READBACK_SELF",SOURCE_ROOT_READBACK_SELF];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ROOT READBACK IDENTITY VERIFIED] %s\n%!" name)source_root_readback_identity_theorems;;
