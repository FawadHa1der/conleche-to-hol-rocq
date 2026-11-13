(* Positive-level constructor projections skip the tag and recover the
   unchanged normalized payload, including its final proof terminator. *)
open Con_leche;;
open Set_model_taggedsum;;
open Source_ctor_sums;;
open Source_major;;
let SOURCE_INDICES_LENGTH = prove
 (`!n. LENGTH(source_indices n)=n`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_INDICES;LENGTH;LENGTH_APPEND;ADD_CLAUSES]);;
let SOURCE_INDICES_EL = prove
 (`!n i. i<n ==> EL i(source_indices n)=i`,
  INDUCT_TAC THENL [REWRITE_TAC[LT];ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `i<n \/ i=n` DISJ_CASES_TAC THENL [ASM_MESON_TAC[LT_SUC_LE;LE_LT];ALL_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_INDICES;EL_APPEND;SOURCE_INDICES_LENGTH;LT_REFL;SUB_REFL;EL;HD]);;
let SOURCE_INJECTION_TAG = prove
 (`!S w j xs. SetTheory S /\ ~(w=0) ==>
   st_proj S 0(source_injection S w j xs)=c_vnat(st_core S)j`,
  SIMP_TAC[SOURCE_INJECTION;c_inj;GSYM ST_OPAIR_CORE;st_proj;ST_SFST_OPAIR]);;
let SOURCE_INJECTION_PROJ = prove
 (`!S w j xs i. SetTheory S /\ ~(w=0) /\ i<LENGTH xs ==>
   st_proj S(SUC i)(source_injection S w j xs)=EL i xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_INJECTION;c_inj;GSYM ST_OPAIR_CORE;st_proj;ST_SSND_OPAIR] THEN
  MP_TAC(SPECL[`APPEND(xs:V list)[st_pt S]`;`S:st_ops`;`i:num`]SOURCE_PROJ_TOWER) THEN
  ASM_SIMP_TAC[LENGTH_APPEND;LENGTH;ADD_CLAUSES;LT_SUC_LE;LT_IMP_LE;EL_APPEND]);;
let SOURCE_INJECTION_PROJECTIONS = prove
 (`!S w j xs. SetTheory S /\ ~(w=0) ==>
   MAP(\i. st_proj S(SUC i)(source_injection S w j xs))(source_indices(LENGTH xs))=xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LIST_EQ;LENGTH_MAP;SOURCE_INDICES_LENGTH] THEN
  ASM_SIMP_TAC[EL_MAP;SOURCE_INDICES_LENGTH;SOURCE_INDICES_EL;SOURCE_INJECTION_PROJ]);;
let source_injection_projection_theorems=[
 "SOURCE_INDICES_LENGTH",SOURCE_INDICES_LENGTH;
 "SOURCE_INDICES_EL",SOURCE_INDICES_EL;
 "SOURCE_INJECTION_TAG",SOURCE_INJECTION_TAG;
 "SOURCE_INJECTION_PROJ",SOURCE_INJECTION_PROJ;
 "SOURCE_INJECTION_PROJECTIONS",SOURCE_INJECTION_PROJECTIONS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE INJECTION PROJECTION VERIFIED] %s\n%!" name)source_injection_projection_theorems;;
