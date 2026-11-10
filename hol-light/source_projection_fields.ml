(* Constructor field equations are stated over arbitrary semantic arguments,
   retaining the exact source arity and large-elimination guards. *)
open Con_leche;;
open Spine_model;;
open Source_inference;;
open Source_list_inst;;
open Source_projection_types;;
let SOURCE_PROJECTION_FIELDS = new_definition
 `source_projectionFields S cval env <=> !sn i entry. Env_findProj env sn i=SOME entry ==>
   !phi us xs. LENGTH us=LENGTH(source_pe_levelparams entry) /\
   LENGTH xs=source_pe_numparams entry+source_pe_numfields entry /\ i<source_pe_numfields entry /\
   source_entryFireOk entry us /\ spine_slots S(source_projectionHead S cval env phi(source_pe_ctor entry)us)xs /\
   ~(st_field S(SUC i)(spine_apps S(source_projectionHead S cval env phi(source_pe_ctor entry)us)xs)=st_pt S) ==>
   st_field S(SUC i)(spine_apps S(source_projectionHead S cval env phi(source_pe_ctor entry)us)xs)=
   EL(source_pe_numparams entry+i)xs`;;
let SOURCE_PROJECTION_FIELDS_EMPTY = prove
 (`!S cval. source_projectionFields S cval Env_empty`,
  REWRITE_TAC[SOURCE_PROJECTION_FIELDS;ENV_EMPTY;ENV_FINDPROJ;env_tables;find_proj;distinctness "option"]);;
let SOURCE_NTH_MAP_VALUE = prove
 (`!xs f i. i<LENGTH xs ==> EL i(MAP(f:kexpr->V)xs)=f(source_nth i xs)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LENGTH;LT];ALL_TAC] THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `i:num` num_CASES) THEN
  ASM_REWRITE_TAC[LENGTH;LT_SUC;MAP;EL;HD;TL;SOURCE_NTH;NOT_SUC;SUC_SUB1]);;
let SOURCE_FIELD_INDEX_BOUND = prove
 (`!np nf i n. n=np+nf /\ i<nf ==> np+i<n`,
  MESON_TAC[LT_ADD_LCANCEL]);;
let source_projection_fields_theorems = [
 "SOURCE_PROJECTION_FIELDS_EMPTY",SOURCE_PROJECTION_FIELDS_EMPTY;
 "SOURCE_NTH_MAP_VALUE",SOURCE_NTH_MAP_VALUE;
 "SOURCE_FIELD_INDEX_BOUND",SOURCE_FIELD_INDEX_BOUND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PROJECTION FIELDS VERIFIED] %s\n%!" name)source_projection_fields_theorems;;
