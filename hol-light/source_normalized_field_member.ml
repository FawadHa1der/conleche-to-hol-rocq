(* Select an actual fitted normalized constructor field at its exact
   dependent prefix, retaining its source reading depth and frame. *)
open Con_leche;;
open Source_field_checked;;
open Source_field_frames;;
open Source_hole_telescope;;
open Source_hole_spines;;
open Source_list_inst;;
let SOURCE_READ_FIELDS_FITTED_NTH = prove
 (`!i nds xs S cval env phi rho d nd x.
   source_spineFit S cval env phi rho(source_readFields d nds)xs /\
   source_nthOption nds i=SOME nd /\ source_nthOption xs i=SOME x ==>
   st_mem S x(interp S cval env(source_readAt(d+i)nd)phi(source_consValues(source_take i xs)rho))`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `nds:kexpr list`(cases "list")) THEN
  STRUCT_CASES_TAC(ISPEC `xs:V list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_READ_FIELDS;SOURCE_SPINE_FIT_NIL;SOURCE_SPINE_FIT_CONS;SOURCE_NTH_OPTION_CONS;
   SOURCE_NTH_OPTION;LENGTH;LT;SOURCE_TAKE;NOT_SUC;SUC_SUB1;SOURCE_CONS_VALUES;ADD_CLAUSES;injectivity "option";distinctness "option"] THEN
  REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL[`a1:kexpr list`;`a1':V list`;`S:st_ops`;`cval:kname->(kname->num)->V`;
     `env:kenv`;`phi:kname->num`;`vpush a0' (rho:num->V)`;`SUC d`;`nd:kexpr`;`x:V`]) THEN
    ASM_REWRITE_TAC[SOURCE_NTH_OPTION;ADD_CLAUSES]]);;
let SOURCE_RAW_FIELD_FRAME_NTH = prove
 (`!i nds d nd. source_rawFieldFrames d nds /\ source_nthOption nds i=SOME nd ==>
   source_frame(d+i)nd`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `nds:kexpr list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_RAW_FIELD_FRAMES;SOURCE_NTH_OPTION_CONS;SOURCE_NTH_OPTION;LENGTH;LT;ADD_CLAUSES;
   injectivity "option";distinctness "option"] THEN REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL[`a1:kexpr list`;`SUC d`;`nd:kexpr`]) THEN
    ASM_REWRITE_TAC[SOURCE_NTH_OPTION;ADD_CLAUSES]]);;
let source_normalized_field_member_theorems=[
 "SOURCE_READ_FIELDS_FITTED_NTH",SOURCE_READ_FIELDS_FITTED_NTH;
 "SOURCE_RAW_FIELD_FRAME_NTH",SOURCE_RAW_FIELD_FRAME_NTH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NORMALIZED FIELD MEMBER VERIFIED] %s\n%!" name)source_normalized_field_member_theorems;;
