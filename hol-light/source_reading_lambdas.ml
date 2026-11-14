(* Exact source lambda reading uses the accepted erased annotation frame;
   it does not require the original annotations to be canonical fvars. *)
open Con_leche;;
open Source_reading_telescope;;
open Source_generated_rule_values;;
let SOURCE_ERASE_LAM = prove
 (`!A B. source_eraseFVarTys(ELam A B)=ELam(source_eraseFVarTys A)(source_eraseFVarTys B)`,
  REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS]);;
let SOURCE_ERASE_CLOSE_LAMS = prove
 (`!fs d body. source_eraseFVarTys(source_closeLams fs d body)=
   source_closeLams(MAP source_eraseFVarTys fs)d(source_eraseFVarTys body)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_CLOSE_LAMS;MAP;SOURCE_ERASE_LAM;SOURCE_ERASE_ABSTRACT]);;
let SOURCE_READ_CLOSE_LAMS_BOUNDS = prove
 (`!fs d body. source_rawFieldFrames d(MAP source_eraseFVarTys fs) /\
   source_fvarRange body<=d+LENGTH fs /\ source_bvarBound body=0 ==>
   source_readAt d(source_closeLams fs d body)=
    source_mkLams(source_readFields d fs)(source_readAt(d+LENGTH fs)body)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`MAP source_eraseFVarTys fs`;`d:num`;`source_eraseFVarTys body`]SOURCE_READ_CLOSE_LAMS) THEN
  ASM_REWRITE_TAC[SOURCE_ERASE_FRAME;LENGTH_MAP;GSYM SOURCE_ERASE_CLOSE_LAMS;SOURCE_READ_FIELDS_ERASE;
    SOURCE_READ_AT;SOURCE_ERASE_CLOSEN]);;
let SOURCE_GENERATED_LAMS_APPLY_READING = prove
 (`!fs d body S cval env phi rho values.
   SetTheory S /\ source_rawFieldFrames d(MAP source_eraseFVarTys fs) /\
   source_fvarRange body<=d+LENGTH fs /\ source_bvarBound body=0 /\
   source_spineFit S cval env phi rho(source_readFields d fs)values ==>
   spine_apps S(interp S cval env(source_readAt d(source_closeLams fs d body))phi rho)values=
    interp S cval env(source_readAt(d+LENGTH fs)body)phi(source_consValues values rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_READ_CLOSE_LAMS_BOUNDS;SOURCE_MK_LAMS_READING;SOURCE_HOLE_FAMILY_APP]);;
let source_reading_lambdas_theorems=[
 "SOURCE_ERASE_LAM",SOURCE_ERASE_LAM;
 "SOURCE_ERASE_CLOSE_LAMS",SOURCE_ERASE_CLOSE_LAMS;
 "SOURCE_READ_CLOSE_LAMS_BOUNDS",SOURCE_READ_CLOSE_LAMS_BOUNDS;
 "SOURCE_GENERATED_LAMS_APPLY_READING",SOURCE_GENERATED_LAMS_APPLY_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE READING LAMBDAS VERIFIED] %s\n%!" name)source_reading_lambdas_theorems;;
