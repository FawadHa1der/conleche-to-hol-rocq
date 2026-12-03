(* Concrete generated class parameter vectors have identical historical
   and installed readings whenever their source names are retained. *)
open Con_leche;;
open Source_generated_stored_maps;;
open Source_resolution_reading;;
open Source_resolution_fields;;
let SOURCE_RETAINED_READ_AT_VALUES = prove
 (`!es S cval env next out phi d rho.
   source_retainedNames cval env next out /\ ALL(source_constsResolve env)es ==>
   MAP(\e. interp S next out(source_readAt d e)phi rho)es=
   MAP(\e. interp S cval env(source_readAt d e)phi rho)es`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_RESOLVED_INTERP THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;MATCH_MP_TAC SOURCE_RESOLVE_READ_AT] THEN
  MP_TAC(REWRITE_RULE[GSYM ALL_MEM](ASSUME `ALL(source_constsResolve env)(es:kexpr list)`)) THEN
  DISCH_THEN(MP_TAC o SPEC `e:kexpr`) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]);;
let SOURCE_STORED_CLASS_PARAMS_RETAINED = prove
 (`!S cval env next out phi rho prefix g rd c.
   source_retainedNames cval env next out /\
   ALL(source_constsResolve env)(source_majorArgs(source_storedClassMajor g rd c)) ==>
   source_storedClassParams S next out phi rho prefix g rd c=
   source_storedClassParams S cval env phi rho prefix g rd c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_majorArgs(source_storedClassMajor g rd c)`;`S:st_ops`;
   `cval:kname->(kname->num)->V`;`env:kenv`;`next:kname->(kname->num)->V`;`out:kenv`;`phi:kname->num`;
   `LENGTH(source_genPrefix g)`;`source_consValues prefix rho`]SOURCE_RETAINED_READ_AT_VALUES) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   DISCH_TAC THEN ASM_REWRITE_TAC[SOURCE_STORED_CLASS_PARAMS]]);;
let source_stored_retained_parameters_theorems=[
 "SOURCE_RETAINED_READ_AT_VALUES",SOURCE_RETAINED_READ_AT_VALUES;
 "SOURCE_STORED_CLASS_PARAMS_RETAINED",SOURCE_STORED_CLASS_PARAMS_RETAINED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED RETAINED PARAMETERS VERIFIED] %s\n%!" name)source_stored_retained_parameters_theorems;;
