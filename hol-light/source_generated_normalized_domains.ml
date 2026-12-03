(* A generated recorded field is syntactically the restored normalized
   field with its fresh source variables moved to the generator's indices. *)
open Con_leche;;
open Source_field_open_images;;
open Source_restored_telescope_opening;;
open Source_erased_domains;;
open Source_telescope_read;;
open Source_restored_normal_closure;;
open Source_opened_placeholders;;
open Source_relocated_domains;;
let SOURCE_GENERATED_NORMALIZED_DOMAINS = prove
 (`!nds f hi dt body generated fvs result es.
   source_rawFieldFrames hi nds /\ source_frame(hi+LENGTH(nds:kexpr list))body /\
   (!i h. f i=SOME h ==> source_bvarBound h=0) /\
   source_openPisAtFvars(LENGTH(nds:kexpr list))generated dt=SOME(fvs,result) /\
   source_targetPiDomsWith fvs(source_replaceFVars f(source_closeTelescope nds hi body))=SOME es ==>
   MAP source_eraseFVarTys es=
   MAP(\nd. source_eraseFVarTys(source_replaceFVars(source_fieldOpenImages f hi dt)nd))nds`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange(source_closeTelescope nds hi body)<=hi /\
    ALL(\e. source_bvarBound e=0)nds /\ source_bvarBound body=0` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `source_frame hi(source_closeTelescope nds hi body)` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_CLOSE_TELESCOPE_FRAME THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[SOURCE_FRAME;SOURCE_WSCOPED_RANGE;SOURCE_RAW_FIELD_FRAMES_BVAR_CLOSED]];ALL_TAC] THEN
  SUBGOAL_THEN `source_replaceFVars(source_fieldOpenImages f hi dt)(source_closeTelescope nds hi body)=
    source_replaceFVars f(source_closeTelescope nds hi body)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FIELD_OPEN_IMAGES_BELOW THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_targetPiDomsWith(source_openPhs(LENGTH(nds:kexpr list))dt)
    (source_replaceFVars f(source_closeTelescope nds hi body))=
    SOME(MAP(source_replaceFVars(source_fieldOpenImages f hi dt))nds)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`nds:kexpr list`;`source_fieldOpenImages f hi dt`;`hi:num`;`dt:num`;`body:kexpr`]
      SOURCE_RESTORED_TELESCOPE_DOMAINS) THEN ASM_REWRITE_TAC[SOURCE_FIELD_OPEN_IMAGES_FRESH] THEN
    ANTS_TAC THENL [MATCH_MP_TAC SOURCE_FIELD_OPEN_IMAGES_CLOSED THEN ASM_REWRITE_TAC[];REWRITE_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `MAP source_eraseFVarTys fvs=source_openPhs(LENGTH(nds:kexpr list))dt` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_PIS_ERASED_VARIABLES];ALL_TAC] THEN
  MP_TAC(SPECL[`source_openPhs(LENGTH(nds:kexpr list))dt`;`fvs:kexpr list`;
    `source_replaceFVars f(source_closeTelescope nds hi body)`;
    `source_replaceFVars f(source_closeTelescope nds hi body)`;
    `MAP(source_replaceFVars(source_fieldOpenImages f hi dt))nds`]SOURCE_TARGET_DOMAINS_ERASED_EQ) THEN
  ASM_REWRITE_TAC[SOURCE_OPEN_PHS_ERASE;GSYM MAP_o;o_DEF] THEN
  MESON_TAC[injectivity "option"]);;
let SOURCE_GENERATED_NORMALIZED_FIELD = prove
 (`!nds f hi dt body generated fvs result es i nd field.
   source_rawFieldFrames hi nds /\ source_frame(hi+LENGTH(nds:kexpr list))body /\
   (!i h. f i=SOME h ==> source_bvarBound h=0) /\
   source_openPisAtFvars(LENGTH(nds:kexpr list))generated dt=SOME(fvs,result) /\
   source_targetPiDomsWith fvs(source_replaceFVars f(source_closeTelescope nds hi body))=SOME es /\
   source_nthOption nds i=SOME nd /\ source_nthOption es i=SOME field ==>
   source_eraseFVarTys field=source_eraseFVarTys(source_replaceFVars(source_fieldOpenImages f hi dt)nd)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`nds:kexpr list`;`f:num->kexpr option`;`hi:num`;`dt:num`;`body:kexpr`;`generated:kexpr`;
    `fvs:kexpr list`;`result:kexpr`;`es:kexpr list`]SOURCE_GENERATED_NORMALIZED_DOMAINS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o AP_TERM `\xs:kexpr list. source_nthOption xs i`) THEN
  ASM_REWRITE_TAC[SOURCE_NTH_OPTION_MAP;SOURCE_OPTION_MAP;injectivity "option"]);;
let source_generated_normalized_domains_theorems=[
 "SOURCE_GENERATED_NORMALIZED_DOMAINS",SOURCE_GENERATED_NORMALIZED_DOMAINS;
 "SOURCE_GENERATED_NORMALIZED_FIELD",SOURCE_GENERATED_NORMALIZED_FIELD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED NORMALIZED DOMAINS VERIFIED] %s\n%!" name)source_generated_normalized_domains_theorems;;
