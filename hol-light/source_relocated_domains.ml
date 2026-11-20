(* Move a recorded field-domain run to the actual generated variables.
   Both variable lists come from executed openings; no renamed-run
   correspondence is supplied as a premise. *)
open Con_leche;;
open Source_renamed_telescope;;
open Source_erased_domains;;
open Source_opening_renaming;;
open Source_canonical_context;;
let SOURCE_RELOCATED_TARGET_DOMAINS = prove
 (`!n T0 a xs tail TR b ys result ty ds.
   source_openPisAtFvars n T0 a=SOME(xs,tail) /\
   source_openPisAtFvars n TR b=SOME(ys,result) /\ source_fvarRange ty<=a /\
   source_targetPiDomsWith xs ty=SOME ds ==>
   ?es. source_targetPiDomsWith ys ty=SOME es /\
    MAP(source_renameFree(source_moveIndex a b))ds=MAP source_eraseFVarTys es`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MAP(source_renameFree(source_moveIndex a b))xs=MAP source_eraseFVarTys ys`
    ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_OPENING_RENAMED_VARIABLES];ALL_TAC] THEN
  SUBGOAL_THEN `source_renameFree(source_moveIndex a b)ty=source_eraseFVarTys ty`
    ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_MOVE_BELOW_ERASE];ALL_TAC] THEN
  MP_TAC(SPECL[`xs:kexpr list`;`ty:kexpr`;`ds:kexpr list`;`source_moveIndex a b`]SOURCE_RENAME_FREE_DOMAINS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`MAP(source_renameFree(source_moveIndex a b))xs`;`ys:kexpr list`;
    `source_renameFree(source_moveIndex a b)ty`;`ty:kexpr`;`MAP(source_renameFree(source_moveIndex a b))ds`]
    SOURCE_TARGET_DOMAINS_ERASED_EQ) THEN
  REWRITE_TAC[GSYM MAP_o;o_DEF;SOURCE_RENAME_FREE_ERASE;ETA_AX] THEN ASM_REWRITE_TAC[]);;
let SOURCE_ERASED_DOMAIN_ENTRY = prove
 (`!ds es f g i d.
   MAP(f:kexpr->kexpr)ds=MAP(g:kexpr->kexpr)es /\ source_nthOption ds i=SOME d ==>
   ?e. source_nthOption es i=SOME e /\ f d=g e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_optionMap(g:kexpr->kexpr)(source_nthOption es i)=SOME((f:kexpr->kexpr)d)` MP_TAC THENL
   [MP_TAC(AP_TERM `\xs:kexpr list. source_nthOption xs i`
     (ASSUME `MAP(f:kexpr->kexpr)ds=MAP(g:kexpr->kexpr)es`)) THEN
    ASM_REWRITE_TAC[SOURCE_NTH_OPTION_MAP;SOURCE_OPTION_MAP] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_OPTION_MAP_SOME] THEN MESON_TAC[]]);;
let SOURCE_RELOCATED_FIELD_ENTRY = prove
 (`!n T0 a xs tail TR b ys result ty ds i field.
   source_openPisAtFvars n T0 a=SOME(xs,tail) /\
   source_openPisAtFvars n TR b=SOME(ys,result) /\ source_fvarRange ty<=a /\
   source_targetPiDomsWith xs ty=SOME ds /\ source_nthOption ds i=SOME field ==>
   ?es generated.
    source_targetPiDomsWith ys ty=SOME es /\ source_nthOption es i=SOME generated /\
    source_renameFree(source_moveIndex a b)field=source_eraseFVarTys generated`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`n:num`;`T0:kexpr`;`a:num`;`xs:kexpr list`;`tail:kexpr`;`TR:kexpr`;`b:num`;
    `ys:kexpr list`;`result:kexpr`;`ty:kexpr`;`ds:kexpr list`]SOURCE_RELOCATED_TARGET_DOMAINS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `es:kexpr list` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL[`ds:kexpr list`;`es:kexpr list`;`source_renameFree(source_moveIndex a b)`;
    `source_eraseFVarTys`;`i:num`;`field:kexpr`]SOURCE_ERASED_DOMAIN_ENTRY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `generated:kexpr` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC[`es:kexpr list`;`generated:kexpr`] THEN ASM_REWRITE_TAC[]);;
let source_relocated_domains_theorems=[
 "SOURCE_RELOCATED_TARGET_DOMAINS",SOURCE_RELOCATED_TARGET_DOMAINS;
 "SOURCE_ERASED_DOMAIN_ENTRY",SOURCE_ERASED_DOMAIN_ENTRY;
 "SOURCE_RELOCATED_FIELD_ENTRY",SOURCE_RELOCATED_FIELD_ENTRY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RELOCATED DOMAINS VERIFIED] %s\n%!" name)source_relocated_domains_theorems;;
