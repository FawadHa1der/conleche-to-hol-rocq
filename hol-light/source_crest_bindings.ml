(* Actual constructor crests inherit known variables, closure and frames
   from the exact parameter/member-hole binding list. *)
open Con_leche;;
open Source_syntax;;
open Source_variable_context;;
open Source_known_variables;;
open Source_bound_variables;;
open Source_replacement_known;;
open Source_crest_opened;;
let SOURCE_BOUND_VARIABLES_MEM = prove
 (`!vars h. source_boundVariables vars /\ MEM h vars ==> source_bvarBound h=0`,
  REWRITE_TAC[SOURCE_BOUND_VARIABLES;MEM_EXISTS_EL] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `source_nthOption(vars:kexpr list)i=SOME h` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `?ty. h=EFVar i ty` (X_CHOOSE_THEN `ty:kexpr` SUBST1_TAC) THENL
   [ASM_MESON_TAC[];REWRITE_TAC[SOURCE_BVARBOUND]]);;
let SOURCE_CREST_KNOWN = prove
 (`!names us ds holes cty crest vars. LENGTH names=LENGTH holes /\
   source_fvarRange cty<=LENGTH(APPEND ds holes) /\ source_bvarBound cty=0 /\
   (!h. MEM h(APPEND ds holes) ==> source_knownVariables vars h) /\
   source_nestCrest names us ds holes cty=SOME crest ==> source_knownVariables vars crest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`names:kname list`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;`cty:kexpr`;`crest:kexpr`]
    SOURCE_CREST_INTERMEDIATE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `middle:kexpr` STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_KNOWN_IMAGES THEN EXISTS_TAC `LENGTH(APPEND(ds:kexpr list)holes)` THEN
  ASM_REWRITE_TAC[SOURCE_KEY_MAP_APPEND] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  EXISTS_TAC `EL i(APPEND(ds:kexpr list)holes)` THEN
  ASM_REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN ASM_MESON_TAC[MEM_EL]);;
let SOURCE_CREST_BOUNDED = prove
 (`!names us ds holes cty crest. LENGTH names=LENGTH holes /\
   source_fvarRange cty<=LENGTH(APPEND ds holes) /\ source_bvarBound cty=0 /\
   (!h. MEM h(APPEND ds holes) ==> source_bvarBound h=0) /\
   source_nestCrest names us ds holes cty=SOME crest ==> source_bvarBound crest=0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`names:kname list`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;`cty:kexpr`;`crest:kexpr`]
    SOURCE_CREST_INTERMEDIATE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `middle:kexpr` STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`middle:kexpr`;`source_nestKeyMap ds holes`;`0`] SOURCE_REPLACE_BOUND) THEN
  ASM_REWRITE_TAC[LE;SOURCE_KEY_MAP_APPEND] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN ASM_MESON_TAC[MEM_EL]);;
let SOURCE_CREST_FRAME = prove
 (`!names us ds holes cty crest. LENGTH names=LENGTH holes /\
   source_fvarRange cty<=LENGTH(APPEND ds holes) /\ source_bvarBound cty=0 /\
   source_boundVariables(APPEND ds holes) /\ source_nestCrest names us ds holes cty=SOME crest ==>
   source_frame(LENGTH(APPEND ds holes))crest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_KNOWN_FRAME THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_BOUND_VARIABLES;injectivity "kexpr"];
    MATCH_MP_TAC SOURCE_CREST_KNOWN THEN
    MAP_EVERY EXISTS_TAC[`names:kname list`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;`cty:kexpr`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_BOUND_VARIABLES_SELF];
    MATCH_MP_TAC SOURCE_CREST_BOUNDED THEN
    MAP_EVERY EXISTS_TAC[`names:kname list`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;`cty:kexpr`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_BOUND_VARIABLES_MEM]]);;
let source_crest_bindings_theorems = [
 "SOURCE_BOUND_VARIABLES_MEM",SOURCE_BOUND_VARIABLES_MEM;
 "SOURCE_CREST_KNOWN",SOURCE_CREST_KNOWN;
 "SOURCE_CREST_BOUNDED",SOURCE_CREST_BOUNDED;
 "SOURCE_CREST_FRAME",SOURCE_CREST_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CREST BINDINGS VERIFIED] %s\n%!" name)source_crest_bindings_theorems;;
