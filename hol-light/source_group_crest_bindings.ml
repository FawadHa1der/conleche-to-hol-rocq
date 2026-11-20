(* The exact enumerated nested group extends the original source context.
   Arbitrary parameter expressions retain their original bindings. *)
open Con_leche;;
open Source_group_image_frame;;
open Source_container_hole_frames;;
open Source_hole_binding_append;;
let SOURCE_ENUMERATED_GROUP_HOLES_BOUND = prove
 (`!vars (grp:(kname#kexpr)list). source_boundVariables vars /\
   ALL(\p. source_frame(LENGTH vars)(SND p) /\ source_knownVariables vars(SND p))grp ==>
   source_boundVariables(APPEND vars(source_mapIdx(\i p. EFVar(LENGTH vars+i)(SND p))grp))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_BOUND_APPEND_ANNOTATIONS THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC[`i:num`;`x:kexpr`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `i<LENGTH(grp:(kname#kexpr)list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;SOURCE_MAP_IDX_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `source_nthOption(grp:(kname#kexpr)list)i=SOME(EL i grp)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  MP_TAC(ISPECL[`\i p:kname#kexpr. EFVar(LENGTH(vars:kexpr list)+i)(SND p)`;
    `grp:(kname#kexpr)list`;`i:num`;`EL i(grp:(kname#kexpr)list)`]SOURCE_MAP_IDX_NTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN EXISTS_TAC `SND(EL i(grp:(kname#kexpr)list))` THEN
  ASM_MESON_TAC[injectivity "option";ALL_MEM;MEM_EL]);;
let SOURCE_GROUP_CREST_BINDINGS = prove
 (`!vars grp ds us cty crest. source_boundVariables vars /\
   ALL(\p. source_frame(LENGTH vars)(SND p) /\ source_knownVariables vars(SND p))grp /\
   ALL(\a. source_frame(LENGTH vars)a /\ source_knownVariables vars a)ds /\
   source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   source_nestCrest(MAP FST grp)us ds(source_mapIdx(\i p. EFVar(LENGTH vars+i)(SND p))grp)cty=SOME crest ==>
   source_frame(LENGTH vars+LENGTH grp)crest /\
   source_knownVariables(APPEND vars(source_mapIdx(\i p. EFVar(LENGTH vars+i)(SND p))grp))crest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_FRAME_CREST_FRAMED THEN
    MAP_EVERY EXISTS_TAC[`ds:kexpr list`;`us:klevel list`;`cty:kexpr`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_CREST_KNOWN THEN
  MAP_EVERY EXISTS_TAC[`MAP FST(grp:(kname#kexpr)list)`;`us:klevel list`;`ds:kexpr list`;
    `source_mapIdx(\i p:kname#kexpr. EFVar(LENGTH(vars:kexpr list)+i)(SND p))grp`;`cty:kexpr`] THEN
  ASM_REWRITE_TAC[LENGTH_MAP;SOURCE_MAP_IDX_LENGTH;LE_0;MEM_APPEND] THEN
  X_GEN_TAC `h:kexpr` THEN DISCH_THEN DISJ_CASES_TAC THENL
   [MATCH_MP_TAC SOURCE_KNOWN_APPEND THEN ASM_MESON_TAC[ALL_MEM];
    MATCH_MP_TAC SOURCE_BOUND_VARIABLES_SELF THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_ENUMERATED_GROUP_HOLES_BOUND THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[MEM_APPEND]]]);;
let SOURCE_GROUP_CHECKED_CREST_TYPE = prove
 (`!S cval env phi r vars grp ds us cty crest ty u rho.
   SetTheory S /\ source_callsSound S cval env phi r /\ source_boundVariables vars /\
   ALL(\p. source_frame(LENGTH vars)(SND p) /\ source_knownVariables vars(SND p))grp /\
   ALL(\a. source_frame(LENGTH vars)a /\ source_knownVariables vars a)ds /\
   source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   source_nestCrest(MAP FST grp)us ds(source_mapIdx(\i p. EFVar(LENGTH vars+i)(SND p))grp)cty=SOME crest /\
   GSat S cval env(source_variableContext(APPEND vars(source_mapIdx(\i p. EFVar(LENGTH vars+i)(SND p))grp)))phi rho /\
   source_call_infer r env(LENGTH vars+LENGTH grp)crest=INR ty /\
   source_ensureSort r env(LENGTH vars+LENGTH grp)ty=INR u ==>
   source_framedTypeAt S cval env phi rho(LENGTH vars+LENGTH grp)crest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`vars:kexpr list`;`grp:(kname#kexpr)list`;`ds:kexpr list`;`us:klevel list`;`cty:kexpr`;`crest:kexpr`]
    SOURCE_GROUP_CREST_BINDINGS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
    `LENGTH(vars:kexpr list)+LENGTH(grp:(kname#kexpr)list)`;
    `source_variableContext(APPEND vars(source_mapIdx(\i p:kname#kexpr. EFVar(LENGTH(vars:kexpr list)+i)(SND p))grp))`;
    `crest:kexpr`;`ty:kexpr`;`u:klevel`;`rho:num->V`]SOURCE_EXACT_CHECKED_TYPE) THEN
  ASM_REWRITE_TAC[SOURCE_VARIABLE_CONTEXT_LENGTH;LENGTH_APPEND;SOURCE_MAP_IDX_LENGTH] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(SPECL[`APPEND vars(source_mapIdx(\i p:kname#kexpr. EFVar(LENGTH(vars:kexpr list)+i)(SND p))grp)`;
    `crest:kexpr`]SOURCE_VARIABLE_EXACT_BINDINGS) THEN
  ASM_REWRITE_TAC[LENGTH_APPEND;SOURCE_MAP_IDX_LENGTH]);;
let source_group_crest_bindings_theorems=[
 "SOURCE_ENUMERATED_GROUP_HOLES_BOUND",SOURCE_ENUMERATED_GROUP_HOLES_BOUND;
 "SOURCE_GROUP_CREST_BINDINGS",SOURCE_GROUP_CREST_BINDINGS;
 "SOURCE_GROUP_CHECKED_CREST_TYPE",SOURCE_GROUP_CHECKED_CREST_TYPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GROUP CREST BINDINGS VERIFIED] %s\n%!" name)source_group_crest_bindings_theorems;;
