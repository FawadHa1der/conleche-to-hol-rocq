(* The constructor loop consumes the actual crest binding facts at each
   member, then joins the resulting finite node forests. *)
open Con_leche;;
open Source_positivity_binding_goal;;
open Source_positivity_group_bindings;;
open Source_positivity_stack_variables;;
open Source_positivity_stack_bindings;;
open Source_positivity_node_structure;;
open Source_container_hole_frames;;
let SOURCE_POS_BINDING_CTORS = prove
 (`!ctx base prog hi us ds names holes cv nf cs crest ks nds body ts ts'.
   source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
   source_posBindingJ ctx base(SourcePosTele prog hi nf 0 crest ks nds body)ts /\
   source_posBindingJ ctx base(SourcePosCtors prog hi us ds names holes cs)ts' ==>
   source_posBindingJ ctx base(SourcePosCtors prog hi us ds names holes(CONS(cv,nf)cs))(APPEND ts ts')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_POS_BINDING_J;SOURCE_POS_FOREST_APPEND;ALL_APPEND] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [UNDISCH_TAC `source_posBindingJ ctx base(SourcePosTele prog hi nf 0 crest ks nds body)ts` THEN
    REWRITE_TAC[SOURCE_POS_BINDING_J] THEN DISCH_THEN(MP_TAC o SPEC `[]:kexpr list`) THEN
    ASM_REWRITE_TAC[APPEND_NIL;ADD_CLAUSES] THEN ASM_MESON_TAC[MEM];
    UNDISCH_TAC `source_posBindingJ ctx base(SourcePosCtors prog hi us ds names holes cs)ts'` THEN
    REWRITE_TAC[SOURCE_POS_BINDING_J] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[MEM]]);;
let SOURCE_POS_BINDING_FRAME = prove
 (`!ctx base env prog us ds grp cs ts.
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\ LENGTH base=source_hiAt ctx 0 /\
   source_posGroupInstances ctx prog us ds grp /\
   source_nestGroupCtors ctx(LENGTH ds)(MAP FST grp)=INR cs /\
   source_posBindingJ ctx base(SourcePosCtors(source_posGroupStack ctx prog us ds grp)
    (source_hiAt ctx(LENGTH prog)+LENGTH grp)us ds(MAP FST grp)
    (source_mapIdx(\i p. EFVar(source_hiAt ctx(LENGTH prog)+i)(SND p))grp)cs)ts ==>
   source_posBindingJ ctx base(SourcePosFrame prog us ds grp)ts`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_POS_BINDING_J] THEN STRIP_TAC THEN
  UNDISCH_TAC `source_posBindingJ ctx base(SourcePosCtors(source_posGroupStack ctx prog us ds grp)
    (source_hiAt ctx(LENGTH prog)+LENGTH grp)us ds(MAP FST grp)
    (source_mapIdx(\i p:kname#kexpr. EFVar(source_hiAt ctx(LENGTH prog)+i)(SND p))grp)cs)ts` THEN
  REWRITE_TAC[SOURCE_POS_BINDING_J] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_STACK_GROUP_BOUND THEN EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[SOURCE_POS_STACK_VARIABLES_GROUP;LENGTH_APPEND;SOURCE_MAP_IDX_LENGTH] THEN
    ASM_SIMP_TAC[SOURCE_POS_STACK_VARIABLES_LENGTH];
    MAP_EVERY X_GEN_TAC[`cv:constant_val`;`nf:num`;`crest:kexpr`] THEN DISCH_TAC THEN
    MATCH_MP_TAC SOURCE_POS_GROUP_CREST_BINDINGS THEN MAP_EVERY EXISTS_TAC
     [`env:kenv`;`cs:(constant_val#num)list`;`cv:constant_val`;`nf:num`] THEN ASM_REWRITE_TAC[]]);;
let source_positivity_binding_constructors_theorems=[
 "SOURCE_POS_BINDING_CTORS",SOURCE_POS_BINDING_CTORS;
 "SOURCE_POS_BINDING_FRAME",SOURCE_POS_BINDING_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY BINDING CONSTRUCTORS VERIFIED] %s\n%!" name)source_positivity_binding_constructors_theorems;;
