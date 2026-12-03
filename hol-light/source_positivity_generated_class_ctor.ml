(* The accepted generated-class loop supplies the precise filter used by
   an occurrence's actual recorded constructor. No separate filter-run
   certificate is required from the caller. *)
open Con_leche;;
open Source_generated_class_filter;;
open Source_positivity_class_selection;;
let SOURCE_POS_GENERATED_NODE_CLASS_CTOR = prove
 (`!r normalEnv env ctx tbl roots u cs cv nf crest ks nds body ts p tys classes generated major.
   source_posTreeRecords r normalEnv ctx tbl roots /\ MEM u(source_posForest roots) /\
   source_posNodeFrame r normalEnv ctx u /\
   source_nestGroupCtors ctx(LENGTH(source_keyArgs(source_posKey u)))(MAP FST(source_posGroup u))=INR cs /\ MEM(cv,nf)cs /\
   source_nestCrest(MAP FST(source_posGroup u))(source_keyLevels(source_posKey u))(source_keyArgs(source_posKey u))
    (source_mapIdx(\i p. EFVar(source_hiAt ctx(LENGTH(source_posAnc u))+i)(SND p))(source_posGroup u))
    (source_instantiateLevels(cv_lparams cv)(source_keyLevels(source_posKey u))(cv_type cv))=SOME crest /\
   source_posDeriv r normalEnv ctx
    (SourcePosTele(source_posGroupStack ctx(source_posAnc u)(source_keyLevels(source_posKey u))
      (source_keyArgs(source_posKey u))(source_posGroup u))
     (source_hiAt ctx(LENGTH(source_posAnc u))+LENGTH(source_posGroup u))nf 0 crest ks nds body)ts /\
   source_classesNfs r env p tys tbl classes=INR generated /\ MEM major generated /\
   MEM(cv,nf)(source_majorCtors major) /\
   source_targetClassMatch r env p tys(source_majorOpeners major)(source_majorLevels major)
    (source_majorArgs major)(source_keyLevels(source_posKey u))
    (MAP(source_replaceFVars(source_nestHoleImg ctx(source_posAnc u)))(source_keyArgs(source_posKey u)))=INR T ==>
   MEM(source_nestCtorNf ctx(source_posGroupStack ctx(source_posAnc u)(source_keyLevels(source_posKey u))
     (source_keyArgs(source_posKey u))(source_posGroup u))
    (source_hiAt ctx(LENGTH(source_posAnc u))+LENGTH(source_posGroup u))
    (source_keyLevels(source_posKey u))(source_keyArgs(source_posKey u))cv nds body)
    (FILTER(\e. source_nfCtor e=cv_name cv)(source_majorNfs major))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_targetMajorNfs r env p tys(source_majorOpeners major)(source_majorLevels major)
    (source_majorArgs major)(source_majorCtors major)tbl=INR(source_majorNfs major)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`classes:source_target_major list`;`r:source_calls`;`env:kenv`;`p:source_block_shape`;
     `tys:kexpr list`;`tbl:source_nest_ctor_nf list`;`generated:source_target_major list`]SOURCE_CLASSES_NFS_FILTER_RUNS) THEN
    ASM_REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC `major:source_target_major`) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`normalEnv:kenv`;`env:kenv`;`ctx:source_nest_ctx`;`tbl:source_nest_ctor_nf list`;
   `roots:source_pos_tree list`;`u:source_pos_tree`;`cs:(constant_val#num)list`;`cv:constant_val`;`nf:num`;`crest:kexpr`;
   `ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`ts:source_pos_tree list`;`p:source_block_shape`;`tys:kexpr list`;
   `source_majorOpeners major`;`source_majorLevels major`;`source_majorArgs major`;`source_majorCtors major`;
   `source_majorNfs major`]SOURCE_POS_NODE_CLASS_CTOR) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]);;
let source_positivity_generated_class_ctor_theorems=[
 "SOURCE_POS_GENERATED_NODE_CLASS_CTOR",SOURCE_POS_GENERATED_NODE_CLASS_CTOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY GENERATED CLASS CTOR VERIFIED] %s\n%!" name)source_positivity_generated_class_ctor_theorems;;
