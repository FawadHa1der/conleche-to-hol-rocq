(* An occurrence's actual recorded constructor enters a generated class
   through the executed key comparison. No uniqueness of occurrences or
   class rows, and no semantic-to-operational converse, is used. *)
open Con_leche;;
open Source_target_major_nfs_member;;
open Source_positivity_recorded_frames;;
open Source_positivity_tree;;
open Source_positivity_node_frames;;
open Source_nest_fields;;
open Source_hole_readback;;
let SOURCE_POS_RECORDED_CLASS_CTOR = prove
 (`!r normalEnv env ctx tbl prog hi us ds names holes cs cv nf crest ks nds body ts
   p tys pfvs levels params ctors out.
   source_posCtorRecords r normalEnv ctx tbl prog hi us ds names holes cs /\ MEM(cv,nf)cs /\
   source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
   source_posDeriv r normalEnv ctx(SourcePosTele prog hi nf 0 crest ks nds body)ts /\
   source_targetMajorNfs r env p tys pfvs levels params ctors tbl=INR out /\
   MEM(cv,nf)(ctors:(constant_val#num)list) /\
   source_targetClassMatch r env p tys pfvs levels params us
    (MAP(source_replaceFVars(source_nestHoleImg ctx prog))ds)=INR T ==>
   MEM(source_nestCtorNf ctx prog hi us ds cv nds body)
    (FILTER(\e. source_nfCtor e=cv_name cv)out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM(source_nestCtorNf ctx prog hi us ds cv nds body)tbl` ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[SOURCE_POS_CTOR_RECORDS]
     (ASSUME `source_posCtorRecords r normalEnv ctx tbl prog hi us ds names holes cs`)) THEN
    DISCH_THEN(MP_TAC o SPECL[`cv:constant_val`;`nf:num`;`crest:kexpr`;`ks:source_nest_kind list`;
     `nds:kexpr list`;`body:kexpr`;`ts:source_pos_tree list`]) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[MEM_FILTER;SOURCE_NEST_CTOR_NF;SOURCE_NFCTOR] THEN
  MP_TAC(SPECL[`tbl:source_nest_ctor_nf list`;`r:source_calls`;`env:kenv`;`p:source_block_shape`;
   `tys:kexpr list`;`pfvs:kexpr list`;`levels:klevel list`;`params:kexpr list`;
   `ctors:(constant_val#num)list`;`out:source_nest_ctor_nf list`]SOURCE_TARGET_MAJOR_NFS_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `source_nestCtorNf ctx prog hi us ds cv nds body`) THEN
  ASM_REWRITE_TAC[SOURCE_NEST_CTOR_NF;SOURCE_NFLEVELS;SOURCE_NFARGS;SOURCE_NFCTOR] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM EX_MEM] THEN EXISTS_TAC `(cv:constant_val,nf:num)` THEN ASM_REWRITE_TAC[FST]);;
let SOURCE_POS_GROUP_PARAMETER_READBACK = prove
 (`!ctx prog us ds grp.
   ALL(\e. source_fvarRange e<=source_hiAt ctx(LENGTH(prog:source_nest_hole list)))ds ==>
   MAP(source_replaceFVars(source_nestHoleImg ctx(source_posGroupStack ctx prog us ds(grp:(kname#kexpr)list))))ds=
    MAP(source_replaceFVars(source_nestHoleImg ctx prog))ds`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_POS_GROUP_STACK] THEN
  MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_NEST_HOLE_REPLACE_APPEND THEN ASM_MESON_TAC[ALL_MEM]);;
let SOURCE_POS_FRAME_CLASS_CTOR = prove
 (`!r normalEnv env ctx tbl prog us ds grp cs cv nf crest ks nds body ts p tys pfvs levels params ctors out.
   source_posFrameRecords r normalEnv ctx tbl prog us ds grp /\
   source_nestGroupCtors ctx(LENGTH ds)(MAP FST grp)=INR cs /\ MEM(cv,nf)cs /\
   source_nestCrest(MAP FST grp)us ds
    (source_mapIdx(\i p. EFVar(source_hiAt ctx(LENGTH(prog:source_nest_hole list))+i)(SND p))grp)
    (source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
   source_posDeriv r normalEnv ctx
    (SourcePosTele(source_posGroupStack ctx prog us ds(grp:(kname#kexpr)list))(source_hiAt ctx(LENGTH(prog:source_nest_hole list))+LENGTH grp)
     nf 0 crest ks nds body)ts /\
   ALL(\e. source_fvarRange e<=source_hiAt ctx(LENGTH(prog:source_nest_hole list)))ds /\
   source_targetMajorNfs r env p tys pfvs levels params ctors tbl=INR out /\
   MEM(cv,nf)(ctors:(constant_val#num)list) /\
   source_targetClassMatch r env p tys pfvs levels params us
    (MAP(source_replaceFVars(source_nestHoleImg ctx prog))ds)=INR T ==>
   MEM(source_nestCtorNf ctx(source_posGroupStack ctx prog us ds(grp:(kname#kexpr)list))
     (source_hiAt ctx(LENGTH(prog:source_nest_hole list))+LENGTH grp)us ds cv nds body)
    (FILTER(\e. source_nfCtor e=cv_name cv)out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_posCtorRecords r normalEnv ctx tbl(source_posGroupStack ctx prog us ds(grp:(kname#kexpr)list))
    (source_hiAt ctx(LENGTH(prog:source_nest_hole list))+LENGTH grp)us ds(MAP FST grp)
    (source_mapIdx(\i p. EFVar(source_hiAt ctx(LENGTH(prog:source_nest_hole list))+i)(SND p))grp)cs` ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[SOURCE_POS_FRAME_RECORDS]
     (ASSUME `source_posFrameRecords r normalEnv ctx tbl prog us ds grp`)) THEN
    DISCH_THEN(MP_TAC o SPEC `cs:(constant_val#num)list`) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_targetClassMatch r env p tys pfvs levels params us
    (MAP(source_replaceFVars(source_nestHoleImg ctx(source_posGroupStack ctx prog us ds(grp:(kname#kexpr)list))))ds)=INR T`
    ASSUME_TAC THENL [ASM_SIMP_TAC[SOURCE_POS_GROUP_PARAMETER_READBACK];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`normalEnv:kenv`;`env:kenv`;`ctx:source_nest_ctx`;`tbl:source_nest_ctor_nf list`;
   `source_posGroupStack ctx prog us ds(grp:(kname#kexpr)list)`;`source_hiAt ctx(LENGTH(prog:source_nest_hole list))+LENGTH(grp:(kname#kexpr)list)`;
   `us:klevel list`;`ds:kexpr list`;`MAP FST(grp:(kname#kexpr)list)`;
   `source_mapIdx(\i p. EFVar(source_hiAt ctx(LENGTH(prog:source_nest_hole list))+i)(SND p))(grp:(kname#kexpr)list)`;
   `cs:(constant_val#num)list`;`cv:constant_val`;`nf:num`;`crest:kexpr`;`ks:source_nest_kind list`;
   `nds:kexpr list`;`body:kexpr`;`ts:source_pos_tree list`;`p:source_block_shape`;`tys:kexpr list`;
   `pfvs:kexpr list`;`levels:klevel list`;`params:kexpr list`;`ctors:(constant_val#num)list`;
   `out:source_nest_ctor_nf list`]SOURCE_POS_RECORDED_CLASS_CTOR) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]);;
let SOURCE_POS_NODE_CLASS_CTOR = prove
 (`!r normalEnv env ctx tbl roots u cs cv nf crest ks nds body ts p tys pfvs levels params ctors out.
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
   source_targetMajorNfs r env p tys pfvs levels params ctors tbl=INR out /\
   MEM(cv,nf)(ctors:(constant_val#num)list) /\
   source_targetClassMatch r env p tys pfvs levels params(source_keyLevels(source_posKey u))
    (MAP(source_replaceFVars(source_nestHoleImg ctx(source_posAnc u)))(source_keyArgs(source_posKey u)))=INR T ==>
   MEM(source_nestCtorNf ctx(source_posGroupStack ctx(source_posAnc u)(source_keyLevels(source_posKey u))
     (source_keyArgs(source_posKey u))(source_posGroup u))
    (source_hiAt ctx(LENGTH(source_posAnc u))+LENGTH(source_posGroup u))
    (source_keyLevels(source_posKey u))(source_keyArgs(source_posKey u))cv nds body)
    (FILTER(\e. source_nfCtor e=cv_name cv)out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_posFrameRecords r normalEnv ctx tbl(source_posAnc u)(source_keyLevels(source_posKey u))
    (source_keyArgs(source_posKey u))(source_posGroup u)` ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[SOURCE_POS_TREE_RECORDS;GSYM ALL_MEM]
     (ASSUME `source_posTreeRecords r normalEnv ctx tbl roots`)) THEN
    DISCH_THEN(MP_TAC o SPEC `u:source_pos_tree`) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\e. source_fvarRange e<=source_hiAt ctx(LENGTH(source_posAnc u)))(source_keyArgs(source_posKey u))`
    ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[SOURCE_POS_NODE_FRAME](ASSUME `source_posNodeFrame r normalEnv ctx u`)) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`normalEnv:kenv`;`env:kenv`;`ctx:source_nest_ctx`;`tbl:source_nest_ctor_nf list`;
   `source_posAnc u`;`source_keyLevels(source_posKey u)`;`source_keyArgs(source_posKey u)`;`source_posGroup u`;
   `cs:(constant_val#num)list`;`cv:constant_val`;`nf:num`;`crest:kexpr`;`ks:source_nest_kind list`;
   `nds:kexpr list`;`body:kexpr`;`ts:source_pos_tree list`;`p:source_block_shape`;`tys:kexpr list`;
   `pfvs:kexpr list`;`levels:klevel list`;`params:kexpr list`;`ctors:(constant_val#num)list`;
   `out:source_nest_ctor_nf list`]SOURCE_POS_FRAME_CLASS_CTOR) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]);;
let source_positivity_class_selection_theorems=[
 "SOURCE_POS_RECORDED_CLASS_CTOR",SOURCE_POS_RECORDED_CLASS_CTOR;
 "SOURCE_POS_GROUP_PARAMETER_READBACK",SOURCE_POS_GROUP_PARAMETER_READBACK;
 "SOURCE_POS_FRAME_CLASS_CTOR",SOURCE_POS_FRAME_CLASS_CTOR;
 "SOURCE_POS_NODE_CLASS_CTOR",SOURCE_POS_NODE_CLASS_CTOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY CLASS SELECTION VERIFIED] %s\n%!" name)source_positivity_class_selection_theorems;;
