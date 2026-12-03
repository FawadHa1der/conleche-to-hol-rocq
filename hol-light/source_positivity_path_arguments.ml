(* Every product traversed by the actual positivity path has a checked
   hole-free domain. Its argument fits therefore survive candidate changes. *)
open Con_leche;;
open Source_positivity_scoped_leaf;;
open Source_positivity_leaf_path_reading;;
open Source_nonrecursive_fields;;
open Source_hole_telescope;;
open Source_recursive_unused_syntax;;
let SOURCE_POS_PATH_ARGUMENT_READING = prove
 (`!ctx prog d nf leafDepth leaf. source_posScopedPath ctx prog d nf leafDepth leaf ==>
   source_hiAt ctx(LENGTH prog)<=d ==>
   ?tele. leafDepth=d+LENGTH tele /\
    source_readAt d nf=source_mkPis tele(source_readAt leafDepth leaf) /\
    source_teleNoHoles(source_closedHoles d(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog)))tele`,
  MATCH_MP_TAC(derive_strong_induction(SOURCE_POS_SCOPED_PATH_RULES,SOURCE_POS_SCOPED_PATH_INDUCT)) THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN EXISTS_TAC `[]:kexpr list` THEN
    REWRITE_TAC[LENGTH;ADD_CLAUSES;SOURCE_MK_PIS;SOURCE_TELE_NO_HOLES];
    REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check(is_imp o concl)) THEN ANTS_TAC THENL
     [ASM_MESON_TAC[LE];ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `tele:kexpr list` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `source_fvarRange nb<=SUC d` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_POS_SCOPED_PATH_FRAME;SOURCE_FRAME;SOURCE_WSCOPED_RANGE];ALL_TAC] THEN
    EXISTS_TAC `CONS(source_readAt d A)tele` THEN
    ASM_SIMP_TAC[LENGTH;ADD_CLAUSES;SOURCE_READ_ABSTRACT_PI;SOURCE_MK_PIS;SOURCE_TELE_NO_HOLES;
      GSYM SOURCE_CLOSED_HOLES_SHIFT] THEN
    MATCH_MP_TAC SOURCE_READ_NO_HOLES THEN EXISTS_TAC `source_ctxNames ctx` THEN
    ASM_MESON_TAC[SOURCE_FRAME;SOURCE_WSCOPED_RANGE]]);;
let SOURCE_POS_PATH_RAW_PREFIX = prove
 (`!ctx prog d nf leafDepth leaf k.
   source_posScopedPath ctx prog d nf leafDepth leaf /\ leafDepth=d+k ==>
   ?fs body. source_stripPis k nf=SOME(fs,body)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`d:num`;`nf:kexpr`;`leafDepth:num`;`leaf:kexpr`]
    SOURCE_POS_LEAF_PATH_READING) THEN ANTS_TAC THENL
   [ASM_MESON_TAC[SOURCE_POS_SCOPED_PATH_FRAME];ALL_TAC] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[SOURCE_POS_SCOPED_PATH_FRAME;SOURCE_FRAME;SOURCE_WSCOPED_RANGE];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `tele:kexpr list` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `LENGTH(tele:kexpr list)=k` ASSUME_TAC THENL [ASM_MESON_TAC[EQ_ADD_LCANCEL];ALL_TAC] THEN
  MP_TAC(SPECL[`k:num`;`nf:kexpr`;`d:num`;`0`;`tele:kexpr list`;`source_readAt leafDepth leaf`]SOURCE_STRIP_CLOSE_INVERSE) THEN
  REWRITE_TAC[GSYM SOURCE_READ_AT] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[SOURCE_STRIP_MK_PIS];MESON_TAC[]]);;
let SOURCE_POS_PATH_CANDIDATE_APPLICATION = prove
 (`!S cval env phi ctx prog d nf leafDepth leaf k rho candidate value xs.
   SetTheory S /\ source_posScopedPath ctx prog d nf leafDepth leaf /\
   source_hiAt ctx(LENGTH prog)<=d /\ leafDepth=d+k /\
   source_agreeOff(source_closedHoles d(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog)))rho candidate /\
   source_spineFit S cval env phi rho(source_readCtorFields d k nf)xs /\
   st_mem S value(interp S cval env(source_readAt d nf)phi candidate) ==>
   st_mem S(spine_apps S value xs)
    (interp S cval env(source_readAt leafDepth leaf)phi(source_consValues xs candidate))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`d:num`;`nf:kexpr`;`leafDepth:num`;`leaf:kexpr`]
    SOURCE_POS_PATH_ARGUMENT_READING) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `tele:kexpr list` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `LENGTH(tele:kexpr list)=k` ASSUME_TAC THENL [ASM_MESON_TAC[EQ_ADD_LCANCEL];ALL_TAC] THEN
  MP_TAC(ASSUME `LENGTH(tele:kexpr list)=k`) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `LENGTH(tele:kexpr list)=k`]) THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_readCtorFields d k nf=tele` ASSUME_TAC THENL
   [MP_TAC(SPECL[`d:num`;`k:num`;`nf:kexpr`;`tele:kexpr list`;`source_readAt leafDepth leaf`]SOURCE_READ_CTOR_EXACT) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_spineFit S cval env phi candidate tele xs` ASSUME_TAC THENL
   [MP_TAC(SPECL[`tele:kexpr list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
      `source_agreeOff(source_closedHoles d(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list))))`]
      SOURCE_SPINE_FIT_MONO) THEN ANTS_TAC THENL
     [MATCH_MP_TAC SOURCE_TELE_NO_HOLES_MONO THEN
      EXISTS_TAC `source_closedHoles d(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))` THEN
      ASM_REWRITE_TAC[SOURCE_AGREES_OFF];
      DISCH_THEN(MP_TAC o SPECL[`rho:num->V`;`candidate:num->V`;`xs:V list`]) THEN ASM_MESON_TAC[]];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_MK_PIS_APPLY_MEMBER THEN EXISTS_TAC `tele:kexpr list` THEN ASM_REWRITE_TAC[] THEN
  ACCEPT_TAC(REWRITE_RULE[ASSUME `source_readAt d nf=source_mkPis tele(source_readAt(d+k)leaf)`]
    (ASSUME `st_mem S value(interp S cval env(source_readAt d nf)phi candidate)`)));;
let source_positivity_path_arguments_theorems=[
 "SOURCE_POS_PATH_ARGUMENT_READING",SOURCE_POS_PATH_ARGUMENT_READING;
 "SOURCE_POS_PATH_RAW_PREFIX",SOURCE_POS_PATH_RAW_PREFIX;
 "SOURCE_POS_PATH_CANDIDATE_APPLICATION",SOURCE_POS_PATH_CANDIDATE_APPLICATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY PATH ARGUMENTS VERIFIED] %s\n%!" name)source_positivity_path_arguments_theorems;;
