(* Comparison executes in genEnv; all candidate typing and readings
   remain in evalEnv, including the historical context lookup. These
   environments are independent and are never identified. *)
(* An actual nested call whose computed owner is zero returns to a
   genuine root hole. Its exact generated tag and fitted vector join the
   inherited G branch, without assuming a classification relation. *)
open Con_leche;;
open Source_positivity_root_hole_target_at;;
open Source_positivity_group_root_lookup;;
open Source_positivity_group_hole_descent;;
open Source_positivity_admissible_values;;
open Source_positivity_selected_datum;;
let SOURCE_POS_INHERITED_ROOT_PREDECESSOR_AT = prove
 (`!r env genEnv evalEnv p cvs find ctx holes ctors rd classes tys tbl generated major S cval phi us psi rho prefix
   blocks current g c initial initialBase idx y priorEnv priorVal slot h stack d nf leafDepth leaf roots f field tele majDom walked openDepth openedVars result ty m targetClass indices actualDepth indexReference callFrame candidate values rows dt target forest normalEnv caller prog parentUs parentDs grp base G sigma callerParams X xs.
   ALL(\cv. source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0)cvs /\
   source_blockNestCtx p cvs find=INR(ctx,holes) /\
   source_checkBlockClasses r env p(source_ctxParams ctx)ctors=INR(rd,classes) /\
   source_classesNfs r genEnv p tys tbl classes=INR generated /\ MEM major generated /\
   major=source_storedClassMajor g rd c /\ c<LENGTH(source_readClasses rd) /\
   source_lfpLparams current=source_blockLps p /\ LENGTH(source_lfpParams current)=source_bs_nP p /\
   psi=Level_substFn phi(source_blockLps p)us /\
   initial=source_consValues(MAP(\a. interp S cval evalEnv(source_readAt(LENGTH(source_genPrefix g))a)psi
     (source_consValues prefix rho))(source_ctxParams ctx))initialBase /\
   source_lfpFormerRecords S priorEnv priorVal blocks /\
   source_lfpNames current=source_ctxNames ctx /\ source_ctxNames ctx=source_memberNames p /\
   Env_find priorEnv(source_keyName(source_holeKey h))=NONE /\
   source_posScopedPath ctx stack d nf leafDepth leaf /\ source_posFieldLeaf ctx stack leaf roots /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH stack))leaf /\
   source_hiAt ctx(LENGTH stack)<=d /\
   (!i e. f i=SOME e ==> source_bvarBound e=0) /\
   (!i. i<source_hiAt ctx(LENGTH stack) ==> f i=source_nestHoleImg ctx stack i) /\
   source_eraseFVarTys field=source_eraseFVarTys(source_replaceFVars f nf) /\
   source_targetK53 r genEnv p tys major tele majDom field=INR T /\
   source_stripPis(LENGTH tele)walked=SOME(tele,majDom) /\
   source_openPisAtFvars(LENGTH tele)walked openDepth=SOME(openedVars,result) /\
   source_classLeafAt major majDom /\ getAppFn leaf=EFVar slot ty /\
   SetTheory S /\ source_lfpFormerRecord S current evalEnv cval /\ source_lfpTableShape current /\
   m=source_storedClassMember(APPEND blocks[current])g rd c /\
   source_ihParts g targetClass(LENGTH tele)walked openDepth=SOME(openedVars,indices) /\
   major=source_getDefault(source_genClasses g)targetClass source_defaultMajor /\
   source_partialImages S cval evalEnv psi(source_fieldOpenImages f d openDepth)leafDepth actualDepth indexReference callFrame /\
   source_agreeOff(source_closedHoles leafDepth(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH stack)))indexReference candidate /\
   values=MAP(\a. interp S cval evalEnv(source_readAt actualDepth a)psi callFrame)indices /\
   idx=source_classPoint S(source_storedClassData(APPEND blocks[current])g rd)
    (source_storedClassLevels(APPEND blocks[current])g rd psi)(source_storedClassMember(APPEND blocks[current])g rd)c values /\
   source_spineFit S(source_lfpFrozenValues(source_storedClassData(APPEND blocks[current])g rd c))
    (source_lfpFrozenEnv(source_storedClassData(APPEND blocks[current])g rd c))
    (source_storedClassLevels(APPEND blocks[current])g rd psi c)(source_storedClassParams S cval evalEnv psi rho prefix g rd c)
    (source_lfpIndices(source_storedClassData(APPEND blocks[current])g rd c)(source_storedClassMember(APPEND blocks[current])g rd c))values /\
   rows=source_posAnnotateForest forest 1 0 /\ ALL(\t. source_posOcc t=[])forest /\
   ALL(source_posNodeFrame r normalEnv ctx)(source_posForest forest) /\
   1<=caller /\ caller<1+LENGTH(source_posForest forest) /\
   prog=source_posAnc(source_posIndexedNode rows caller) /\ stack=source_posGroupStack ctx prog parentUs parentDs grp /\
   source_nestHoleAt ctx stack slot=SOME h /\
   (if slot<source_hiAt ctx(LENGTH prog) then source_posOwnerAt ctx rows caller slot else caller)=0 /\
   source_posAdmissibleValues S cval evalEnv psi ctx base blocks current rows initial dt target caller G sigma /\
   source_lfpFormerRecord S(source_posDatum blocks current rows caller)evalEnv cval /\
   (!name. MEM name(MAP FST grp) ==> MEM name(source_lfpNames(source_posDatum blocks current rows caller))) /\
   c_inTupleSpace(st_core S)
    (source_lfpLevel(source_posDatum blocks current rows caller)(source_posLevels blocks current rows psi caller))
    (source_lfpWidth(source_posDatum blocks current rows caller))
    (source_lfpIndexSpace S(source_posDatum blocks current rows caller)(source_posLevels blocks current rows psi caller)callerParams)X /\
   (!k. k<source_lfpWidth(source_posDatum blocks current rows caller) ==>
    source_teleEq S(source_lfpFrozenValues(source_posDatum blocks current rows caller))
     (source_lfpFrozenEnv(source_posDatum blocks current rows caller))(source_posLevels blocks current rows psi caller)
     callerParams(source_posTrueFrame S cval evalEnv psi ctx rows initial dt target caller)
     (source_lfpIndices(source_posDatum blocks current rows caller)k)) /\
   leafDepth=source_hiAt ctx(LENGTH prog)+LENGTH grp+LENGTH xs /\
   candidate=source_consValues xs(source_consValues(source_lfpGroupValues S(source_posDatum blocks current rows caller)
     (source_posLevels blocks current rows psi caller)callerParams X grp)sigma) /\
   st_mem S y(interp S cval evalEnv(source_readAt leafDepth leaf)psi candidate) ==>
   m<source_lfpWidth current /\ st_mem S idx(source_lfpIndexSpace S current psi initial m) /\
   source_posCheckedClassTag S cval evalEnv psi ctx blocks current rows initial dt target
    (LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[current])g rd)
    (source_storedClassLevels(APPEND blocks[current])g rd psi)(source_storedClassParams S cval evalEnv psi rho prefix g rd)
    (source_storedClassMember(APPEND blocks[current])g rd)r genEnv p tys(source_storedClassMajor g rd)
    0 m idx y(c_unionTagged(st_core S)c idx y) /\ G 0 m idx y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(source_root_hole_target_at_spec SOURCE_POS_GROUP_ROOT_HOLE_LOOKUP
   ["env",`normalEnv:kenv`;"b",`caller:num`;"us",`parentUs:klevel list`;"ds",`parentDs:kexpr list`]) THEN
  REWRITE_TAC[GSYM(ASSUME `stack=source_posGroupStack ctx prog parentUs parentDs(grp:(kname#kexpr)list)`)] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_POS_ROOT_HOLE_TARGET_AT)))SOURCE_POS_ROOT_HOLE_TARGET_AT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `~(caller=0) /\ ~(0=caller)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `1<=caller`) THEN MESON_TAC[LE_1];ALL_TAC] THEN
  SUBGOAL_THEN `source_posAncestor rows caller=prog` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_POS_ANCESTOR;ASSUME `~(caller=0)`;GSYM(ASSUME `prog=source_posAnc(source_posIndexedNode rows caller)`)];ALL_TAC] THEN
  ASSUME_TAC(SYM(ASSUME `(if slot<source_hiAt ctx(LENGTH(prog:source_nest_hole list)) then
   source_posOwnerAt ctx (rows:(source_pos_tree#num#num)list) caller slot else caller)=0`)) THEN
  SUBGOAL_THEN `source_posDatum blocks current rows 0=current /\
   source_posLevels blocks current rows psi 0=psi /\
   source_posTrueFrame S cval evalEnv psi ctx rows initial dt target 0=initial` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_POS_DATUM;SOURCE_POS_LEVELS;SOURCE_POS_TRUE_FRAME];ALL_TAC] THEN
  MP_TAC(source_root_hole_target_at_spec SOURCE_POS_GROUP_HOLE_DESCENT
   ["env",`evalEnv:kenv`;"phi",`psi:kname->num`;"b",`caller:num`;"us",`parentUs:klevel list`;
    "ds",`parentDs:kexpr list`;"params",`callerParams:num->V`;"owner",`0`;"d",`leafDepth:num`;"indices",`values:V list`]) THEN
  REWRITE_TAC[ASSUME `source_posDatum blocks current rows 0=current`;
    ASSUME `source_posLevels blocks current rows psi 0=psi`;
    ASSUME `source_posTrueFrame S cval evalEnv psi ctx rows initial dt target 0=initial`;
    GSYM(ASSUME `stack=source_posGroupStack ctx prog parentUs parentDs(grp:(kname#kexpr)list)`)] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   REWRITE_TAC[LET_DEF;LET_END_DEF;ASSUME `~(0=caller)`;
    GSYM(ASSUME `idx=source_tupW S(source_lfpIndexLevel current psi m)values`)] THEN DISCH_TAC] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_positivity_inherited_root_predecessor_at_theorems=["SOURCE_POS_INHERITED_ROOT_PREDECESSOR_AT",SOURCE_POS_INHERITED_ROOT_PREDECESSOR_AT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY INHERITED ROOT PREDECESSOR AT VERIFIED] %s\n%!" name)source_positivity_inherited_root_predecessor_at_theorems;;
