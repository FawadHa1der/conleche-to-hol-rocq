(* Exact outer operation and dependency loops of the source hoist pass. *)
open Con_leche;;
open Source_nat_pins;;
open Source_used_constants;;
open Source_hoist_index;;
open Source_hoist_degree;;
open Source_hoist_walk;;
open Source_hoist_adequacy;;
let SOURCE_H_GROUND = new_definition
 `source_hGround ds i target g=match source_indexGet(source_hoistIndexBuild ds)g with
   NONE -> target | SOME j -> if i<j then
   source_hWalk i(source_hoistDegree ds i)(source_hoistEdges ds i)target[j] else target`;;
let SOURCE_H_GROUNDS = new_recursive_definition list_RECURSION
 `(!ds i target. source_hGrounds [] ds i target=target) /\
  (!g gs ds i target. source_hGrounds(CONS g gs)ds i target=source_hGrounds gs ds i(source_hGround ds i target g))`;;
let SOURCE_H_RECORD = new_definition
 `source_hRecord ds i target d=match source_isNatOpRecord d with
   NONE -> target | SOME c -> source_hGrounds(source_natOpDeps c)ds i target`;;
let SOURCE_H_SCAN = new_recursive_definition list_RECURSION
 `(!ds i target. source_hScan [] ds i target=target) /\
  (!d rest ds i target. source_hScan(CONS d rest)ds i target=source_hScan rest ds(SUC i)(source_hRecord ds i target d))`;;
let SOURCE_H_TARGETS = new_definition
 `source_hTargets ds=source_hScan ds ds 0(MAP(\d:kdeclaration. NONE:num option)ds)`;;
let SOURCE_H_EMPTY = new_definition
 `source_hEmpty target <=> ALL(\slot:num option. slot=NONE)target`;;
let SOURCE_H_GROUND_RUN = prove
 (`!ds i target g j. LENGTH target=LENGTH ds /\ source_indexGet(source_hoistIndexBuild ds)g=SOME j /\ i<j ==>
   source_hRun i(source_hoistEdges ds i)target[j](source_hGround ds i target g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_H_GROUND] THEN
  MATCH_MP_TAC SOURCE_H_COMPLETE THEN EXISTS_TAC `LENGTH(ds:kdeclaration list)` THEN
  ASM_REWRITE_TAC[SOURCE_HOIST_GRAPH_BOUND;ALL] THEN
  MP_TAC(SPEC `ds:kdeclaration list` SOURCE_INDEX_BUILD_BOUNDED) THEN
  REWRITE_TAC[SOURCE_INDEX_BOUNDED] THEN ASM_MESON_TAC[]);;
let SOURCE_H_GROUND_LENGTH = prove
 (`!ds i target g. LENGTH target=LENGTH ds ==> LENGTH(source_hGround ds i target g)=LENGTH ds`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `source_indexGet(source_hoistIndexBuild ds)g`(cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `j:num` ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[SOURCE_H_GROUND] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`ds:kdeclaration list`;`i:num`;`target:(num option)list`;`g:kname`;`j:num`]SOURCE_H_GROUND_RUN) THEN
  ASM_REWRITE_TAC[SOURCE_H_GROUND] THEN ASM_MESON_TAC[SOURCE_H_RUN_LENGTH]);;
let SOURCE_H_GROUNDS_LENGTH = prove
 (`!gs ds i target. LENGTH target=LENGTH ds ==> LENGTH(source_hGrounds gs ds i target)=LENGTH ds`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_H_GROUNDS] THEN ASM_MESON_TAC[SOURCE_H_GROUND_LENGTH]);;
let SOURCE_H_RECORD_LENGTH = prove
 (`!ds i target d. LENGTH target=LENGTH ds ==> LENGTH(source_hRecord ds i target d)=LENGTH ds`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_H_RECORD] THEN
  MP_TAC(ISPEC `source_isNatOpRecord d`(cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC(X_CHOOSE_THEN `c:kname` SUBST1_TAC)) THEN
  ASM_SIMP_TAC[SOURCE_H_GROUNDS_LENGTH]);;
let SOURCE_H_SCAN_LENGTH = prove
 (`!records ds i target. LENGTH target=LENGTH ds ==> LENGTH(source_hScan records ds i target)=LENGTH ds`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_H_SCAN] THEN ASM_MESON_TAC[SOURCE_H_RECORD_LENGTH]);;
let SOURCE_H_TARGETS_LENGTH = prove
 (`!ds. LENGTH(source_hTargets ds)=LENGTH ds`,
  GEN_TAC THEN REWRITE_TAC[SOURCE_H_TARGETS] THEN MATCH_MP_TAC SOURCE_H_SCAN_LENGTH THEN REWRITE_TAC[LENGTH_MAP]);;
let SOURCE_H_EMPTY_SPEC = prove
 (`!target. source_hEmpty target <=> !k. source_hAt target k=NONE`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_H_EMPTY;ALL;SOURCE_H_AT];
    REWRITE_TAC[SOURCE_H_EMPTY;ALL] THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[SOURCE_H_EMPTY]) THEN DISCH_TAC THEN
    EQ_TAC THENL
     [STRIP_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_H_AT;NOT_SUC;PRE] THEN ASM_MESON_TAC[];
      DISCH_TAC THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN REWRITE_TAC[SOURCE_H_AT];
        SUBGOAL_THEN `!k. source_hAt (t:(num option)list) k=NONE` ASSUME_TAC THENL
         [GEN_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `SUC k`) THEN REWRITE_TAC[SOURCE_H_AT;NOT_SUC;PRE];
          ASM_MESON_TAC[]]]]]);;
let source_hoist_targets_theorems = [
 "SOURCE_H_GROUND_RUN",SOURCE_H_GROUND_RUN;
 "SOURCE_H_GROUND_LENGTH",SOURCE_H_GROUND_LENGTH;
 "SOURCE_H_GROUNDS_LENGTH",SOURCE_H_GROUNDS_LENGTH;
 "SOURCE_H_RECORD_LENGTH",SOURCE_H_RECORD_LENGTH;
 "SOURCE_H_SCAN_LENGTH",SOURCE_H_SCAN_LENGTH;
 "SOURCE_H_TARGETS_LENGTH",SOURCE_H_TARGETS_LENGTH;
 "SOURCE_H_EMPTY_SPEC",SOURCE_H_EMPTY_SPEC];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE HOIST TARGETS VERIFIED] %s\n%!" name)source_hoist_targets_theorems;;
