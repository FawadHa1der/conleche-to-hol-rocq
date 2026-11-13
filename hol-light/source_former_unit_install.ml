(* Install exact unitlike laws for a mutual list of former values. Old
   declarations retain their values, and each new name uses its checked index. *)
open Con_leche;;
open Source_recorded_unitlike_value;;
let SOURCE_FORMERS_UNIT_TYPES = prove
 (`!cvs S env cval p isRec w i.
   source_unitTypes S cval env /\ source_nameNodup(MAP cv_name cvs) /\
   (!j cv. source_nthOption cvs j=SOME cv /\ caps_unitlike(source_blockCapsAt p(i+j)isRec) /\
     ~(MEM(cv_name cv)source_reservedBasisNames) ==>
     !phi args x y. LENGTH args=caps_unitParams(source_blockCapsAt p(i+j)isRec) /\
      st_IsTy S(spine_apps S(w(i+j)cv phi)args) /\ st_mem S x(spine_apps S(w(i+j)cv phi)args) /\
      st_mem S y(spine_apps S(w(i+j)cv phi)args) ==> x=y) ==>
   source_unitTypes S(source_formerReadings cvs i w cval)(source_consBlockInds p isRec cvs i env)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_UNIT_TYPES] THEN
  MAP_EVERY X_GEN_TAC[`n:kname`;`cv:constant_val`;`caps:ind_caps`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `MEM(n:kname)(MAP cv_name cvs)` THENL
   [UNDISCH_TAC `MEM(n:kname)(MAP cv_name cvs)` THEN REWRITE_TAC[MEM_MAP] THEN
    DISCH_THEN(X_CHOOSE_THEN `item:constant_val` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `?j. source_nthOption(cvs:constant_val list)j=SOME item` (X_CHOOSE_THEN `j:num` ASSUME_TAC) THENL
     [REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN UNDISCH_TAC `MEM(item:constant_val)cvs` THEN REWRITE_TAC[MEM_EXISTS_EL] THEN MESON_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN `Env_find(source_consBlockInds p isRec cvs i env)(cv_name item)=SOME(CIIndAll item(source_blockCapsAt p(i+j)isRec))` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_FORMERS_LOOKUP_INDEX THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN `(item:constant_val)=cv /\ source_blockCapsAt p(i+j)isRec=caps` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[injectivity "option";injectivity "constant_info"];ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `source_formerReadings cvs i w cval n phi=(w:num->constant_val->(kname->num)->V)(i+j)cv phi` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_FORMER_READINGS_INDEX];ASM_MESON_TAC[]];
    SUBGOAL_THEN `Env_find env n=SOME(CIIndAll cv caps)` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_FORMERS_LOOKUP_OTHER];ALL_TAC] THEN
    ASM_SIMP_TAC[SOURCE_FORMER_READINGS_OTHER] THEN
    UNDISCH_TAC `source_unitTypes S cval env` THEN REWRITE_TAC[SOURCE_UNIT_TYPES] THEN
    DISCH_THEN(MP_TAC o SPECL[`n:kname`;`cv:constant_val`;`caps:ind_caps`]) THEN ASM_REWRITE_TAC[]]);;
let source_former_unit_install_theorems=["SOURCE_FORMERS_UNIT_TYPES",SOURCE_FORMERS_UNIT_TYPES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FORMER UNIT INSTALL VERIFIED] %s\n%!" name)source_former_unit_install_theorems;;
