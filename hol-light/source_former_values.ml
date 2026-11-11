(* The concrete mutual installation retains old values and assigns the
   constructed curried value at every accepted member's exact position. *)
open Con_leche;;
open Source_accepted_former_model;;
let SOURCE_FORMER_READINGS_OTHER = prove
 (`!cvs i w cval n phi. ~MEM n(MAP cv_name cvs) ==>
   source_formerReadings cvs i w cval n phi=cval n phi`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_FORMER_READINGS;MAP;MEM;DE_MORGAN_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN REWRITE_TAC[extend_cval] THEN ASM_MESON_TAC[]);;
let SOURCE_FORMER_READINGS_INDEX = prove
 (`!cvs i w cval j cv phi. source_nameNodup(MAP cv_name cvs) /\ source_nthOption cvs j=SOME cv ==>
   source_formerReadings cvs i w cval(cv_name cv)phi=w(i+j)cv phi`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_NTH_OPTION_RUN;LENGTH;LT];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(SPEC `j:num` num_CASES) THEN
  REWRITE_TAC[MAP;SOURCE_NAME_NODUP;SOURCE_NTH_OPTION_CONS;injectivity "option"] THEN STRIP_TAC THENL
   [SUBGOAL_THEN `(cv:constant_val)=h` SUBST_ALL_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    ASM_SIMP_TAC[SOURCE_FORMER_READINGS;SOURCE_FORMER_READINGS_OTHER;ADD_CLAUSES;extend_cval];
    REWRITE_TAC[SOURCE_FORMER_READINGS;ADD_CLAUSES] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL[`SUC i`;`w:num->constant_val->(kname->num)->V`;
     `extend_cval(cv_name h)((w:num->constant_val->(kname->num)->V)i h)cval`;`n:num`;`cv:constant_val`;`phi:kname->num`]) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES]]);;
let SOURCE_ACCEPTED_FORMER_VALUE = prove
 (`!S cval env r p isRec out cvs p1 ctx hs iws fields results j cv.
   source_checkBlockInds r env p isRec=INR(out,(cvs,p1)) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ source_nthOption cvs j=SOME cv ==>
   Env_find out(cv_name cv)=SOME(CIIndAll cv(source_blockCapsAt p1 j isRec)) /\
   !phi. source_acceptedFormerReadings S cval env ctx iws fields results cvs(cv_name cv)phi=
    source_namedFormer S cval env ctx cv iws fields results j phi`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nameNodup(MAP cv_name cvs)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_NAMES];ALL_TAC] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `out=source_consBlockInds p1 isRec cvs 0 env` SUBST1_TAC THENL
     [ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN];ALL_TAC] THEN
    MP_TAC(SPECL[`cvs:constant_val list`;`p1:source_block_shape`;`isRec:bool`;`0`;`env:kenv`;`j:num`;`cv:constant_val`]
      SOURCE_FORMERS_LOOKUP_INDEX) THEN ASM_REWRITE_TAC[ADD_CLAUSES];
    REWRITE_TAC[SOURCE_ACCEPTED_FORMER_READINGS] THEN GEN_TAC THEN
    MP_TAC(SPECL[`cvs:constant_val list`;`0`;`\j cv. source_namedFormer S cval env ctx cv iws fields results j`;
     `cval:kname->(kname->num)->V`;`j:num`;`cv:constant_val`;`phi:kname->num`] SOURCE_FORMER_READINGS_INDEX) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES]]);;
let SOURCE_ACCEPTED_FORMERS_OLD = prove
 (`!S cval env r p isRec out cvs p1 ctx iws fields results n ci.
   source_checkBlockInds r env p isRec=INR(out,(cvs,p1)) /\ Env_find env n=SOME ci ==>
   Env_find out n=SOME ci /\
   !phi. source_acceptedFormerReadings S cval env ctx iws fields results cvs n phi=cval n phi`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~MEM(n:kname)(MAP cv_name cvs)` ASSUME_TAC THENL
   [REWRITE_TAC[MEM_MAP] THEN DISCH_THEN(X_CHOOSE_THEN `cv:constant_val` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `Env_find env(cv_name cv)=NONE` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_BLOCK_INDS_MEMBER;SOURCE_BLOCK_FORMER_CHECKED;SOURCE_CHECK_CONSTANT_RUN];
      ASM_MESON_TAC[distinctness "option"]];ALL_TAC] THEN
  SUBGOAL_THEN `out=source_consBlockInds p1 isRec cvs 0 env` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_FORMERS_LOOKUP_OTHER;SOURCE_ACCEPTED_FORMER_READINGS;SOURCE_FORMER_READINGS_OTHER]);;
let source_former_values_theorems = [
 "SOURCE_FORMER_READINGS_OTHER",SOURCE_FORMER_READINGS_OTHER;
 "SOURCE_FORMER_READINGS_INDEX",SOURCE_FORMER_READINGS_INDEX;
 "SOURCE_ACCEPTED_FORMER_VALUE",SOURCE_ACCEPTED_FORMER_VALUE;
 "SOURCE_ACCEPTED_FORMERS_OLD",SOURCE_ACCEPTED_FORMERS_OLD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FORMER VALUES VERIFIED] %s\n%!" name)source_former_values_theorems;;
