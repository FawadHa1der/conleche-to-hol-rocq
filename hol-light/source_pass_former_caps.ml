(* Exact former capabilities at a current member position survive the
   actual constructor installation used by recursor generation. *)
open Con_leche;;
open Source_former_positions;;
open Source_eta_names_block;;
open Source_major_ctor_source;;
let SOURCE_ACCEPTED_FORMER_NAME_CAPS = prove
 (`!r env p isRec out cvs p1 i name.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_nthOption(source_memberNames p1)i=SOME name ==>
   ?cv. source_nthOption cvs i=SOME cv /\ cv_name cv=name /\
    Env_find out name=SOME(CIIndAll cv(source_blockCapsAt p1 i isRec))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MAP cv_name cvs=source_memberNames p1 /\ source_nameNodup(MAP cv_name cvs)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_NAMES];ALL_TAC] THEN
  SUBGOAL_THEN `?cv. source_nthOption cvs i=SOME cv /\ cv_name cv=name`
    (X_CHOOSE_THEN `cv:constant_val` STRIP_ASSUME_TAC) THENL
   [MP_TAC(ASSUME `source_nthOption(source_memberNames p1)i=SOME name`) THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o LAND_CONV) [GSYM(ASSUME `MAP cv_name cvs=source_memberNames p1`)] THEN
    REWRITE_TAC[SOURCE_NTH_OPTION_MAP;SOURCE_OPTION_MAP_SOME] THEN MESON_TAC[];ALL_TAC] THEN
  EXISTS_TAC `cv:constant_val` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `out=source_consBlockInds p1 isRec cvs 0 env` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN];ALL_TAC] THEN
  MP_TAC(SPECL[`cvs:constant_val list`;`p1:source_block_shape`;`isRec:bool`;`0`;`env:kenv`;`i:num`;`cv:constant_val`]
    SOURCE_FORMERS_LOOKUP_INDEX) THEN ASM_REWRITE_TAC[ADD_CLAUSES]);;
let SOURCE_PASS_FORMER_NAME_CAPS = prove
 (`!r fe p isRec q i name np.
   source_checkBlockPass r fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\
   source_nthOption(source_memberNames(source_passShape q))i=SOME name ==>
   ?cv. Env_find(source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)))name=
    SOME(CIIndAll cv(source_blockCapsAt(source_passShape q)i isRec))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_CTOR_RUN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `env:kenv` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL[`r:source_calls`;`source_flattenEnv fe`;`p:source_block_shape`;`isRec:bool`;`env:kenv`;
    `source_passFormers q`;`source_passShape q`;`i:num`;`name:kname`]SOURCE_ACCEPTED_FORMER_NAME_CAPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `cv:constant_val` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `cv:constant_val` THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`env:kenv`;`source_passShape q`;
    `source_zip(source_bs_members(source_passShape q))(source_passFormers q)`;
    `(source_passCtors q,source_passSorts q)`;`np:num`]SOURCE_ACCEPTED_CTORS_LOOKUP_GROWTH) THEN
  ASM_REWRITE_TAC[FST;SOURCE_LOOKUP_GROWTH] THEN ASM_MESON_TAC[]);;
let SOURCE_PASS_OWN_MAJOR_CTOR_NAMES = prove
 (`!r fe p isRec q major i np.
   source_checkBlockPass r fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\
   source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major /\
   source_majorMember major=SOME i ==>
   ?former. Env_find(source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)))
    (source_majorInd major)=SOME(CIIndAll former(source_blockCapsAt(source_passShape q)i isRec)) /\
    caps_ctors(source_blockCapsAt(source_passShape q)i isRec)=MAP(\ca. cv_name(FST ca))(source_majorCtors major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major` THEN
  ASM_REWRITE_TAC[SOURCE_MAJOR_CTOR_SOURCE] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `i:num`;`source_majorInd major`;`np:num`]SOURCE_PASS_FORMER_NAME_CAPS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `former:constant_val`) THEN EXISTS_TAC `former:constant_val` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_passCtors q=MAP source_ms_ctors(source_bs_members(source_passShape q))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
      SOURCE_BLOCK_PASS_CTOR_RUN) THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_ACCEPTED_CTOR_ROWS_EXACT];ALL_TAC] THEN
  SUBGOAL_THEN `source_ms_ctors(source_blockMemberAt(source_passShape q)i)=source_majorCtors major` ASSUME_TAC THENL
   [UNDISCH_TAC `source_nthOption(source_passCtors q)i=SOME(source_majorCtors major)` THEN
    ASM_REWRITE_TAC[SOURCE_NTH_OPTION_MAP;SOURCE_OPTION_MAP_SOME] THEN
    DISCH_THEN(X_CHOOSE_THEN `ms:source_member_shape` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `source_blockMemberAt(source_passShape q)i=ms` SUBST1_TAC THENL
     [ASM_MESON_TAC[SOURCE_BLOCK_MEMBER_AT;SOURCE_NTH_OPTION_RUN];ASM_MESON_TAC[]];
    ASM_REWRITE_TAC[SOURCE_BLOCK_CAPS_COMMON]]);;
let source_pass_former_caps_theorems=[
 "SOURCE_ACCEPTED_FORMER_NAME_CAPS",SOURCE_ACCEPTED_FORMER_NAME_CAPS;
 "SOURCE_PASS_FORMER_NAME_CAPS",SOURCE_PASS_FORMER_NAME_CAPS;
 "SOURCE_PASS_OWN_MAJOR_CTOR_NAMES",SOURCE_PASS_OWN_MAJOR_CTOR_NAMES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PASS FORMER CAPS VERIFIED] %s\n%!" name)source_pass_former_caps_theorems;;
