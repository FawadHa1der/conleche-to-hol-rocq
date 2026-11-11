(* Concrete source normalization after an accepted declaration fold preserves
   the missing-hole domains established from the raw nonrecursive flag. *)
open Con_leche;;
open Source_nonrecursive_telescope;;
open Source_nonrecursive_crest;;
let SOURCE_ACCEPTED_NONRECURSIVE_DOMAINS = prove
 (`!decls r pins base block isRec env cvs p1 mode ms cv nf us ds holes crest lo hi dep j n ctx fuel prog st ks nds body st'.
   source_checkFullFold r pins source_fullEmpty decls=INR base /\
   source_checkBlockInds r(source_flattenEnv base)block isRec=INR(env,cvs,p1) /\
   ~source_blockRawRec p1 /\ MEM ms(source_bs_members p1) /\ MEM(cv,nf)(source_ms_ctors ms) /\
   source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\
   source_boundVariables(APPEND ds holes) /\ LENGTH(source_memberNames p1)=LENGTH holes /\
   dep+j=LENGTH(APPEND ds holes) /\ LENGTH ds<=lo /\ hi<=dep+j /\
   source_nestCrest(source_memberNames p1)us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
   source_nestFields(source_nestPos(source_core mode)env ctx fuel)prog dep n j crest st=INR(ks,(nds,(body,st'))) ==>
   source_teleNoHoles(source_closedHoles(dep+j)lo hi)(source_readFields(dep+j)nds)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`n:num`;`ctx:source_nest_ctx`;`source_core mode`;`env:kenv`;`fuel:num`;`prog:source_nest_hole list`;
    `dep:num`;`j:num`;`crest:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;`nds:kexpr list`;
    `body:kexpr`;`st':source_nest_state`;`lo:num`;`hi:num`]SOURCE_DOMAIN_GAPS_FIELDS_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_STRUCTURAL_CORE];
    ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_STRUCTURAL_CORE];
    MP_TAC(SPECL[`source_memberNames p1`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;
      `source_instantiateLevels(cv_lparams cv)us(cv_type cv)`;`crest:kexpr`] SOURCE_CREST_FRAME) THEN
    ASM_REWRITE_TAC[SOURCE_LEVELS_RANGE;SOURCE_LEVELS_BOUND;LE_0];
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_BLOCK_NONRECURSIVE_CREST THEN
    MAP_EVERY EXISTS_TAC[`p1:source_block_shape`;`ms:source_member_shape`;`cv:constant_val`;`nf:num`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LE_TRANS]]);;
let SOURCE_ACCEPTED_NONRECURSIVE_RETURN = prove
 (`!decls r pins base block isRec env cvs p1 mode n ctx fuel prog dep j crest st ks nds body st' names lo hi.
   source_checkFullFold r pins source_fullEmpty decls=INR base /\
   source_checkBlockInds r(source_flattenEnv base)block isRec=INR(env,cvs,p1) /\ source_frame(dep+j)crest /\ hi<=dep+j /\
   source_nestFields(source_nestPos(source_core mode)env ctx fuel)prog dep n j crest st=INR(ks,(nds,(body,st'))) /\
   ALL(\a. ~source_nestOcc names lo hi a)(getAppArgs body) ==>
   ALL(source_noHoles(source_afterHoles(source_closedHoles(dep+j)lo hi)(source_readFields(dep+j)nds)))
    (MAP(source_readAt(dep+j+n))(getAppArgs body))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_whnfFrames(source_core mode)env` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_WHNF_FRAMES];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(nds:kexpr list)=n /\ source_frame(dep+j+n)body` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_FIELDS_LENGTH;SOURCE_NEST_FIELDS_FRAMES];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_AFTER_CLOSED_HOLES;SOURCE_READ_FIELDS_LENGTH] THEN
  MP_TAC(SPECL[`dep+j+n`;`names:kname list`;`lo:num`;`hi:num`;`body:kexpr`]SOURCE_FRAMED_RETURN_CLOSED) THEN
  ASM_REWRITE_TAC[ADD_ASSOC]);;
let source_nonrecursive_accepted_theorems=[
 "SOURCE_ACCEPTED_NONRECURSIVE_DOMAINS",SOURCE_ACCEPTED_NONRECURSIVE_DOMAINS;
 "SOURCE_ACCEPTED_NONRECURSIVE_RETURN",SOURCE_ACCEPTED_NONRECURSIVE_RETURN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NONRECURSIVE ACCEPTED VERIFIED] %s\n%!" name)source_nonrecursive_accepted_theorems;;
