(* A visible checked former has a concrete semantic value for every
   universe valuation. The single-entry model extension uses that value. *)
open Con_leche;;
open Source_checked_former;;
open Source_value_install;;
let SOURCE_NAMED_FORMER = new_definition
 `source_namedFormer S cval env ctx cv iws fields results m phi=
   source_checkedFormerValue S cval env phi ctx(\i. st_empty S)cv(iws phi)fields results m`;;
let SOURCE_CHECKED_FORMER_CONSTANT = prove
 (`!r env p isRec out cvs p1 ctx hs m cv caps.
   source_checkBlockInds r env p isRec=INR(out,(cvs,p1)) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ m<LENGTH(source_ctxNames ctx) /\
   source_ctxFind ctx(source_getDefault(source_ctxNames ctx)m NAnon)=SOME(CIIndAll cv caps) ==>
   source_checkConstantVal r env cv=INR T`,
  MESON_TAC[SOURCE_CHECKED_FORMER_RUN;SOURCE_BLOCK_FORMER_CHECKED]);;
let SOURCE_NAMED_FORMER_REALIZES = prove
 (`!S cval env r p isRec out cvs p1 ctx hs m cv caps iws fields results.
   SetTheory S /\ (!phi. source_callsSound S cval env phi r) /\
   source_checkBlockInds r env p isRec=INR(out,(cvs,p1)) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ m<LENGTH(source_ctxNames ctx) /\
   source_ctxFind ctx(source_getDefault(source_ctxNames ctx)m NAnon)=SOME(CIIndAll cv caps) ==>
   !phi rho. source_gradedTy S cval env phi rho(cv_type cv) /\
    st_mem S(source_namedFormer S cval env ctx cv iws fields results m phi)(interp S cval env(cv_type cv)phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECKED_FORMER_GRADED];ALL_TAC] THEN
  SUBGOAL_THEN `source_closedWithParams(cv_lparams cv)(cv_type cv)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECKED_FORMER_CONSTANT;SOURCE_CHECK_CONSTANT_SCOPE];ALL_TAC] THEN
  SUBGOAL_THEN `interp S cval env(cv_type cv)phi rho=interp S cval env(cv_type cv)phi(\i. st_empty S)` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLOSED_READING];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_NAMED_FORMER] THEN ASM_MESON_TAC[SOURCE_CHECKED_FORMER_MEMBER]);;
let SOURCE_NAMED_FORMER_ENTRY_MODEL = prove
 (`!S cval env r p isRec out cvs p1 ctx hs m cv caps iws fields results.
   SetTheory S /\ GradedEnvModel S env cval /\ (!phi. source_callsSound S cval env phi r) /\
   source_checkBlockInds r env p isRec=INR(out,(cvs,p1)) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ m<LENGTH(source_ctxNames ctx) /\
   source_ctxFind ctx(source_getDefault(source_ctxNames ctx)m NAnon)=SOME(CIIndAll cv caps) ==>
   GradedEnvModel S(MK_env(CONS(CIIndAll cv caps)(env_consts env))(env_tables env))
    (extend_cval(cv_name cv)(source_namedFormer S cval env ctx cv iws fields results m)cval)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_checkConstantVal r env cv=INR T` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECKED_FORMER_CONSTANT];ALL_TAC] THEN
  SUBGOAL_THEN `Env_find env(cv_name cv)=NONE /\ ~MEM(cv_name cv)source_reservedBasisNames` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_RUN];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`CIIndAll cv caps`;
    `source_namedFormer S cval env ctx cv iws fields results m`] SOURCE_GRADED_MODEL_EXTEND) THEN
  ASM_REWRITE_TAC[ci_name;toConstantVal;const_value;distinctness "option"] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_RESERVED_BASIS_NAMES;MEM];
    ASM_MESON_TAC[SOURCE_RESERVED_BASIS_NAMES;MEM];
    ASM_MESON_TAC[SOURCE_RESERVED_BASIS_NAMES;MEM];
    ASM_MESON_TAC[SOURCE_NAMED_FORMER_REALIZES;SOURCE_GRADEDTY]]);;
let source_named_former_theorems = [
 "SOURCE_CHECKED_FORMER_CONSTANT",SOURCE_CHECKED_FORMER_CONSTANT;
 "SOURCE_NAMED_FORMER_REALIZES",SOURCE_NAMED_FORMER_REALIZES;
 "SOURCE_NAMED_FORMER_ENTRY_MODEL",SOURCE_NAMED_FORMER_ENTRY_MODEL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NAMED FORMER VERIFIED] %s\n%!" name)source_named_former_theorems;;
