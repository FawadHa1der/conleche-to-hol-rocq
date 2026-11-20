(* The generated minor type retains all recursive IH binders when its
   fresh field-opening depth is increased to the complete rule prefix. *)
open Con_leche;;
open Source_generated_ih_depth;;
let SOURCE_GET_DEFAULT_SHIFT = prove
 (`!xs i p. source_getDefault(MAP(source_depthShift p)xs)i(EBVar 0)=
   source_depthShift p(source_getDefault xs i(EBVar 0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_GET_DEFAULT;LENGTH_MAP] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[EL_MAP;SOURCE_DEPTH_SHIFT]);;
let SOURCE_OPTION_MAPM_TRANSFORM = prove
 (`!xs:A list. !f:A->B option. !g:A->D option. !h:B->D. !ys.
   source_optionMapM f xs=SOME ys /\
   (!a b. MEM a xs /\ f a=SOME b ==> g a=SOME(h b)) ==>
   source_optionMapM g xs=SOME(MAP h ys)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(ys:B list)=LENGTH(xs:A list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPTION_MAPM_LENGTH];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_OPTION_MAPM_SOME;LIST_EQ] THEN
  ASM_REWRITE_TAC[LENGTH_MAP] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[EL_MAP;LENGTH_MAP] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_MESON_TAC[SOURCE_OPTION_MAPM_EL;MEM_EL]);;
let SOURCE_IH_TYPE_SHIFT = prove
 (`!g x d fvs ws l ty p. source_ihType g x d fvs ws l=SOME ty /\ p<=d /\
   source_fvarRange(source_motVar g(FST(SND(source_getDefault(source_ihRows x)l(0,(0,0))))))<=p ==>
   source_ihType g x(SUC d)(MAP(source_depthShift p)fvs)(MAP(source_depthShift p)ws)l=
    SOME(source_depthShift p ty)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_IH_TYPE;LET_DEF;LET_END_DEF;GSYM SOURCE_CALL_IH_TYPE;
    SOURCE_GET_DEFAULT_SHIFT;ADD_CLAUSES] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_CALL_IH_TYPE_SHIFT THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[LE_TRANS;LE_ADD]);;
let SOURCE_GENERATED_MINOR_SHIFT = prove
 (`!g c x d ty p. source_minorTy g c x d=SOME ty /\ p<=d /\
   source_fvarRange(source_ctorDeclared x)<=p /\ source_fvarRange(source_ctorWalked x)<=p /\
   source_fvarRange(source_motVar g c)<=p /\
   ALL(\a. source_fvarRange a<=p)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) /\
   ALL(\row. source_fvarRange(source_motVar g(FST(SND row)))<=p)(source_ihRows x) ==>
   source_minorTy g c x(SUC d)=SOME(source_depthShift p ty)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`x:source_class_ctor`;`d:num`;`ty:kexpr`]SOURCE_MINOR_TYPE_PARTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `res:kexpr`
    (X_CHOOSE_THEN `ws:kexpr list`(X_CHOOSE_THEN `ihs:kexpr list` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(SUC d)=
    SOME(MAP(source_depthShift p)fvs,source_depthShift p res)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_ctorNumFields x`;`source_ctorDeclared x`;`d:num`;`fvs:kexpr list`;`res:kexpr`;`p:num`]SOURCE_GEN_DEPTH_OPEN) THEN
    ASM_SIMP_TAC[SOURCE_DEPTH_SHIFT_SELF];ALL_TAC] THEN
  SUBGOAL_THEN `source_targetPiDomsWith(MAP(source_depthShift p)fvs)(source_ctorWalked x)=SOME(MAP(source_depthShift p)ws)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`fvs:kexpr list`;`source_ctorWalked x`;`ws:kexpr list`;`p:num`]SOURCE_GEN_DEPTH_DOMAINS) THEN
    ASM_SIMP_TAC[SOURCE_DEPTH_SHIFT_SELF];ALL_TAC] THEN
  SUBGOAL_THEN `source_optionMapM(source_ihType g x(SUC d)(MAP(source_depthShift p)fvs)(MAP(source_depthShift p)ws))
    (list_of_seq(\i. i)(LENGTH(source_ihRows x)))=SOME(MAP(source_depthShift p)ihs)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_OPTION_MAPM_TRANSFORM THEN EXISTS_TAC `source_ihType g x d fvs ws` THEN
    ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC[`l:num`;`ity:kexpr`] THEN STRIP_TAC THEN
    MATCH_MP_TAC SOURCE_IH_TYPE_SHIFT THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `l<LENGTH(source_ihRows x)` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_SEQ_MEMBER];ALL_TAC] THEN
    ASM_SIMP_TAC[SOURCE_GET_DEFAULT] THEN ASM_MESON_TAC[ALL_MEM;MEM_EL];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_MINOR_TYPE_PARTS] THEN MAP_EVERY EXISTS_TAC
   [`MAP(source_depthShift p)fvs`;`source_depthShift p res`;`MAP(source_depthShift p)ws`;`MAP(source_depthShift p)ihs`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `MAP source_fvarTypeD(MAP(source_depthShift p)fvs)=MAP(source_depthShift p)(MAP source_fvarTypeD fvs)` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_GEN_DEPTH_ANNOTATIONS THEN MAP_EVERY EXISTS_TAC[`source_ctorNumFields x`;`source_ctorDeclared x`;`d:num`;`res:kexpr`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM SOURCE_ORDINARY_CONCLUSION_SHIFT;GSYM MAP_APPEND;SOURCE_GEN_DEPTH_TELESCOPE]);;
let SOURCE_GENERATED_MINOR_DEPTH = prove
 (`!g c x d ty. source_minorTy g c x d=SOME ty /\
   source_fvarRange ty<=d /\ source_fvarRange(source_ctorDeclared x)<=d /\ source_fvarRange(source_ctorWalked x)<=d /\
   source_fvarRange(source_motVar g c)<=d /\
   ALL(\a. source_fvarRange a<=d)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) /\
   ALL(\row. source_fvarRange(source_motVar g(FST(SND row)))<=d)(source_ihRows x) ==>
   !extra. source_minorTy g c x(d+extra)=SOME ty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`x:source_class_ctor`;`d+extra`;`ty:kexpr`;`d:num`]SOURCE_GENERATED_MINOR_SHIFT) THEN
  ASM_SIMP_TAC[SOURCE_DEPTH_SHIFT_SELF;LE_ADD]);;
let source_generated_minor_depth_theorems=[
 "SOURCE_GET_DEFAULT_SHIFT",SOURCE_GET_DEFAULT_SHIFT;
 "SOURCE_OPTION_MAPM_TRANSFORM",SOURCE_OPTION_MAPM_TRANSFORM;
 "SOURCE_IH_TYPE_SHIFT",SOURCE_IH_TYPE_SHIFT;
 "SOURCE_GENERATED_MINOR_SHIFT",SOURCE_GENERATED_MINOR_SHIFT;
 "SOURCE_GENERATED_MINOR_DEPTH",SOURCE_GENERATED_MINOR_DEPTH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED MINOR DEPTH VERIFIED] %s\n%!" name)source_generated_minor_depth_theorems;;
