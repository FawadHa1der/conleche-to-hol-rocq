(* Ordinary minor generation is independent of the fresh field-opening
   depth. This bridges the slot's prefix depth to the full rule prefix. *)
open Con_leche;;
open Source_ordinary_values;;
open Source_gen_depth_open;;
let SOURCE_ORDINARY_MINOR_PARTS = prove
 (`!g c x d ty. ALL(\k. k=SourceFieldOrdinary)(source_ctorKinds x) ==>
   (source_minorTy g c x d=SOME ty <=> ?fvs res ws.
    source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)d=SOME(fvs,res) /\
    source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\
    ty=source_closeTelescope(MAP source_fvarTypeD fvs)d(source_ordinaryConclusion g c x fvs res))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_MINOR_TY;LET_DEF;LET_END_DEF;SOURCE_CLASS_ORDINARY_RECS_EMPTY;LENGTH;list_of_seq;
    SOURCE_OPTION_MAP_M;SOURCE_OPTION_BIND;APPEND_NIL;SOURCE_ORDINARY_CONCLUSION] THEN
  REWRITE_TAC[SOURCE_OPTION_BIND_SOME;injectivity "option";EXISTS_PAIR_THM;FST;SND] THEN MESON_TAC[]);;
let SOURCE_GEN_DEPTH_MAP_SELF = prove
 (`!xs p. ALL(\e. source_fvarRange e<=p)xs ==> MAP(source_depthShift p)xs=xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL;MAP] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[SOURCE_DEPTH_SHIFT_SELF]);;
let SOURCE_ORDINARY_CONCLUSION_SHIFT = prove
 (`!g c x fvs res p. source_fvarRange(source_motVar g c)<=p /\
   ALL(\a. source_fvarRange a<=p)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) ==>
   source_depthShift p(source_ordinaryConclusion g c x fvs res)=
    source_ordinaryConclusion g c x(MAP(source_depthShift p)fvs)(source_depthShift p res)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_ORDINARY_CONCLUSION;SOURCE_DEPTH_SHIFT_APPS;MAP_APPEND;MAP;SOURCE_DEPTH_SHIFT;
    SOURCE_DEPTH_SHIFT_SELF;SOURCE_GEN_DEPTH_MAP_SELF;SOURCE_DEPTH_SHIFT_ARGS;SOURCE_DROP_MAP]);;
let SOURCE_ORDINARY_MINOR_SHIFT = prove
 (`!g c x d ty p. ALL(\k. k=SourceFieldOrdinary)(source_ctorKinds x) /\ source_minorTy g c x d=SOME ty /\ p<=d /\
   source_fvarRange(source_ctorDeclared x)<=p /\ source_fvarRange(source_ctorWalked x)<=p /\
   source_fvarRange(source_motVar g c)<=p /\
   ALL(\a. source_fvarRange a<=p)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) ==>
   source_minorTy g c x(SUC d)=SOME(source_depthShift p ty)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`x:source_class_ctor`;`d:num`;`ty:kexpr`]SOURCE_ORDINARY_MINOR_PARTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `res:kexpr`
    (X_CHOOSE_THEN `ws:kexpr list` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(SUC d)=
    SOME(MAP(source_depthShift p)fvs,source_depthShift p res)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_ctorNumFields x`;`source_ctorDeclared x`;`d:num`;`fvs:kexpr list`;`res:kexpr`;`p:num`]SOURCE_GEN_DEPTH_OPEN) THEN
    ASM_SIMP_TAC[SOURCE_DEPTH_SHIFT_SELF];ALL_TAC] THEN
  SUBGOAL_THEN `source_targetPiDomsWith(MAP(source_depthShift p)fvs)(source_ctorWalked x)=SOME(MAP(source_depthShift p)ws)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`fvs:kexpr list`;`source_ctorWalked x`;`ws:kexpr list`;`p:num`]SOURCE_GEN_DEPTH_DOMAINS) THEN
    ASM_SIMP_TAC[SOURCE_DEPTH_SHIFT_SELF];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`x:source_class_ctor`;`SUC d`;`MAP(source_depthShift p)fvs`;`source_depthShift p res`;
    `MAP(source_depthShift p)ws`]SOURCE_ORDINARY_MINOR_TYPE) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `MAP source_fvarTypeD(MAP(source_depthShift p)fvs)=MAP(source_depthShift p)(MAP source_fvarTypeD fvs)` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_GEN_DEPTH_ANNOTATIONS THEN MAP_EVERY EXISTS_TAC[`source_ctorNumFields x`;`source_ctorDeclared x`;`d:num`;`res:kexpr`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM SOURCE_ORDINARY_CONCLUSION_SHIFT;SOURCE_GEN_DEPTH_TELESCOPE]);;
let SOURCE_ORDINARY_MINOR_DEPTH = prove
 (`!g c x d ty. ALL(\k. k=SourceFieldOrdinary)(source_ctorKinds x) /\ source_minorTy g c x d=SOME ty /\
   source_fvarRange ty<=d /\ source_fvarRange(source_ctorDeclared x)<=d /\ source_fvarRange(source_ctorWalked x)<=d /\
   source_fvarRange(source_motVar g c)<=d /\
   ALL(\a. source_fvarRange a<=d)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) ==>
   !extra. source_minorTy g c x(d+extra)=SOME ty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`x:source_class_ctor`;`d+extra`;`ty:kexpr`;`d:num`]SOURCE_ORDINARY_MINOR_SHIFT) THEN
  ASM_SIMP_TAC[SOURCE_DEPTH_SHIFT_SELF;LE_ADD]);;
let source_ordinary_depth_theorems=[
 "SOURCE_ORDINARY_MINOR_PARTS",SOURCE_ORDINARY_MINOR_PARTS;
 "SOURCE_GEN_DEPTH_MAP_SELF",SOURCE_GEN_DEPTH_MAP_SELF;
 "SOURCE_ORDINARY_CONCLUSION_SHIFT",SOURCE_ORDINARY_CONCLUSION_SHIFT;
 "SOURCE_ORDINARY_MINOR_SHIFT",SOURCE_ORDINARY_MINOR_SHIFT;
 "SOURCE_ORDINARY_MINOR_DEPTH",SOURCE_ORDINARY_MINOR_DEPTH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ORDINARY DEPTH VERIFIED] %s\n%!" name)source_ordinary_depth_theorems;;
