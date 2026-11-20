(* Scope and depth independence for the complete generated IH type.
   Earlier IH binders do not change its closed source expression. *)
open Con_leche;;
open Source_generated_ih_depth;;
open Source_call_row_bounds;;
let SOURCE_CALL_IH_TYPE_BOUNDS = prove
 (`!g t tele w f d ty. source_callIHType g t tele w f d=SOME ty /\
   source_fvarRange w<=d /\ source_bvarBound w=0 /\
   source_fvarRange f<=d /\ source_bvarBound f=0 /\
   source_fvarRange(source_motVar g t)<=d /\ source_bvarBound(source_motVar g t)=0 ==>
   source_fvarRange ty<=d /\ source_bvarBound ty=0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_callIHType g t tele w f d=SOME ty` THEN
  REWRITE_TAC[SOURCE_CALL_IH_TYPE;SOURCE_OPTION_BIND_SOME;EXISTS_PAIR_THM;FST;SND;injectivity "option"] THEN
  DISCH_THEN(X_CHOOSE_THEN `vs:kexpr list`(X_CHOOSE_THEN `indices:kexpr list` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ty=source_closeTelescope(MAP source_fvarTypeD vs)d
    (mkAppN(source_motVar g t)(APPEND indices[mkAppN f vs]))` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`t:num`;`tele:num`;`w:kexpr`;`f:kexpr`;`d:num`;`vs:kexpr list`;
    `indices:kexpr list`;`source_motVar g t`]SOURCE_CALL_PARTS_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[GSYM SOURCE_ERASE_FRAME;SOURCE_ERASE_TELESCOPE] THEN
  MATCH_MP_TAC SOURCE_CLOSE_TELESCOPE_FRAME THEN ASM_REWRITE_TAC[SOURCE_ERASE_FRAME;LENGTH_MAP]);;
let SOURCE_CALL_IH_TYPE_DEPTH = prove
 (`!g t tele w f d ty. source_callIHType g t tele w f d=SOME ty /\
   source_fvarRange w<=d /\ source_bvarBound w=0 /\
   source_fvarRange f<=d /\ source_bvarBound f=0 /\
   source_fvarRange(source_motVar g t)<=d /\ source_bvarBound(source_motVar g t)=0 ==>
   !extra. source_callIHType g t tele w f(d+extra)=SOME ty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange ty<=d /\ source_bvarBound ty=0` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CALL_IH_TYPE_BOUNDS THEN
    MAP_EVERY EXISTS_TAC[`g:source_class_gen`;`t:num`;`tele:num`;`w:kexpr`;`f:kexpr`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`t:num`;`tele:num`;`w:kexpr`;`f:kexpr`;`d+extra`;`ty:kexpr`;`d:num`]
    SOURCE_CALL_IH_TYPE_SHIFT) THEN ASM_SIMP_TAC[SOURCE_DEPTH_SHIFT_SELF;LE_ADD]);;
let SOURCE_IH_TYPE_BASE = prove
 (`!g x d fvs ws l q ty. source_getDefault(source_ihRows x)l(0,(0,0))=q /\
   source_callIHType g(FST(SND q))(SND(SND q))(source_getDefault ws(FST q)(EBVar 0))
    (source_getDefault fvs(FST q)(EBVar 0))(d+source_ctorNumFields x)=SOME ty /\
   source_fvarRange(source_getDefault ws(FST q)(EBVar 0))<=d+source_ctorNumFields x /\
   source_bvarBound(source_getDefault ws(FST q)(EBVar 0))=0 /\
   source_fvarRange(source_getDefault fvs(FST q)(EBVar 0))<=d+source_ctorNumFields x /\
   source_bvarBound(source_getDefault fvs(FST q)(EBVar 0))=0 /\
   source_fvarRange(source_motVar g(FST(SND q)))<=d+source_ctorNumFields x /\
   source_bvarBound(source_motVar g(FST(SND q)))=0 ==>
   source_ihType g x d fvs ws l=SOME ty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_IH_TYPE;LET_DEF;LET_END_DEF;GSYM SOURCE_CALL_IH_TYPE;ADD_ASSOC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`FST(SND(q:num#num#num))`;`SND(SND(q:num#num#num))`;
    `source_getDefault ws(FST(q:num#num#num))(EBVar 0)`;`source_getDefault fvs(FST(q:num#num#num))(EBVar 0)`;
    `d+source_ctorNumFields x`;`ty:kexpr`]SOURCE_CALL_IH_TYPE_DEPTH) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num`) THEN REWRITE_TAC[ADD_ASSOC]);;
let source_call_ih_depth_theorems=[
 "SOURCE_CALL_IH_TYPE_BOUNDS",SOURCE_CALL_IH_TYPE_BOUNDS;
 "SOURCE_CALL_IH_TYPE_DEPTH",SOURCE_CALL_IH_TYPE_DEPTH;
 "SOURCE_IH_TYPE_BASE",SOURCE_IH_TYPE_BASE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CALL IH DEPTH VERIFIED] %s\n%!" name)source_call_ih_depth_theorems;;
