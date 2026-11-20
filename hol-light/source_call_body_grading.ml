(* An actual generated IH type exposes its graded motive application after
   the call arguments fit. Preceding IH values are removed by exact bounds. *)
open Con_leche;;
open Source_sequential_grading;;
open Source_call_ih_depth;;
open Source_telescope_context;;
let SOURCE_CALL_IH_BODY_GRADE = prove
 (`!g t tele w f d ty vs indices S cval env phi rho prior args.
   source_callIHType g t tele w f d=SOME ty /\ source_ihParts g t tele w d=SOME(vs,indices) /\
   source_fvarRange w<=d /\ source_bvarBound w=0 /\
   source_fvarRange f<=d /\ source_bvarBound f=0 /\
   source_fvarRange(source_motVar g t)<=d /\ source_bvarBound(source_motVar g t)=0 /\
   source_gradedTy S cval env phi(source_consValues prior rho)(source_readAt(d+LENGTH prior)ty) /\
   source_spineFit S cval env phi rho(source_readFields d(MAP source_fvarTypeD vs))args ==>
   source_gradedTy S cval env phi(source_consValues args rho)
    (source_readAt(d+LENGTH vs)(mkAppN(source_motVar g t)(APPEND indices[mkAppN f vs])))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange ty<=d /\ source_bvarBound ty=0` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CALL_IH_TYPE_BOUNDS THEN
    MAP_EVERY EXISTS_TAC[`g:source_class_gen`;`t:num`;`tele:num`;`w:kexpr`;`f:kexpr`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_gradedTy S cval env phi rho(source_readAt d ty)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`d:num`;`ty:kexpr`;`prior:V list`;`S:st_ops`;`cval:kname->(kname->num)->V`;
      `env:kenv`;`phi:kname->num`;`rho:num->V`]SOURCE_BOUNDS_LIFT_GRADED) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ty=source_closeTelescope(MAP source_fvarTypeD vs)d
    (mkAppN(source_motVar g t)(APPEND indices[mkAppN f vs]))` ASSUME_TAC THENL
   [UNDISCH_TAC `source_callIHType g t tele w f d=SOME ty` THEN
    ASM_REWRITE_TAC[SOURCE_CALL_IH_TYPE;SOURCE_OPTION_BIND;FST;SND;injectivity "option"] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`t:num`;`tele:num`;`w:kexpr`;`f:kexpr`;`d:num`;
    `vs:kexpr list`;`indices:kexpr list`;`source_motVar g t`]SOURCE_CALL_PARTS_BOUNDS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_GRADED_TELESCOPE_TAIL THEN
  EXISTS_TAC `source_readFields d(MAP source_fvarTypeD vs)` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`MAP source_fvarTypeD vs`;`d:num`;
    `mkAppN(source_motVar g t)(APPEND indices[mkAppN f vs])`]SOURCE_READ_CLOSE_TELESCOPE_BOUNDS) THEN
  ASM_REWRITE_TAC[LENGTH_MAP] THEN DISCH_THEN(fun th->ASM_REWRITE_TAC[GSYM th] THEN ASM_MESON_TAC[]));;
let source_call_body_grading_theorems=["SOURCE_CALL_IH_BODY_GRADE",SOURCE_CALL_IH_BODY_GRADE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CALL BODY GRADING VERIFIED] %s\n%!" name)source_call_body_grading_theorems;;
