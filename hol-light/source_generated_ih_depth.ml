(* Relocate the fresh variables of an actual generated induction
   hypothesis, retaining its exact source closeTelescope expression. *)
open Con_leche;;
open Source_generated_ih;;
open Source_gen_depth_open;;
let SOURCE_CALL_IH_TYPE = new_definition
 `source_callIHType g t tele w f d=
   source_optionBind(source_ihParts g t tele w d)(\q.
    SOME(source_closeTelescope(MAP source_fvarTypeD(FST q))d
      (mkAppN(source_motVar g t)(APPEND(SND q)[mkAppN f(FST q)]))))`;;
let SOURCE_IH_PARTS_SHIFT = prove
 (`!g t tele w d vs indices p. source_ihParts g t tele w d=SOME(vs,indices) /\ p<=d ==>
   source_ihParts g t tele(source_depthShift p w)(SUC d)=
    SOME(MAP(source_depthShift p)vs,MAP(source_depthShift p)indices)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_ihParts g t tele w d=SOME(vs,indices)` THEN
  REWRITE_TAC[SOURCE_IH_PARTS;SOURCE_OPTION_BIND_SOME;EXISTS_PAIR_THM;FST;SND;injectivity "option";PAIR_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `opened:kexpr list`(X_CHOOSE_THEN `leaf:kexpr` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_openPisAtFvars tele w d=SOME(vs,leaf)` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`tele:num`;`w:kexpr`;`d:num`;`vs:kexpr list`;`leaf:kexpr`;`p:num`]SOURCE_GEN_DEPTH_OPEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC[`MAP(source_depthShift p)(vs:kexpr list)`;`source_depthShift p leaf`] THEN
  ASM_REWRITE_TAC[injectivity "option";PAIR_EQ;SOURCE_DEPTH_SHIFT_ARGS;SOURCE_DROP_MAP]);;
let SOURCE_IH_PARTS_ANNOTATIONS = prove
 (`!g t tele w d vs indices p. source_ihParts g t tele w d=SOME(vs,indices) /\ p<=d ==>
   MAP source_fvarTypeD(MAP(source_depthShift p)vs)=MAP(source_depthShift p)(MAP source_fvarTypeD vs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_ihParts g t tele w d=SOME(vs,indices)` THEN
  REWRITE_TAC[SOURCE_IH_PARTS;SOURCE_OPTION_BIND_SOME;EXISTS_PAIR_THM;FST;SND;injectivity "option";PAIR_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `opened:kexpr list`(X_CHOOSE_THEN `leaf:kexpr` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC SOURCE_GEN_DEPTH_ANNOTATIONS THEN
  MAP_EVERY EXISTS_TAC[`tele:num`;`w:kexpr`;`d:num`;`leaf:kexpr`] THEN ASM_MESON_TAC[]);;
let SOURCE_CALL_IH_TYPE_SHIFT = prove
 (`!g t tele w f d ty p. source_callIHType g t tele w f d=SOME ty /\ p<=d /\
   source_fvarRange(source_motVar g t)<=p ==>
   source_callIHType g t tele(source_depthShift p w)(source_depthShift p f)(SUC d)=
    SOME(source_depthShift p ty)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_callIHType g t tele w f d=SOME ty` THEN
  REWRITE_TAC[SOURCE_CALL_IH_TYPE;SOURCE_OPTION_BIND_SOME;EXISTS_PAIR_THM;FST;SND;injectivity "option"] THEN
  DISCH_THEN(X_CHOOSE_THEN `vs:kexpr list`(X_CHOOSE_THEN `indices:kexpr list` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_ihParts g t tele(source_depthShift p w)(SUC d)=
    SOME(MAP(source_depthShift p)vs,MAP(source_depthShift p)indices)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_IH_PARTS_SHIFT THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `MAP source_fvarTypeD(MAP(source_depthShift p)vs)=MAP(source_depthShift p)(MAP source_fvarTypeD vs)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_IH_PARTS_ANNOTATIONS THEN
    MAP_EVERY EXISTS_TAC[`g:source_class_gen`;`t:num`;`tele:num`;`w:kexpr`;`d:num`;`indices:kexpr list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_CALL_IH_TYPE;SOURCE_OPTION_BIND;FST;SND;injectivity "option";PAIR_EQ] THEN
  MAP_EVERY EXISTS_TAC[`MAP(source_depthShift p)(vs:kexpr list)`;`MAP(source_depthShift p)(indices:kexpr list)`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `mkAppN(source_motVar g t)(APPEND(MAP(source_depthShift p)indices)
    [mkAppN(source_depthShift p f)(MAP(source_depthShift p)vs)])=
   source_depthShift p(mkAppN(source_motVar g t)(APPEND indices[mkAppN f vs]))` SUBST1_TAC THENL
   [ASM_SIMP_TAC[SOURCE_DEPTH_SHIFT_APPS;MAP_APPEND;MAP;SOURCE_DEPTH_SHIFT_SELF];
    ASM_SIMP_TAC[SOURCE_GEN_DEPTH_TELESCOPE]]);;
let source_generated_ih_depth_theorems=[
 "SOURCE_IH_PARTS_SHIFT",SOURCE_IH_PARTS_SHIFT;
 "SOURCE_IH_PARTS_ANNOTATIONS",SOURCE_IH_PARTS_ANNOTATIONS;
 "SOURCE_CALL_IH_TYPE_SHIFT",SOURCE_CALL_IH_TYPE_SHIFT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED IH DEPTH VERIFIED] %s\n%!" name)source_generated_ih_depth_theorems;;
