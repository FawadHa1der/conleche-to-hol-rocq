(* The computed restoration frame grows by exactly the interpreted named
   image of each actual stack entry, retaining all earlier values. *)
open Con_leche;;
open Source_partial_reading;;
open Source_hole_readback;;
let SOURCE_READBACK_FRAME_PUSH = prove
 (`!S cval env phi f g d dt target.
   (!i. i<d ==> g i=f i) ==>
   source_readbackFrame S cval env phi g(SUC d)dt target=
    vpush(interp S cval env(source_readAt dt(source_partialImage g d))phi target)
     (source_readbackFrame S cval env phi f d dt target)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `list_of_seq(\i. interp S cval env(source_readAt dt(source_partialImage g i))phi target)d=
    list_of_seq(\i. interp S cval env(source_readAt dt(source_partialImage f i))phi target)d` ASSUME_TAC THENL
   [REWRITE_TAC[LIST_EQ;LENGTH_LIST_OF_SEQ] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[EL_LIST_OF_SEQ;SOURCE_PARTIAL_IMAGE];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_READBACK_FRAME;list_of_seq;SOURCE_CONS_VALUES_APPEND;SOURCE_CONS_VALUES]);;
let SOURCE_NEST_READBACK_FRAME_CONS = prove
 (`!S cval env phi ctx prog h dt target.
   source_readbackFrame S cval env phi(source_nestHoleImg ctx(CONS h prog))
    (source_hiAt ctx(LENGTH(CONS h prog)))dt target=
   vpush(interp S cval env(source_readAt dt
    (mkAppN(EConst(source_keyName(source_holeKey h))(source_keyLevels(source_holeKey h)))
     (MAP(source_replaceFVars(source_nestHoleImg ctx prog))(source_keyArgs(source_holeKey h)))))phi target)
    (source_readbackFrame S cval env phi(source_nestHoleImg ctx prog)(source_hiAt ctx(LENGTH prog))dt target)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `source_nestHoleImg ctx prog`;`source_nestHoleImg ctx(CONS h prog)`;
    `source_hiAt ctx(LENGTH(prog:source_nest_hole list))`;`dt:num`;`target:num->V`]SOURCE_READBACK_FRAME_PUSH) THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[SOURCE_NEST_HOLE_IMG] THEN
    SUBGOAL_THEN `~(i=source_hiAt ctx(LENGTH(prog:source_nest_hole list)))` ASSUME_TAC THENL
     [ASM_MESON_TAC[LT_REFL];ASM_REWRITE_TAC[]];
    REWRITE_TAC[SOURCE_PARTIAL_IMAGE;SOURCE_NEST_HOLE_IMG;LENGTH;SOURCE_HI_AT;ADD_CLAUSES]]);;
let source_readback_frame_stack_theorems=[
 "SOURCE_READBACK_FRAME_PUSH",SOURCE_READBACK_FRAME_PUSH;
 "SOURCE_NEST_READBACK_FRAME_CONS",SOURCE_NEST_READBACK_FRAME_CONS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE READBACK FRAME STACK VERIFIED] %s\n%!" name)source_readback_frame_stack_theorems;;
