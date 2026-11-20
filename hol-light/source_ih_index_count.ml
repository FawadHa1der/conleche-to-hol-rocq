(* Opening the generated recursive field consumes exactly its classified
   Pi telescope, so ihParts keeps the checked leaf's index count. *)
open Con_leche;;
open Source_variable_telescope;;
open Source_telescope_return_shape;;
open Source_class_generate;;
let SOURCE_OPEN_PIS_PI_COUNT = prove
 (`!k e d xs body. source_openPisAtFvars k e d=SOME(xs,body) ==>
   LENGTH(FST(source_piBinders e))=k+LENGTH(FST(source_piBinders body))`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;injectivity "option";PAIR_EQ;ADD_CLAUSES] THEN MESON_TAC[];
    POP_ASSUM(LABEL_TAC "count_IH")] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_OPEN_PIS_SUC_RUN] THEN STRIP_TAC THEN
  REMOVE_THEN "count_IH"(MP_TAC o SPECL[`source_inst1(EFVar d A)0 B`;`SUC d`;`more:kexpr list`;`body:kexpr`]) THEN
  ASM_REWRITE_TAC[SOURCE_INST1_VARIABLE_PI_COUNT;SOURCE_PI_BINDERS;FST;LENGTH;ADD_CLAUSES;SUC_INJ]);;
let SOURCE_NAMED_PI_COUNT_ZERO = prove
 (`!e n us. getAppFn e=EConst n us ==> LENGTH(FST(source_piBinders e))=0`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[getAppFn;SOURCE_PI_BINDERS;FST;LENGTH;distinctness "kexpr"]);;
let SOURCE_ZERO_PI_RESULT = prove
 (`!e. LENGTH(FST(source_piBinders e))=0 ==> source_piResult e=e`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_PI_BINDERS;FST;LENGTH;NOT_SUC;SOURCE_PI_RESULT]);;
let SOURCE_OPENED_STRIPPED_ARGUMENT_COUNT = prove
 (`!k e ds leaf n us d xs body.
   source_stripPis k e=SOME(ds,leaf) /\ getAppFn leaf=EConst n us /\
   source_openPisAtFvars k e d=SOME(xs,body) ==>
   LENGTH(getAppArgs body)=LENGTH(getAppArgs leaf)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(FST(source_piBinders leaf))=0` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NAMED_PI_COUNT_ZERO THEN MAP_EVERY EXISTS_TAC[`n:kname`;`us:klevel list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(FST(source_piBinders body))=0` ASSUME_TAC THENL
   [MP_TAC(SPECL[`k:num`;`e:kexpr`;`ds:kexpr list`;`leaf:kexpr`]SOURCE_STRIP_PIS_COUNT) THEN
    MP_TAC(SPECL[`k:num`;`e:kexpr`;`d:num`;`xs:kexpr list`;`body:kexpr`]SOURCE_OPEN_PIS_PI_COUNT) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[EQ_ADD_LCANCEL];ALL_TAC] THEN
  SUBGOAL_THEN `source_piResult body=body /\ source_piResult leaf=leaf` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ZERO_PI_RESULT];ALL_TAC] THEN
  MP_TAC(SPECL[`k:num`;`e:kexpr`;`d:num`;`xs:kexpr list`;`body:kexpr`]SOURCE_OPEN_PIS_RETURN_ARITY) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `e=source_mkPis ds leaf` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_STRIP_PIS_REBUILD];ASM_REWRITE_TAC[SOURCE_PI_RESULT_MK_PIS]]);;
let SOURCE_IH_PARTS_INDEX_COUNT = prove
 (`!g t k e ds leaf n us d vs indices ni.
   source_stripPis k e=SOME(ds,leaf) /\ getAppFn leaf=EConst n us /\
   source_ihParts g t k e d=SOME(vs,indices) /\
   LENGTH(source_drop(source_majorNumParams(source_getDefault(source_genClasses g)t source_defaultMajor))(getAppArgs leaf))=ni ==>
   LENGTH indices=ni`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_IH_PARTS;SOURCE_OPTION_BIND_SOME;injectivity "option";PAIR_EQ;EXISTS_PAIR_THM;FST;SND] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(getAppArgs(p2:kexpr))=LENGTH(getAppArgs leaf)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_OPENED_STRIPPED_ARGUMENT_COUNT THEN
    MAP_EVERY EXISTS_TAC[`k:num`;`e:kexpr`;`ds:kexpr list`;`n:kname`;`us:klevel list`;`d:num`;`p1:kexpr list`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_DROP_LENGTH]);;
let source_ih_index_count_theorems=[
 "SOURCE_OPEN_PIS_PI_COUNT",SOURCE_OPEN_PIS_PI_COUNT;
 "SOURCE_NAMED_PI_COUNT_ZERO",SOURCE_NAMED_PI_COUNT_ZERO;
 "SOURCE_ZERO_PI_RESULT",SOURCE_ZERO_PI_RESULT;
 "SOURCE_OPENED_STRIPPED_ARGUMENT_COUNT",SOURCE_OPENED_STRIPPED_ARGUMENT_COUNT;
 "SOURCE_IH_PARTS_INDEX_COUNT",SOURCE_IH_PARTS_INDEX_COUNT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE IH INDEX COUNT VERIFIED] %s\n%!" name)source_ih_index_count_theorems;;
