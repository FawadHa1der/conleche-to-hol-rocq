(* Exact first-match rule selection exposes the source prefix slot and
   identifies the corresponding constructor from unique generated names. *)
open Con_leche;;
open Source_class_generate;;
open Source_ctor_entry_unique;;
open Source_recorded_row_exact;;
let SOURCE_NTH_ZIP_IFF = prove
 (`!xs:A list. !ys:B list. !j x y.
   source_nthOption(source_zip xs ys)j=SOME(x,y) <=>
   source_nthOption xs j=SOME x /\ source_nthOption ys j=SOME y`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ZIP;SOURCE_NTH_OPTION;LENGTH;LT;distinctness "option"];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ys:B list`(cases "list")) THENL
   [REWRITE_TAC[SOURCE_ZIP;SOURCE_NTH_OPTION;LENGTH;LT;distinctness "option"];ALL_TAC] THEN
  STRUCT_CASES_TAC(SPEC `j:num` num_CASES) THEN
  ASM_REWRITE_TAC[SOURCE_ZIP;SOURCE_NTH_OPTION_CONS;injectivity "option";PAIR_EQ]);;
let SOURCE_ENUMERATED_MEMBER = prove
 (`!xs:A list. !i x def. MEM(i,x)(source_zip(list_of_seq(\j:num. j)(LENGTH xs))xs) ==>
   i<LENGTH xs /\ source_getDefault xs i def=x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MEM_EXISTS_EL] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_nthOption(source_zip(list_of_seq(\j:num. j)(LENGTH(xs:A list)))xs)j=SOME(i,x)` MP_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_NTH_ZIP_IFF;SOURCE_NTH_OPTION_RUN;LENGTH_LIST_OF_SEQ] THEN STRIP_TAC THEN
  SUBGOAL_THEN `j:num=i` SUBST_ALL_TAC THENL [ASM_MESON_TAC[EL_LIST_OF_SEQ];ASM_REWRITE_TAC[SOURCE_GET_DEFAULT]]);;
let SOURCE_SELECTED_MINOR_SLOT = prove
 (`!g c x found.
   source_find(\p. match SND p with SourceMinor c' ctor ihs -> c'=c /\ ctor=cv_name(source_ctorVal x) | _ -> F)
    (source_zip(list_of_seq(\i. i)(LENGTH(source_genSlots g)))(source_genSlots g))=SOME found ==>
   FST found<LENGTH(source_genSlots g) /\
   ?ihs. SND found=SourceMinor c(cv_name(source_ctorVal x))ihs /\
    source_getDefault(source_genSlots g)(FST found)source_defaultSlot=SourceMinor c(cv_name(source_ctorVal x))ihs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL[`source_zip(list_of_seq(\i:num. i)(LENGTH(source_genSlots g)))(source_genSlots g)`;
   `\p:num#source_class_slot. match SND p with SourceMinor c' ctor ihs -> c'=c /\ ctor=cv_name(source_ctorVal x) | _ -> F`;
   `found:num#source_class_slot`]SOURCE_FIND_SOME) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `FST(found:num#source_class_slot)<LENGTH(source_genSlots g) /\
    source_getDefault(source_genSlots g)(FST found)source_defaultSlot=SND found` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ENUMERATED_MEMBER THEN ASM_REWRITE_TAC[PAIR];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `match SND(found:num#source_class_slot) with SourceMinor c' ctor ihs -> c'=c /\ ctor=cv_name(source_ctorVal x) | _ -> F` THEN
  STRUCT_CASES_TAC(ISPEC `SND(found:num#source_class_slot)`(cases "source_class_slot")) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let SOURCE_GENERATED_CTOR_FIND = prove
 (`!g c x. source_nameNodup(MAP(\x. cv_name(source_ctorVal x))(source_getDefault(source_genCtors g)c [])) /\
   MEM x(source_getDefault(source_genCtors g)c []) ==>
   source_find(\y. cv_name(source_ctorVal y)=cv_name(source_ctorVal x))(source_getDefault(source_genCtors g)c [])=SOME x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_FIND_UNIQUE_MEMBER THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:source_class_ctor` THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_NODUP_KEY_INJECTIVE THEN
  MAP_EVERY EXISTS_TAC[`source_getDefault(source_genCtors g)c []`;`\z:source_class_ctor. cv_name(source_ctorVal z)`] THEN
  ASM_REWRITE_TAC[]);;
let source_minor_selection_theorems=[
 "SOURCE_NTH_ZIP_IFF",SOURCE_NTH_ZIP_IFF;
 "SOURCE_ENUMERATED_MEMBER",SOURCE_ENUMERATED_MEMBER;
 "SOURCE_SELECTED_MINOR_SLOT",SOURCE_SELECTED_MINOR_SLOT;
 "SOURCE_GENERATED_CTOR_FIND",SOURCE_GENERATED_CTOR_FIND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE MINOR SELECTION VERIFIED] %s\n%!" name)source_minor_selection_theorems;;
