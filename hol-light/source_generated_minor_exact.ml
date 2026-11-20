(* The executable generator's first-match minor lookup agrees with the
   unique minor slot checked during actual constructor classification. *)
open Con_leche;;
open Source_class_minor_entry;;
open Source_generated_minor_values;;
let SOURCE_CLASS_MINOR_SLOT_UNIQUE = prove
 (`!rd c ctor s ihs i meta.
   source_classMinorSlot rd c ctor=INR(s,ihs) /\
   source_nthOption(source_readSlots rd)i=SOME(SourceMinor c ctor meta) ==>
   i=s /\ meta=ihs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_filterMap(\i. match source_nthOption(source_readSlots rd)i with
    SOME(SourceMinor c' ctor' ihs') -> if c'=c /\ ctor'=ctor then SOME(i,ihs') else NONE | _ -> NONE)
    (list_of_seq I(LENGTH(source_readSlots rd)))=[(s,ihs)]` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_SINGLETON_RESULT THEN ASM_REWRITE_TAC[GSYM SOURCE_CLASS_MINOR_SLOT];ALL_TAC] THEN
  SUBGOAL_THEN `MEM(i,meta)(source_filterMap(\i. match source_nthOption(source_readSlots rd)i with
    SOME(SourceMinor c' ctor' ihs') -> if c'=c /\ ctor'=ctor then SOME(i,ihs') else NONE | _ -> NONE)
    (list_of_seq I(LENGTH(source_readSlots rd))))` MP_TAC THENL
   [REWRITE_TAC[SOURCE_FILTER_MAP_MEMBER] THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SOURCE_SEQ_MEMBER] THEN EXISTS_TAC `i:num` THEN REWRITE_TAC[I_THM] THEN
    ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN];
    ASM_REWRITE_TAC[MEM;PAIR_EQ] THEN MESON_TAC[]]);;
let SOURCE_MINOR_MATCH_ENTRY = prove
 (`!slots i c ctor. i<LENGTH slots ==>
   ((match source_getDefault slots i source_defaultSlot with
      SourceMinor c' ctor' ihs -> c'=c /\ ctor'=ctor | _ -> F) <=>
    ?meta. source_nthOption slots i=SOME(SourceMinor c ctor meta))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[SOURCE_GET_DEFAULT;SOURCE_NTH_OPTION_RUN] THEN
  STRUCT_CASES_TAC(ISPEC `EL i(slots:source_class_slot list)`(cases "source_class_slot")) THEN
  REWRITE_TAC[distinctness "source_class_slot";injectivity "source_class_slot"] THEN MESON_TAC[]);;
let SOURCE_GENERATED_MINOR_EXACT = prove
 (`!g rd c j s ihs. source_genSlots g=source_readSlots rd /\
   source_classMinorSlot rd(source_callClass rd c)(cv_name(source_ctorVal(source_callCtor g rd c j)))=INR(s,ihs) ==>
   source_generatedMinorFind g rd c j=SOME s /\ source_generatedMinorSlot g rd c j=s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nthOption(source_genSlots g)s=
    SOME(SourceMinor(source_callClass rd c)(cv_name(source_ctorVal(source_callCtor g rd c j)))ihs)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLASS_MINOR_SLOT_ENTRY];ALL_TAC] THEN
  SUBGOAL_THEN `s<LENGTH(source_genSlots g)` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_generatedMinorFind g rd c j=SOME s` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_GENERATED_MINOR_FIND] THEN MATCH_MP_TAC SOURCE_FIND_UNIQUE_MEMBER THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SOURCE_SEQ_MEMBER] THEN EXISTS_TAC `s:num` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[SOURCE_MINOR_MATCH_ENTRY] THEN EXISTS_TAC `ihs:(num#num)list` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `i:num` THEN REWRITE_TAC[SOURCE_SEQ_MEMBER] THEN STRIP_TAC THEN
      SUBGOAL_THEN `i<LENGTH(source_genSlots g)` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
      SUBGOAL_THEN `?meta. source_nthOption(source_genSlots g)i=
       SOME(SourceMinor(source_callClass rd c)(cv_name(source_ctorVal(source_callCtor g rd c j)))meta)` STRIP_ASSUME_TAC THENL
       [MP_TAC(SPECL[`source_genSlots g`;`i:num`;`source_callClass rd c`;`cv_name(source_ctorVal(source_callCtor g rd c j))`]SOURCE_MINOR_MATCH_ENTRY) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
      MP_TAC(SPECL[`rd:source_class_read`;`source_callClass rd c`;`cv_name(source_ctorVal(source_callCtor g rd c j))`;`s:num`;`ihs:(num#num)list`;`i:num`;`meta:(num#num)list`]SOURCE_CLASS_MINOR_SLOT_UNIQUE) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]];
    ASM_REWRITE_TAC[SOURCE_GENERATED_MINOR_SLOT]]);;
let SOURCE_CLASS_CTOR_MINOR_RUN = prove
 (`!r env p tys rd ms c ca out. source_classCtorOf r env p tys rd ms c ca=INR out ==>
   ?s ihs. source_classMinorSlot rd c(cv_name(FST ca))=INR(s,ihs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_CTOR_OF;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;
    SOURCE_UNWRAP_RUN;injectivity "sum"] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[PAIR]);;
let source_generated_minor_exact_theorems=[
 "SOURCE_CLASS_MINOR_SLOT_UNIQUE",SOURCE_CLASS_MINOR_SLOT_UNIQUE;
 "SOURCE_MINOR_MATCH_ENTRY",SOURCE_MINOR_MATCH_ENTRY;
 "SOURCE_GENERATED_MINOR_EXACT",SOURCE_GENERATED_MINOR_EXACT;
 "SOURCE_CLASS_CTOR_MINOR_RUN",SOURCE_CLASS_CTOR_MINOR_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED MINOR EXACT VERIFIED] %s\n%!" name)source_generated_minor_exact_theorems;;
