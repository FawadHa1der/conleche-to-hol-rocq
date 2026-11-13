(* Recover supported field lists from the exact normalized constructor
   record, then reflect its graded telescope into the retained old model. *)
open Con_leche;;
open Source_resolution_formers;;
let SOURCE_STRIP_PIS_RESOLVES = prove
 (`!n e support fs body. source_constsResolve support e /\ source_stripPis n e=SOME(fs,body) ==>
   ALL(source_constsResolve support)fs /\ source_constsResolve support body`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_STRIP_PIS;injectivity "option";PAIR_EQ] THEN MESON_TAC[ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_STRIP_PIS;distinctness "option";SOURCE_CONSTS_RESOLVE;SOURCE_OPTION_MAP_SOME] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC(X_CHOOSE_THEN `q:kexpr list#kexpr` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ALL(source_constsResolve support)(FST(q:kexpr list#kexpr)) /\ source_constsResolve support(SND q)`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[PAIR];ASM_MESON_TAC[ALL;PAIR_EQ;FST;SND]]);;
let SOURCE_READ_CTOR_FIELDS_RESOLVES = prove
 (`!support d n e. source_constsResolve support e ==> ALL(source_constsResolve support)(source_readCtorFields d n e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_READ_CTOR_FIELDS;SOURCE_READ_CTOR_PARTS] THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `parts:kexpr list#kexpr` ASSUME_TAC)(ISPEC `source_stripPis n(source_readAt d e)`(cases "option")) THEN
  ASM_REWRITE_TAC[FST;ALL] THEN ASM_MESON_TAC[SOURCE_RESOLVE_READ_AT;SOURCE_STRIP_PIS_RESOLVES;PAIR]);;
let SOURCE_CTOR_RECORD_PRIOR_FIELDS = prove
 (`!S cval env next out phi rho hi us ds names holes c q.
   source_retainedNames cval env next out /\ env_tables out=env_tables env /\ source_constsResolve env(SND(q:source_nest_kind list#kexpr)) /\
   source_ctorRecordSemantic S next out phi rho hi us ds names holes c q ==>
   source_gradedTy S cval env phi rho(source_readAt hi(SND q)) /\
   source_goodFields S cval env phi rho(source_readCtorFields hi(SND(c:constant_val#num))(SND q)) /\
   (!xs. source_spineFit S next out phi rho(source_readCtorFields hi(SND c)(SND q))xs <=>
     source_spineFit S cval env phi rho(source_readCtorFields hi(SND c)(SND q))xs) /\
   (!w. source_fieldTower S next out phi rho w(source_readCtorFields hi(SND c)(SND q))=
     source_fieldTower S cval env phi rho w(source_readCtorFields hi(SND c)(SND q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_constsResolve env(source_readAt hi(SND(q:source_nest_kind list#kexpr))) /\
   ALL(source_constsResolve env)(source_readCtorFields hi(SND(c:constant_val#num))(SND(q:source_nest_kind list#kexpr)))`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_RESOLVE_READ_AT;SOURCE_READ_CTOR_FIELDS_RESOLVES];ALL_TAC] THEN
  SUBGOAL_THEN `source_gradedTy S next out phi rho(source_readAt hi(SND(q:source_nest_kind list#kexpr))) /\
   source_goodFields S next out phi rho(source_readCtorFields hi(SND(c:constant_val#num))(SND(q:source_nest_kind list#kexpr)))`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CTOR_SEMANTIC_FIELDS];ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `source_gradedTy S next out phi rho(source_readAt hi(SND(q:source_nest_kind list#kexpr)))` THEN
    REWRITE_TAC[SOURCE_GRADEDTY] THEN ASM_MESON_TAC[SOURCE_RESOLVED_GRADE;SOURCE_RESOLVED_INTERP];
    ASM_MESON_TAC[SOURCE_RESOLVED_GOOD_FIELDS];
    ASM_MESON_TAC[SOURCE_RESOLVED_SPINE_FIT];
    ASM_MESON_TAC[SOURCE_RESOLVED_FIELD_TOWER]]);;
let SOURCE_ACCEPTED_FORMERS_PRIOR_FIELDS = prove
 (`!S cval env r p isRec out cvs p1 ctx iws fields results phi rho hi us ds names holes c q.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_constsResolve env(SND(q:source_nest_kind list#kexpr)) /\
   source_ctorRecordSemantic S(source_acceptedFormerReadings S cval env ctx iws fields results cvs)out phi rho hi us ds names holes c q ==>
   source_goodFields S cval env phi rho(source_readCtorFields hi(SND(c:constant_val#num))(SND q)) /\
   (!w. source_fieldTower S(source_acceptedFormerReadings S cval env ctx iws fields results cvs)out phi rho w
       (source_readCtorFields hi(SND c)(SND q))=
     source_fieldTower S cval env phi rho w(source_readCtorFields hi(SND c)(SND q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_retainedNames cval env(source_acceptedFormerReadings S cval env ctx iws fields results cvs)out /\
   env_tables out=env_tables env` STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_RETAINED];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_CTOR_RECORD_PRIOR_FIELDS]);;
let source_resolution_record_theorems=[
 "SOURCE_STRIP_PIS_RESOLVES",SOURCE_STRIP_PIS_RESOLVES;
 "SOURCE_READ_CTOR_FIELDS_RESOLVES",SOURCE_READ_CTOR_FIELDS_RESOLVES;
 "SOURCE_CTOR_RECORD_PRIOR_FIELDS",SOURCE_CTOR_RECORD_PRIOR_FIELDS;
 "SOURCE_ACCEPTED_FORMERS_PRIOR_FIELDS",SOURCE_ACCEPTED_FORMERS_PRIOR_FIELDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION RECORD VERIFIED] %s\n%!" name)source_resolution_record_theorems;;
