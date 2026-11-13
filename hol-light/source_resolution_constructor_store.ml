(* Actual constructor validation provides all stored signature support.
   Installing constructors only enlarges the set of present names. *)
open Con_leche;;
open Source_normal_field_bounds;;
let SOURCE_NAMES_GROW_PRESENT = prove
 (`!env out. source_namesGrow env out <=> source_presentGrowth env out`,
  REWRITE_TAC[SOURCE_NAMES_GROW;SOURCE_PRESENT_GROWTH;SOURCE_RESOLVED]);;
let SOURCE_INFO_CTOR_RESOLVED = prove
 (`!support cv np nf. source_infoResolved support(CICtor cv np nf) <=> source_constsResolve support(cv_type cv)`,
  REWRITE_TAC[SOURCE_INFO_RESOLVED;toConstantVal;const_value;distinctness "option";distinctness "constant_info"]);;
let SOURCE_SUM_CTORS_STORED_RESOLVED = prove
 (`!cs support env np. source_storedResolved support env /\ ALL(\c. source_constsResolve support(cv_type(FST c)))cs ==>
   source_storedResolved support(source_consSumCtors np cs env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CONS_SUM_CTORS;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_STORED_RESOLVED_CONS THEN
  ASM_REWRITE_TAC[SOURCE_INFO_CTOR_RESOLVED]);;
let SOURCE_BLOCK_CTORS_STORED_RESOLVED = prove
 (`!css support env np. source_storedResolved support env /\ ALL(ALL(\c. source_constsResolve support(cv_type(FST c))))css ==>
   source_storedResolved support(source_consBlockCtors np css env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CONS_BLOCK_CTORS;ALL] THEN ASM_MESON_TAC[SOURCE_SUM_CTORS_STORED_RESOLVED]);;
let SOURCE_CHECKED_CTOR_TYPES_RESOLVED = prove
 (`!members r env0 env p q. source_checkBlockCtors r env0 env p members=INR q ==>
   ALL(ALL(\c. source_constsResolve env(cv_type(FST c))))(FST q)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`members:(source_member_shape#constant_val)list`;`r:source_calls`;`env0:kenv`;`env:kenv`;`p:source_block_shape`;
    `q:((constant_val#num)list)list#((klevel list)list)list`]SOURCE_BLOCK_CTORS_VALIDATED) THEN
  ASM_REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[SOURCE_CHECK_CONSTANT_RUN]);;
let SOURCE_ACCEPTED_CTORS_STORED_RESOLVED = prove
 (`!r env0 env p members q np. source_storedResolved env env /\ source_checkBlockCtors r env0 env p members=INR q ==>
   source_storedResolved(source_consBlockCtors np(FST q)env)(source_consBlockCtors np(FST q)env)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_STORED_RESOLVED_GROW THEN EXISTS_TAC `env:kenv` THEN
  REWRITE_TAC[SOURCE_NAMES_GROW_PRESENT;SOURCE_BLOCK_CTORS_PRESENT] THEN
  MATCH_MP_TAC SOURCE_BLOCK_CTORS_STORED_RESOLVED THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CHECKED_CTOR_TYPES_RESOLVED]);;
let source_resolution_constructor_store_theorems=[
 "SOURCE_NAMES_GROW_PRESENT",SOURCE_NAMES_GROW_PRESENT;
 "SOURCE_INFO_CTOR_RESOLVED",SOURCE_INFO_CTOR_RESOLVED;
 "SOURCE_SUM_CTORS_STORED_RESOLVED",SOURCE_SUM_CTORS_STORED_RESOLVED;
 "SOURCE_BLOCK_CTORS_STORED_RESOLVED",SOURCE_BLOCK_CTORS_STORED_RESOLVED;
 "SOURCE_CHECKED_CTOR_TYPES_RESOLVED",SOURCE_CHECKED_CTOR_TYPES_RESOLVED;
 "SOURCE_ACCEPTED_CTORS_STORED_RESOLVED",SOURCE_ACCEPTED_CTORS_STORED_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION CONSTRUCTOR STORE VERIFIED] %s\n%!" name)source_resolution_constructor_store_theorems;;
