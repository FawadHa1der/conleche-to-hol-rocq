(* Successful mutual constructor lookup recovers every former declaration,
   including the seed name. This is true even for empty constructor lists. *)
open Con_leche;;
open Source_container_ctor_origins;;
open Source_stored_group_selection;;
let SOURCE_NEST_CONTAINER_FORMER_LOOKUP = prove
 (`!ctx name actual cs. source_nestContainer ctx name=SOME(actual,cs) ==>
   ?cv caps. source_ctxFind ctx name=SOME(CIIndAll cv caps)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CONTAINER] THEN
  REPEAT(source_identity_match_case_tac THEN ASM_REWRITE_TAC[distinctness "option";LET_DEF;LET_END_DEF]) THEN
  ASM_MESON_TAC[]);;
let SOURCE_NEST_GROUP_FORMER_LOOKUP = prove
 (`!names ctx np cs name. source_nestGroupCtors ctx np names=INR cs /\ MEM name names ==>
   ?cv caps. source_ctxFind ctx name=SOME(CIIndAll cv caps)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[MEM];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_GROUP_CTORS;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;injectivity "sum"] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `name:kname=h \/ MEM name t` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MEM];
    MATCH_MP_TAC SOURCE_NEST_CONTAINER_FORMER_LOOKUP THEN
    MAP_EVERY EXISTS_TAC[`FST(x:num#(constant_val#num)list)`;`SND(x:num#(constant_val#num)list)`] THEN
    ASM_REWRITE_TAC[PAIR];
    FIRST_X_ASSUM(MP_TAC o SPECL[`ctx:source_nest_ctx`;`np:num`;`x'':(constant_val#num)list`;`name:kname`]) THEN
    ASM_REWRITE_TAC[]]);;
let SOURCE_NEST_GROWN_SEED_LOOKUP = prove
 (`!ctx hi us ds n ty grp np cs.
   source_nestGrowGroup ctx hi us ds(source_nestFrameMates ctx n)[(n,ty)]=INR grp /\
   source_nestGroupCtors ctx np(MAP FST grp)=INR cs ==>
   ?cv caps. source_ctxFind ctx n=SOME(CIIndAll cv caps)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_NEST_GROUP_FORMER_LOOKUP THEN
  MAP_EVERY EXISTS_TAC[`MAP FST(grp:(kname#kexpr)list)`;`np:num`;`cs:(constant_val#num)list`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`source_nestFrameMates ctx n`;`ctx:source_nest_ctx`;`hi:num`;`us:klevel list`;`ds:kexpr list`;
    `[(n:kname,ty:kexpr)]`;`grp:(kname#kexpr)list`]SOURCE_NEST_GROW_GROUP_NAMES) THEN
  ASM_REWRITE_TAC[MAP;FST;APPEND] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[MEM]);;
let source_group_former_lookup_theorems=[
 "SOURCE_NEST_CONTAINER_FORMER_LOOKUP",SOURCE_NEST_CONTAINER_FORMER_LOOKUP;
 "SOURCE_NEST_GROUP_FORMER_LOOKUP",SOURCE_NEST_GROUP_FORMER_LOOKUP;
 "SOURCE_NEST_GROWN_SEED_LOOKUP",SOURCE_NEST_GROWN_SEED_LOOKUP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GROUP FORMER LOOKUP VERIFIED] %s\n%!" name)source_group_former_lookup_theorems;;
