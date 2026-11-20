(* State preservation follows every executed field and constructor, with
   no valuation or typing premise. Semantic cache insertion is separate. *)
open Con_leche;;
open Source_constructor_key_support;;
open Source_nest_frames;;
let SOURCE_NEST_FIELDS_STATE = prove
 (`!n rec P prog base j cur st ks fs body st'.
   P st /\ (!dep e before q. P before /\ rec prog dep 0 e before=INR q ==> P(SND(SND q))) /\
   source_nestFields rec prog base n j cur st=INR(ks,(fs,(body,st'))) ==> P st'`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_FIELDS;injectivity "sum";PAIR_EQ] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `cur:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_NEST_FIELDS;SOURCE_FAIL;distinctness "sum";SOURCE_BIND_SUCCESS;injectivity "sum";PAIR_EQ] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(P:source_nest_state->bool)(SND(SND(x:source_nest_kind#(kexpr#source_nest_state))))` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`rec:source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state))`;
    `P:source_nest_state->bool`;`prog:source_nest_hole list`;`base:num`;`SUC j`;
    `source_inst1(EFVar(base+j)a0)0 a1`;`SND(SND(x:source_nest_kind#(kexpr#source_nest_state)))`;
    `FST(x':source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))`;
    `FST(SND(x':source_nest_kind list#(kexpr list#(kexpr#source_nest_state))))`;
    `FST(SND(SND(x':source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`;
    `SND(SND(SND(x':source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`]) THEN
  ASM_REWRITE_TAC[PAIR] THEN ASM_MESON_TAC[PAIR]);;
let SOURCE_NEST_FRAME_KEYS = prove
 (`!K ctx r env rec prog hi us ds np grp st out.
   source_keysAll K st /\
   (!prog' dep e before q. source_keysAll K before /\ rec prog' dep 0 e before=INR q ==>
     source_keysAll K(SND(SND q))) /\
   source_nestFrame ctx r env rec prog hi us ds np grp st=INR out ==> source_keysAll K out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_FRAME;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`x':(constant_val#num)list`;`K:source_nest_key->bool`;`\p:constant_val#num. T`;
    `ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;
    `\e:kexpr. rec:source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state))`;
    `APPEND(REVERSE(MAP(\p:kname#kexpr. SourceNestHole(SourceNestKey(FST p)us ds)hi)grp))prog`;
    `hi+LENGTH(grp:(kname#kexpr)list)`;`us:klevel list`;`ds:kexpr list`;`MAP FST(grp:(kname#kexpr)list)`;
    `source_mapIdx(\i p:kname#kexpr. EFVar(hi+i)(SND p))grp`;`st:source_nest_state`;
    `x'':(source_nest_kind list#kexpr)list#source_nest_state`]SOURCE_NEST_CTORS_KEY_SUPPORT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC[`cv:constant_val`;`nf:num`;`crest:kexpr`;`ty:kexpr`;`u:klevel`;
      `before:source_nest_state`;`q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))`] THEN STRIP_TAC THEN
    MATCH_MP_TAC SOURCE_NEST_FIELDS_STATE THEN MAP_EVERY EXISTS_TAC
     [`nf:num`;`rec:source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state))`;
      `APPEND(REVERSE(MAP(\p:kname#kexpr. SourceNestHole(SourceNestKey(FST p)us ds)hi)grp))prog`;
      `hi+LENGTH(grp:(kname#kexpr)list)`;`0`;`crest:kexpr`;`before:source_nest_state`;
      `FST(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))`;
      `FST(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))))`;
      `FST(SND(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`] THEN
    ASM_REWRITE_TAC[PAIR] THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;
let source_nested_state_preservation_theorems=[
 "SOURCE_NEST_FIELDS_STATE",SOURCE_NEST_FIELDS_STATE;
 "SOURCE_NEST_FRAME_KEYS",SOURCE_NEST_FRAME_KEYS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NESTED STATE PRESERVATION VERIFIED] %s\n%!" name)source_nested_state_preservation_theorems;;
