(* The executed constructor list preserves an accepted-key invariant and
   accumulates each row property from its own checked sequential field run. *)
open Con_leche;;
open Source_constructor_checked_step;;
let SOURCE_KEYS_ALL = new_definition
 `source_keysAll K st <=> ALL K(source_stateKeys st)`;;
let SOURCE_KEYS_ALL_RECORD = prove
 (`!K st entry. source_keysAll K st ==>
   source_keysAll K(SourceNestState(source_stateKeys st)(source_stateActive st)
    (APPEND(source_stateCtorNfs st)[entry]))`,
  REWRITE_TAC[SOURCE_KEYS_ALL;SOURCE_STATEKEYS]);;
let SOURCE_NEST_CTORS_KEY_SUPPORT = prove
 (`!cs K C ctx r env rec prog hi us ds names holes st out.
   source_keysAll K st /\
   (!cv nf crest ty u before q. MEM(cv,nf)cs /\ source_keysAll K before /\
    source_nameNodup(cv_lparams cv) /\
    source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
    source_call_infer r env hi crest=INR ty /\ source_ensureSort r env hi ty=INR u /\
    source_nestFields(rec crest)prog hi nf 0 crest before=INR q /\
    source_nestResHead(FST(SND(SND q))) /\
    ALL(\a. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)hi a)(getAppArgs(FST(SND(SND q)))) /\
    (!i. i<nf /\ ~source_kindOrdinary(source_getDefault(FST q)i SourceOrdinary) ==>
      ~source_structUsedLater(source_closeTelescope(FST(SND q))hi(FST(SND(SND q))))0 i) ==>
    source_keysAll K(SND(SND(SND q))) /\ C(cv,nf)) /\
   source_nestCtors ctx r env rec prog hi us ds names holes cs st=INR out ==>
   source_keysAll K(SND out) /\ ALL C cs`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_CTORS;ALL;injectivity "sum"] THEN MESON_TAC[SND];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;
    `rec:kexpr->source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state))`;
    `prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;
    `FST(h:constant_val#num)`;`SND(h:constant_val#num)`;`t:(constant_val#num)list`;`st:source_nest_state`;
    `out:(source_nest_kind list#kexpr)list#source_nest_state`]SOURCE_NEST_CTORS_CHECKED_STEP) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `crest:kexpr`(X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `u:klevel`
    (X_CHOOSE_THEN `q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))`
     (X_CHOOSE_THEN `rest:(source_nest_kind list#kexpr)list#source_nest_state` STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN `source_keysAll K(SND(SND(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))) /\ C(h:constant_val#num)` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL[`FST(h:constant_val#num)`;`SND(h:constant_val#num)`;
     `crest:kexpr`;`ty:kexpr`;`u:klevel`;`st:source_nest_state`;
     `q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))`]) THEN
    ASM_REWRITE_TAC[MEM;PAIR];ALL_TAC] THEN
  ABBREV_TAC `next=SourceNestState(source_stateKeys(SND(SND(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))))
    (source_stateActive(SND(SND(SND q))))(APPEND(source_stateCtorNfs(SND(SND(SND q))))
      [source_nestCtorNf ctx prog hi us ds(FST(h:constant_val#num))(FST(SND q))(FST(SND(SND q)))])` THEN
  SUBGOAL_THEN `source_keysAll K next` ASSUME_TAC THENL
   [EXPAND_TAC "next" THEN MATCH_MP_TAC SOURCE_KEYS_ALL_RECORD THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`K:source_nest_key->bool`;`C:(constant_val#num)->bool`;
    `ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;
    `rec:kexpr->source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state))`;
    `prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;
    `next:source_nest_state`;`rest:(source_nest_kind list#kexpr)list#source_nest_state`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC[`cv:constant_val`;`nf:num`;`crest':kexpr`;`ty':kexpr`;
     `u':klevel`;`before:source_nest_state`;`q':source_nest_kind list#(kexpr list#(kexpr#source_nest_state))`] THEN
    STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL[`cv:constant_val`;`nf:num`;`crest':kexpr`;`ty':kexpr`;
      `u':klevel`;`before:source_nest_state`;`q':source_nest_kind list#(kexpr list#(kexpr#source_nest_state))`]) THEN
    ASM_REWRITE_TAC[MEM];
    ASM_REWRITE_TAC[ALL;SND] THEN MESON_TAC[]]);;
let source_constructor_key_support_theorems=[
 "SOURCE_KEYS_ALL_RECORD",SOURCE_KEYS_ALL_RECORD;
 "SOURCE_NEST_CTORS_KEY_SUPPORT",SOURCE_NEST_CTORS_KEY_SUPPORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONSTRUCTOR KEY SUPPORT VERIFIED] %s\n%!" name)source_constructor_key_support_theorems;;
