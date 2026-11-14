(* The complete constructor list retains closed normalized records. The
   recursive callback property is the smaller-fuel induction hypothesis. *)
open Con_leche;;
open Source_range_record_state;;
open Source_crest_image_frames;;
let SOURCE_NEST_CTORS_RANGE_STATE = prove
 (`!cs ctx r env fuel prog hi us ds names holes st out.
   source_whnfFrames r env /\ source_nestStackRange ctx prog /\ hi=source_hiAt ctx(LENGTH prog) /\
   ALL(\e. source_fvarRange e<=source_ctxNumParams ctx)(source_ctxParams ctx) /\ source_nfsRange(source_ctxNumParams ctx) st /\
   (!ca crest. MEM ca cs /\ source_nestCrest names us ds holes
      (source_instantiateLevels(cv_lparams(FST ca))us(cv_type(FST ca)))=SOME crest ==> source_frame hi crest) /\
   (!crest dep e before q. source_frame dep e /\ source_nfsRange(source_ctxNumParams ctx) before /\
     source_nestPos r env ctx(fuel crest)prog dep 0 e before=INR q ==> source_nfsRange(source_ctxNumParams ctx)(SND(SND q))) /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds names holes cs st=INR out ==>
   source_nfsRange(source_ctxNumParams ctx)(SND out)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_CTORS;injectivity "sum"] THEN MESON_TAC[SND];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (let th=ASSUME `hi=source_hiAt ctx(LENGTH(prog:source_nest_hole list))` in
   RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`\crest. source_nestPos r env ctx((fuel:kexpr->num)crest)`;
    `prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;
    `FST(h:constant_val#num)`;`SND(h:constant_val#num)`;`t:(constant_val#num)list`;`st:source_nest_state`;
    `out:(source_nest_kind list#kexpr)list#source_nest_state`]SOURCE_NEST_CTORS_STATE_STEP) THEN
  ASM_REWRITE_TAC[PAIR] THEN
  DISCH_THEN(X_CHOOSE_THEN `crest:kexpr`(X_CHOOSE_THEN `q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))`
    (X_CHOOSE_THEN `rest:(source_nest_kind list#kexpr)list#source_nest_state` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `source_frame hi crest` ASSUME_TAC THENL [ASM_MESON_TAC[MEM];ALL_TAC] THEN
  ABBREV_TAC `next=SourceNestState(source_stateKeys(SND(SND(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))))
     (source_stateActive(SND(SND(SND q))))(APPEND(source_stateCtorNfs(SND(SND(SND q))))
       [source_nestCtorNf ctx prog hi us ds(FST(h:constant_val#num))(FST(SND q))(FST(SND(SND q)))])` THEN
  SUBGOAL_THEN `source_nfsRange(source_ctxNumParams ctx) next` ASSUME_TAC THENL
   [EXPAND_TAC "next" THEN MATCH_MP_TAC SOURCE_NEST_RECORD_STATE_RANGE THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`(fuel:kexpr->num)crest`;`SND(h:constant_val#num)`;
      `crest:kexpr`;`st:source_nest_state`;`FST(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))`] THEN
    ASM_REWRITE_TAC[PAIR] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:kexpr->num`;
    `prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;
    `next:source_nest_state`;`rest:(source_nest_kind list#kexpr)list#source_nest_state`]) THEN
  ASM_REWRITE_TAC[SND] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[MEM]);;
let SOURCE_NEST_CTORS_RANGE_FRAMED = prove
 (`!cs ctx r env fuel prog hi us ds names holes st out.
   source_whnfFrames r env /\ source_nestStackRange ctx prog /\ hi=source_hiAt ctx(LENGTH prog) /\
   ALL(\e. source_fvarRange e<=source_ctxNumParams ctx)(source_ctxParams ctx) /\ source_nfsRange(source_ctxNumParams ctx) st /\
   LENGTH names=LENGTH holes /\ ALL(source_frame hi)(APPEND ds holes) /\
   ALL(\ca. source_fvarRange(cv_type(FST ca))=0 /\ source_bvarBound(cv_type(FST ca))=0)cs /\
   (!crest dep e before q. source_frame dep e /\ source_nfsRange(source_ctxNumParams ctx) before /\
     source_nestPos r env ctx(fuel crest)prog dep 0 e before=INR q ==> source_nfsRange(source_ctxNumParams ctx)(SND(SND q))) /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds names holes cs st=INR out ==>
   source_nfsRange(source_ctxNumParams ctx)(SND out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_NEST_CTORS_RANGE_STATE THEN
  MAP_EVERY EXISTS_TAC[`cs:(constant_val#num)list`;`r:source_calls`;`env:kenv`;`fuel:kexpr->num`;
    `prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;`st:source_nest_state`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC SOURCE_CREST_FRAMED_IMAGES THEN
  MAP_EVERY EXISTS_TAC[`names:kname list`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;
    `source_instantiateLevels(cv_lparams(FST(ca:constant_val#num)))us(cv_type(FST ca))`] THEN
  ASM_REWRITE_TAC[SOURCE_LEVELS_RANGE;SOURCE_LEVELS_BOUND] THEN ASM_MESON_TAC[ALL_MEM;LE_0]);;
let source_range_constructor_state_theorems=[
 "SOURCE_NEST_CTORS_RANGE_STATE",SOURCE_NEST_CTORS_RANGE_STATE;
 "SOURCE_NEST_CTORS_RANGE_FRAMED",SOURCE_NEST_CTORS_RANGE_FRAMED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RANGE CONSTRUCTOR STATE VERIFIED] %s\n%!" name)source_range_constructor_state_theorems;;
