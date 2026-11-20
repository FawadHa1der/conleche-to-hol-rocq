(* The exact constructor step exposes both executed semantic guards along
   with the same intermediate field state and recorded constructor row. *)
open Con_leche;;
open Source_nf_execution;;
open Source_ctor_entry_records;;
let SOURCE_NEST_CTORS_CHECKED_STEP = prove
 (`!ctx r env rec prog hi us ds names holes cv nf cs st out.
   source_nestCtors ctx r env rec prog hi us ds names holes(CONS(cv,nf)cs)st=INR out ==>
   source_nameNodup(cv_lparams cv) /\
   ?crest ty u q rest.
    source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
    source_call_infer r env hi crest=INR ty /\ source_ensureSort r env hi ty=INR u /\
    source_nestFields(rec crest)prog hi nf 0 crest st=INR q /\
    source_nestResHead(FST(SND(SND q))) /\
    ALL(\a. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)hi a)(getAppArgs(FST(SND(SND q)))) /\
    (!i. i<nf /\ ~source_kindOrdinary(source_getDefault(FST q)i SourceOrdinary) ==>
      ~source_structUsedLater(source_closeTelescope(FST(SND q))hi(FST(SND(SND q))))0 i) /\
    source_nestCtors ctx r env rec prog hi us ds names holes cs
      (SourceNestState(source_stateKeys(SND(SND(SND q))))(source_stateActive(SND(SND(SND q))))
       (APPEND(source_stateCtorNfs(SND(SND(SND q))))
        [source_nestCtorNf ctx prog hi us ds cv(FST(SND q))(FST(SND(SND q)))]))=INR rest /\
    out=(CONS(FST q,source_closeTelescope(FST(SND q))hi(FST(SND(SND q))))(FST rest),SND rest)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_NEST_CTORS;SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;
    LET_DEF;LET_END_DEF;FST;SND;injectivity "sum";PAIR_EQ] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC[`x':kexpr`;`x'':kexpr`;`x''':klevel`;
    `x'''':source_nest_kind list#(kexpr list#(kexpr#source_nest_state))`;
    `x''''''':(source_nest_kind list#kexpr)list#source_nest_state`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[PAIR;GSYM EX_MEM;SOURCE_SEQ_MEMBER]);;
let source_constructor_checked_step_theorems=["SOURCE_NEST_CTORS_CHECKED_STEP",SOURCE_NEST_CTORS_CHECKED_STEP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONSTRUCTOR CHECKED STEP VERIFIED] %s\n%!" name)source_constructor_checked_step_theorems;;
