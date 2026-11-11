(* Complete constructor output reading from the actual field/return guards,
   using structural normalization rather than a semantic service assumption. *)
open Con_leche;;
open Source_nonrecursive_telescope;;
let SOURCE_STRUCTURAL_NONRECURSIVE_CTOR = prove
 (`!ctx r env fuel prog hi us ds names holes cv nf cs st ks closed outs st'.
   source_callsShift env r /\ source_callsFrames env r /\ hi=source_hiAt ctx(LENGTH prog) /\
   (!crest p. source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
      source_ctxNumParams ctx<=p /\ p<hi ==> source_piDomainsGap p crest) /\
   (!crest. source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest ==>
      source_frame hi crest) /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds names holes(CONS(cv,nf)cs)st=
     INR(CONS(ks,closed)outs,st') ==>
   ?nds body. LENGTH nds=nf /\ closed=source_closeTelescope nds hi body /\ source_frame hi closed /\
    source_readAt hi closed=source_mkPis(source_readFields hi nds)(source_readAt(hi+nf)body) /\
    source_teleNoHoles(source_closedHoles hi(source_ctxNumParams ctx)hi)(source_readFields hi nds) /\
    ALL(source_noHoles(source_afterHoles(source_closedHoles hi(source_ctxNumParams ctx)hi)(source_readFields hi nds)))
      (MAP(source_readAt(hi+nf))(getAppArgs body))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;
    `\crest. source_nestPos r env ctx((fuel:kexpr->num)crest)`;`prog:source_nest_hole list`;`hi:num`;
    `us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;`cv:constant_val`;`nf:num`;
    `cs:(constant_val#num)list`;`st:source_nest_state`;`ks:source_nest_kind list`;`closed:kexpr`;
    `outs:(source_nest_kind list#kexpr)list`;`st':source_nest_state`] SOURCE_NEST_CTOR_HEAD_OUTPUT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `crest:kexpr`(X_CHOOSE_THEN `nds:kexpr list`
    (X_CHOOSE_THEN `body:kexpr`(X_CHOOSE_THEN `next:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_frame hi crest /\ source_whnfFrames r env` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_STRUCTURAL_WHNF_FRAMES];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(nds:kexpr list)=nf` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_FIELDS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `source_rawFieldFrames hi nds /\ source_frame(hi+nf)body` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`nf:num`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`(fuel:kexpr->num)crest`;
      `prog:source_nest_hole list`;`hi:num`;`0`;`crest:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;
      `nds:kexpr list`;`body:kexpr`;`next:source_nest_state`] SOURCE_NEST_FIELDS_FRAMES) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`nds:kexpr list`;`body:kexpr`] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_CLOSE_TELESCOPE_FRAME THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    MP_TAC(SPECL[`nds:kexpr list`;`hi:num`;`body:kexpr`] SOURCE_READ_CLOSE_TELESCOPE) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    MP_TAC(SPECL[`nf:num`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`(fuel:kexpr->num)crest`;
      `prog:source_nest_hole list`;`hi:num`;`0`;`crest:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;
      `nds:kexpr list`;`body:kexpr`;`next:source_nest_state`;`source_ctxNames ctx`;`source_ctxNumParams ctx`;`hi:num`] SOURCE_DOMAIN_GAPS_CTOR_CLOSED) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES;LE_REFL] THEN ASM_MESON_TAC[];
    MP_TAC(SPECL[`nf:num`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`(fuel:kexpr->num)crest`;
      `prog:source_nest_hole list`;`hi:num`;`0`;`crest:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;
      `nds:kexpr list`;`body:kexpr`;`next:source_nest_state`;`source_ctxNames ctx`;`source_ctxNumParams ctx`;`hi:num`] SOURCE_DOMAIN_GAPS_CTOR_CLOSED) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES;LE_REFL] THEN ASM_MESON_TAC[]]);;
let source_nonrecursive_output_theorems=["SOURCE_STRUCTURAL_NONRECURSIVE_CTOR",SOURCE_STRUCTURAL_NONRECURSIVE_CTOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NONRECURSIVE OUTPUT VERIFIED] %s\n%!" name)source_nonrecursive_output_theorems;;
