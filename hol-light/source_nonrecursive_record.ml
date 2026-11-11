(* Constructor output closure follows from the raw block flag and the actual
   parameter/member binding record; normalization services are structural. *)
open Con_leche;;
open Source_nonrecursive_output;;
open Source_nonrecursive_crest;;
let SOURCE_RAW_NONRECURSIVE_CTOR_OUTPUT = prove
 (`!ctx r env fuel prog hi us ds holes block ms cv nf cs st ks closed outs st'.
   source_callsShift env r /\ source_callsFrames env r /\
   ~source_blockRawRec block /\ MEM ms(source_bs_members block) /\ MEM(cv,nf)(source_ms_ctors ms) /\
   source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\
   source_boundVariables(APPEND ds holes) /\ LENGTH(source_memberNames block)=LENGTH holes /\
   hi=LENGTH(APPEND ds holes) /\ hi=source_hiAt ctx(LENGTH prog) /\ LENGTH ds=source_ctxNumParams ctx /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds(source_memberNames block)holes(CONS(cv,nf)cs)st=
     INR(CONS(ks,closed)outs,st') ==>
   ?nds body. LENGTH nds=nf /\ closed=source_closeTelescope nds hi body /\ source_frame hi closed /\
    source_readAt hi closed=source_mkPis(source_readFields hi nds)(source_readAt(hi+nf)body) /\
    source_teleNoHoles(source_closedHoles hi(source_ctxNumParams ctx)hi)(source_readFields hi nds) /\
    ALL(source_noHoles(source_afterHoles(source_closedHoles hi(source_ctxNumParams ctx)hi)(source_readFields hi nds)))
      (MAP(source_readAt(hi+nf))(getAppArgs body))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:kexpr->num`;`prog:source_nest_hole list`;
    `hi:num`;`us:klevel list`;`ds:kexpr list`;`source_memberNames block`;`holes:kexpr list`;`cv:constant_val`;`nf:num`;
    `cs:(constant_val#num)list`;`st:source_nest_state`;`ks:source_nest_kind list`;`closed:kexpr`;
    `outs:(source_nest_kind list#kexpr)list`;`st':source_nest_state`]SOURCE_STRUCTURAL_NONRECURSIVE_CTOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[]; MAP_EVERY X_GEN_TAC[`crest:kexpr`;`p:num`] THEN STRIP_TAC THEN
    MATCH_MP_TAC SOURCE_BLOCK_NONRECURSIVE_CREST THEN
    MAP_EVERY EXISTS_TAC[`block:source_block_shape`;`ms:source_member_shape`;`cv:constant_val`;`nf:num`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`] THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `crest:kexpr` THEN DISCH_TAC THEN
    MP_TAC(SPECL[`source_memberNames block`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;
      `source_instantiateLevels(cv_lparams cv)us(cv_type cv)`;`crest:kexpr`]SOURCE_CREST_FRAME) THEN
    ASM_REWRITE_TAC[SOURCE_LEVELS_RANGE;SOURCE_LEVELS_BOUND;LE_0]]);;
let source_nonrecursive_record_theorems=["SOURCE_RAW_NONRECURSIVE_CTOR_OUTPUT",SOURCE_RAW_NONRECURSIVE_CTOR_OUTPUT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NONRECURSIVE RECORD VERIFIED] %s\n%!" name)source_nonrecursive_record_theorems;;
