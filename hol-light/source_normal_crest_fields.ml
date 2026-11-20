(* The executed nested field walk reads the raw crest domains exactly.
   Successful opening is recovered from the walk itself. *)
open Con_leche;;
open Source_normal_field_equality;;
open Source_ctor_opened_tail;;
open Source_crest_field_reading;;
let SOURCE_NORMAL_CREST_FIELDS = prove
 (`!S cval env phi r ctx fuel prog hi nf crest st ks nds body st' rho.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_framedTypeAt S cval env phi rho hi crest /\
   source_nestFields(source_nestPos r env ctx fuel)prog hi nf 0 crest st=INR(ks,(nds,(body,st'))) ==>
   source_fieldsEqual S cval env phi rho(source_readFields hi nds)(source_readCtorFields hi nf crest)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`nf:num`;`source_nestPos r env ctx fuel`;`prog:source_nest_hole list`;`hi:num`;`0`;
    `crest:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`st':source_nest_state`]
    SOURCE_NEST_FIELDS_OPENED_TAIL) THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_TAC `fvs:kexpr list`) THEN
  SUBGOAL_THEN `source_readCtorFields hi nf crest=source_readFields hi(MAP source_fvarTypeD fvs)` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_OPENED_CTOR_FIELDS THEN EXISTS_TAC `body:kexpr` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_FRAMED_TYPE_AT_GRADE];ALL_TAC] THEN
  MP_TAC(SPECL[`nf:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
    `ctx:source_nest_ctx`;`fuel:num`;`prog:source_nest_hole list`;`hi:num`;`0`;`crest:kexpr`;`st:source_nest_state`;
    `ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`st':source_nest_state`;`fvs:kexpr list`;`body:kexpr`;`rho:num->V`]
    SOURCE_NORMAL_FIELD_EQUALITY) THEN ASM_REWRITE_TAC[ADD_CLAUSES]);;
let SOURCE_NORMAL_CREST_SPINE = prove
 (`!S cval env phi r ctx fuel prog hi nf crest st ks nds body st' rho xs.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_framedTypeAt S cval env phi rho hi crest /\
   source_nestFields(source_nestPos r env ctx fuel)prog hi nf 0 crest st=INR(ks,(nds,(body,st'))) ==>
   (source_spineFit S cval env phi rho(source_readFields hi nds)xs <=>
    source_spineFit S cval env phi rho(source_readCtorFields hi nf crest)xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
    `ctx:source_nest_ctx`;`fuel:num`;`prog:source_nest_hole list`;`hi:num`;`nf:num`;`crest:kexpr`;`st:source_nest_state`;
    `ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`st':source_nest_state`;`rho:num->V`]SOURCE_NORMAL_CREST_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP SOURCE_FIELDS_EQUAL_SPINE) THEN
  DISCH_THEN(MP_TAC o SPEC `xs:V list`) THEN REWRITE_TAC[]);;
let source_normal_crest_fields_theorems=[
 "SOURCE_NORMAL_CREST_FIELDS",SOURCE_NORMAL_CREST_FIELDS;
 "SOURCE_NORMAL_CREST_SPINE",SOURCE_NORMAL_CREST_SPINE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NORMAL CREST FIELDS VERIFIED] %s\n%!" name)source_normal_crest_fields_theorems;;
