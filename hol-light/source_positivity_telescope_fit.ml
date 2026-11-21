(* The exact normalized constructor spine and return vector are recovered
   from the occurrence-specific derivation, with no cache-run premise. *)
open Con_leche;;
open Source_positivity_telescope_shape;;
open Source_positivity_telescope_reading;;
open Source_field_reading_equality;;
open Source_normal_crest_results;;
let SOURCE_POS_TELE_SPINE = prove
 (`!S cval env phi r ctx prog hi nf crest ks nds body ts rho xs.
   SetTheory S /\ source_callsSound S cval env phi r /\ source_framedTypeAt S cval env phi rho hi crest /\
   source_posDeriv r env ctx(SourcePosTele prog hi nf 0 crest ks nds body)ts ==>
   (source_spineFit S cval env phi rho(source_readFields hi nds)xs <=>
    source_spineFit S cval env phi rho(source_readCtorFields hi nf crest)xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;`ctx:source_nest_ctx`;
   `prog:source_nest_hole list`;`hi:num`;`nf:num`;`crest:kexpr`;`ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;
   `ts:source_pos_tree list`;`rho:num->V`]SOURCE_POS_TELE_FIELDS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SOURCE_FIELDS_EQUAL_SPINE) THEN DISCH_THEN(MP_TAC o SPEC `xs:V list`) THEN REWRITE_TAC[]);;
let SOURCE_POS_TELE_RESULTS = prove
 (`!r env ctx prog hi nf crest ks nds body ts.
   source_frame hi crest /\ source_posDeriv r env ctx(SourcePosTele prog hi nf 0 crest ks nds body)ts ==>
   source_readCtorResults hi nf crest=MAP(source_readAt(hi+nf))(getAppArgs body)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`hi:num`;`nf:num`;`0`;
   `crest:kexpr`;`ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`ts:source_pos_tree list`]SOURCE_POS_TELE_SHAPE) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_OPENED_CTOR_RESULTS THEN
  EXISTS_TAC `fvs:kexpr list` THEN ASM_REWRITE_TAC[]);;
let source_positivity_telescope_fit_theorems=[
 "SOURCE_POS_TELE_SPINE",SOURCE_POS_TELE_SPINE;
 "SOURCE_POS_TELE_RESULTS",SOURCE_POS_TELE_RESULTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY TELESCOPE FIT VERIFIED] %s\n%!" name)source_positivity_telescope_fit_theorems;;
