(* The selected fitted constructor field supplies its actual opened path
   and the raw annotated context from which leaf typing proceeds. *)
open Con_leche;;
open Source_positivity_typed_field_origin;;
open Source_positivity_opened_path;;
open Source_positivity_selected_leaf;;
open Source_type_context;;
let SOURCE_POS_SELECTED_TYPED_PATH = prove
 (`!S cval env phi r ctx prog base n j cur ks nds body ts rho values i nd.
   source_posDeriv r env ctx(SourcePosTele prog base n j cur ks nds body)ts /\
   SetTheory S /\ source_callsSound S cval env phi r /\ source_whnfFrames r env /\
   source_framedTypeAt S cval env phi rho(base+j)cur /\
   source_spineFit S cval env phi rho(source_readFields(base+j)nds)values /\ source_nthOption nds i=SOME nd ==>
   ?raw k leaf.
    source_posOpenedPath r env ctx prog(base+j+i)raw nd k leaf /\
    source_posScopedPath ctx prog(base+j+i)nd(base+j+i+k)leaf /\ source_posFieldLeaf ctx prog leaf ts /\
    source_framedTypeAt S cval env phi(source_consValues(source_take i values)rho)(base+j+i)raw`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
   `ctx:source_nest_ctx`;`prog:source_nest_hole list`;`base:num`;`n:num`;`j:num`;`cur:kexpr`;
   `ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`ts:source_pos_tree list`;`rho:num->V`;
   `values:V list`;`i:num`;`nd:kexpr`]SOURCE_POS_TELE_TYPED_FIELD_ORIGIN) THEN
  ASM_REWRITE_TAC[SOURCE_POS_TYPED_FIELD_ORIGIN] THEN
  DISCH_THEN(X_CHOOSE_THEN `raw:kexpr`(X_CHOOSE_THEN `kind:source_nest_kind`
   (X_CHOOSE_THEN `children:source_pos_tree list` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
   `base+j+i`;`0`;`raw:kexpr`;`kind:source_nest_kind`;`nd:kexpr`;`children:source_pos_tree list`]
   SOURCE_POS_FIELD_OPENED_LEAF) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_FRAMED_TYPE_AT_GRADE];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num`(X_CHOOSE_THEN `leaf:kexpr` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC[`raw:kexpr`;`k:num`;`leaf:kexpr`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MP_TAC(ISPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
     `base+j+i`;`raw:kexpr`;`nd:kexpr`;`k:num`;`leaf:kexpr`]SOURCE_POS_OPENED_PATH_SCOPED) THEN
    ASM_REWRITE_TAC[ADD_ASSOC];
    MATCH_MP_TAC SOURCE_POS_FIELD_LEAF_MONO THEN EXISTS_TAC `children:source_pos_tree list` THEN ASM_REWRITE_TAC[]]);;
let source_positivity_selected_typed_path_theorems=[
 "SOURCE_POS_SELECTED_TYPED_PATH",SOURCE_POS_SELECTED_TYPED_PATH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY SELECTED TYPED PATH VERIFIED] %s\n%!" name)source_positivity_selected_typed_path_theorems;;
