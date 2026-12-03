(* A selected fitted constructor field reaches its own executed leaf,
   including the exact child occurrence in the constructor's forest. *)
open Con_leche;;
open Source_positivity_field_origin;;
open Source_positivity_field_leaf;;
open Source_positivity_leaf_path_reading;;
open Source_normalized_field_member;;
open Source_syntax;;
let SOURCE_POS_FIELD_LEAF_MONO = prove
 (`!ctx prog leaf roots roots'. source_posFieldLeaf ctx prog leaf roots /\
   (!t. MEM t roots ==> MEM t roots') ==> source_posFieldLeaf ctx prog leaf roots'`,
  REWRITE_TAC[SOURCE_POS_FIELD_LEAF] THEN MESON_TAC[]);;
let SOURCE_POS_SELECTED_FIELD_LEAF = prove
 (`!S cval env phi r ctx prog base n j cur ks nds body ts rho values i nd x.
   SetTheory S /\ source_posDeriv r env ctx(SourcePosTele prog base n j cur ks nds body)ts /\
   source_rawFieldFrames(base+j)nds /\ source_spineFit S cval env phi rho(source_readFields(base+j)nds)values /\
   source_nthOption nds i=SOME nd /\ source_nthOption values i=SOME x ==>
   ?leafDepth leaf tele.
    source_posLeafPath ctx prog(base+j+i)nd leafDepth leaf /\ source_posFieldLeaf ctx prog leaf ts /\
    leafDepth=base+j+i+LENGTH tele /\ source_fvarRange leaf<=leafDepth /\
    source_readAt(base+j+i)nd=source_mkPis tele(source_readAt leafDepth leaf) /\
    (!ys. source_spineFit S cval env phi(source_consValues(source_take i values)rho)tele ys ==>
     st_mem S(spine_apps S x ys)(interp S cval env(source_readAt leafDepth leaf)phi
      (source_consValues ys(source_consValues(source_take i values)rho))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`base:num`;`n:num`;`j:num`;
   `cur:kexpr`;`ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`ts:source_pos_tree list`;`i:num`;`nd:kexpr`]
   SOURCE_POS_TELE_FIELD_ORIGIN) THEN ASM_REWRITE_TAC[SOURCE_POS_FIELD_ORIGIN] THEN
  DISCH_THEN(X_CHOOSE_THEN `raw:kexpr`(X_CHOOSE_THEN `kind:source_nest_kind`(X_CHOOSE_THEN `children:source_pos_tree list` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`base+j+i`;`0`;
   `raw:kexpr`;`kind:source_nest_kind`;`nd:kexpr`;`children:source_pos_tree list`]SOURCE_POS_FIELD_LEAF_PATH) THEN ASM_REWRITE_TAC[ADD_ASSOC] THEN
  DISCH_THEN(X_CHOOSE_THEN `leafDepth:num`(X_CHOOSE_THEN `leaf:kexpr` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_fvarRange nd<=base+j+i` ASSUME_TAC THENL
   [MP_TAC(SPECL[`i:num`;`nds:kexpr list`;`base+j`;`nd:kexpr`]SOURCE_RAW_FIELD_FRAME_NTH) THEN
    ASM_REWRITE_TAC[SOURCE_FRAME] THEN
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP SOURCE_WSCOPED_RANGE(CONJUNCT1 th))) THEN REWRITE_TAC[ADD_ASSOC];ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S x(interp S cval env(source_readAt(base+j+i)nd)phi(source_consValues(source_take i values)rho))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`i:num`;`nds:kexpr list`;`values:V list`;`S:st_ops`;`cval:kname->(kname->num)->V`;
     `env:kenv`;`phi:kname->num`;`rho:num->V`;`base+j`;`nd:kexpr`;`x:V`]SOURCE_READ_FIELDS_FITTED_NTH) THEN
    ASM_REWRITE_TAC[ADD_ASSOC];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`ctx:source_nest_ctx`;
   `prog:source_nest_hole list`;`base+j+i`;`nd:kexpr`;`leafDepth:num`;`leaf:kexpr`;
   `source_consValues(source_take i values)rho`;`x:V`]SOURCE_POS_LEAF_PATH_APPLICATION) THEN ASM_REWRITE_TAC[ADD_ASSOC] THEN
  DISCH_THEN(X_CHOOSE_THEN `tele:kexpr list` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC[`leafDepth:num`;`leaf:kexpr`;`tele:kexpr list`] THEN ASM_REWRITE_TAC[ADD_ASSOC] THEN
  MATCH_MP_TAC SOURCE_POS_FIELD_LEAF_MONO THEN EXISTS_TAC `children:source_pos_tree list` THEN ASM_REWRITE_TAC[ADD_ASSOC]);;
let source_positivity_selected_leaf_theorems=[
 "SOURCE_POS_FIELD_LEAF_MONO",SOURCE_POS_FIELD_LEAF_MONO;
 "SOURCE_POS_SELECTED_FIELD_LEAF",SOURCE_POS_SELECTED_FIELD_LEAF];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY SELECTED LEAF VERIFIED] %s\n%!" name)source_positivity_selected_leaf_theorems;;
