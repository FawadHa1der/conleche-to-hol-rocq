(* The semantic domain of an actual generated induction hypothesis.
   The motive remains in the prefix frame while the call's index and
   major arguments are evaluated below its own dependent telescope. *)
open Con_leche;;
open Nat_install;;
open Source_generated_call_data;;
open Source_hole_values;;
open Source_reading_telescope;;
open Source_reading_lift;;
let SOURCE_PI_FIELDS_CONGR = prove
 (`!fs S cval env phi rho f g.
   (!xs. source_spineFit S cval env phi rho fs xs ==>
     f(source_consValues xs rho)=g(source_consValues xs rho)) ==>
   source_piFields S cval env phi rho fs f=source_piFields S cval env phi rho fs g`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_PI_FIELDS] THEN MESON_TAC[SOURCE_SPINE_FIT_NIL;SOURCE_CONS_VALUES];
    REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_PI_FIELDS] THEN
    MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN BETA_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[SOURCE_SPINE_FIT_CONS;SOURCE_CONS_VALUES]]);;
let SOURCE_CALL_DOMAIN = new_definition
 `source_callDomain S cval env phi motive q rho=
   source_piFields S cval env phi rho(FST(SND q))(\sigma.
    spine_apps S motive(APPEND(MAP(\e. interp S cval env e phi sigma)(FST(SND(SND q))))
     [interp S cval env(SND(SND(SND q)))phi sigma]))`;;
let SOURCE_CALL_DOMAIN_READING = prove
 (`!S cval env phi rho d domains motive indices applied r.
   source_rawFieldFrames d(MAP source_eraseFVarTys domains) /\
   source_fvarRange(mkAppN motive(APPEND indices[applied]))<=d+LENGTH domains /\
   source_bvarBound(mkAppN motive(APPEND indices[applied]))=0 /\
   source_fvarRange motive<=d /\ source_bvarBound motive=0 ==>
   interp S cval env(source_readAt d(source_closeTelescope domains d(mkAppN motive(APPEND indices[applied]))))phi rho=
   source_callDomain S cval env phi(interp S cval env(source_readAt d motive)phi rho)
    ((r:num),source_readFields d domains,MAP(source_readAt(d+LENGTH domains))indices,
      source_readAt(d+LENGTH domains)applied)rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_READ_CLOSE_TELESCOPE_BOUNDS] THEN
  REWRITE_TAC[SOURCE_CALL_DOMAIN;FST;SND;GSYM SOURCE_PI_FIELDS_READING] THEN
  MATCH_MP_TAC SOURCE_PI_FIELDS_CONGR THEN X_GEN_TAC `args:V list` THEN DISCH_TAC THEN
  SUBGOAL_THEN `LENGTH(args:V list)=LENGTH(domains:kexpr list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH;SOURCE_READ_FIELDS_LENGTH];ALL_TAC] THEN
  MP_TAC(SPECL[`d:num`;`motive:kexpr`;`args:V list`;`S:st_ops`;`cval:kname->(kname->num)->V`;
    `env:kenv`;`phi:kname->num`;`rho:num->V`]SOURCE_BOUNDS_LIFT_READ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[SOURCE_READ_MKAPPN;SPINE_INTERP_APPS;MAP_APPEND;MAP;GSYM MAP_o;o_DEF]);;
let SOURCE_CALL_ROW_DOMAIN = prove
 (`!S cval env phi rho g rd x fvs ws q vs indices motive.
   source_ihParts g(FST(SND q))(SND(SND q))(source_getDefault ws(FST q)(EBVar 0))
    (LENGTH(source_genPrefix g)+source_ctorNumFields x)=SOME(vs,indices) /\
   source_rawFieldFrames(LENGTH(source_genPrefix g)+source_ctorNumFields x)(MAP source_eraseFVarTys(MAP source_fvarTypeD vs)) /\
   source_fvarRange(mkAppN motive(APPEND indices[mkAppN(source_getDefault fvs(FST q)(EBVar 0))vs]))<=
    LENGTH(source_genPrefix g)+source_ctorNumFields x+LENGTH vs /\
   source_bvarBound(mkAppN motive(APPEND indices[mkAppN(source_getDefault fvs(FST q)(EBVar 0))vs]))=0 /\
   source_fvarRange motive<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\ source_bvarBound motive=0 ==>
   interp S cval env(source_readAt(LENGTH(source_genPrefix g)+source_ctorNumFields x)
    (source_closeTelescope(MAP source_fvarTypeD vs)(LENGTH(source_genPrefix g)+source_ctorNumFields x)
      (mkAppN motive(APPEND indices[mkAppN(source_getDefault fvs(FST q)(EBVar 0))vs]))))phi rho=
   source_callDomain S cval env phi(interp S cval env
      (source_readAt(LENGTH(source_genPrefix g)+source_ctorNumFields x)motive)phi rho)
    (source_callRow g rd x fvs ws q)rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`rd:source_class_read`;`x:source_class_ctor`;`fvs:kexpr list`;`ws:kexpr list`;
    `q:num#num#num`;`vs:kexpr list`;`indices:kexpr list`]SOURCE_CALL_ROW_PARTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `LENGTH(source_genPrefix g)+source_ctorNumFields x`;`MAP source_fvarTypeD vs`;`motive:kexpr`;`indices:kexpr list`;
    `mkAppN(source_getDefault fvs(FST(q:num#num#num))(EBVar 0))vs`;`source_callRecursor rd(FST(SND(q:num#num#num)))`]SOURCE_CALL_DOMAIN_READING) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_ASSOC]) THEN ASM_REWRITE_TAC[LENGTH_MAP;ADD_ASSOC]);;
let source_call_domain_reading_theorems=[
 "SOURCE_PI_FIELDS_CONGR",SOURCE_PI_FIELDS_CONGR;
 "SOURCE_CALL_DOMAIN_READING",SOURCE_CALL_DOMAIN_READING;
 "SOURCE_CALL_ROW_DOMAIN",SOURCE_CALL_ROW_DOMAIN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CALL DOMAIN READING VERIFIED] %s\n%!" name)source_call_domain_reading_theorems;;
