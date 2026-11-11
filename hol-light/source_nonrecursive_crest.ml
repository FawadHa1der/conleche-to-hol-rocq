(* The actual canonical crest of a raw nonrecursive constructor has no
   inductive-hole occurrences in its dependent field domains. *)
open Con_leche;;
open Source_nonrecursive_instantiation;;
open Source_nonrecursive_replacement;;
let SOURCE_BOUND_KEY_IMAGES = prove
 (`!ds holes i image. source_boundVariables(APPEND ds holes) /\
   source_nestKeyMap ds holes i=SOME image ==> ?j ty. image=EFVar j ty`,
  REWRITE_TAC[SOURCE_KEY_MAP_APPEND;SOURCE_BOUND_VARIABLES] THEN MESON_TAC[]);;
let SOURCE_BOUND_PARAMETER_GAPS = prove
 (`!ds holes p. source_boundVariables(APPEND ds holes) /\ LENGTH ds<=p ==>
   !i. i<LENGTH ds ==> ?image. source_nestKeyMap ds holes i=SOME image /\ source_depthGap p image`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_nthOption(APPEND(ds:kexpr list)holes)i=SOME(EL i ds)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_NTH_OPTION_APPEND_LEFT;SOURCE_NTH_OPTION];ALL_TAC] THEN
  SUBGOAL_THEN `?ty. EL i(ds:kexpr list)=EFVar i ty /\ source_frame i ty /\ source_knownVariables(APPEND ds holes)ty`
    (X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC) THENL [ASM_MESON_TAC[SOURCE_BOUND_VARIABLES];ALL_TAC] THEN
  EXISTS_TAC `EL i(ds:kexpr list)` THEN ASM_REWRITE_TAC[SOURCE_KEY_MAP_APPEND;SOURCE_DEPTH_GAP] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[LTE_TRANS;LT_REFL];
   MATCH_MP_TAC SOURCE_DEPTH_GAP_SCOPED THEN EXISTS_TAC `i:num` THEN ASM_MESON_TAC[SOURCE_FRAME;LT_IMP_LE;LE_TRANS]]);;
let SOURCE_NONRECURSIVE_CREST_GAPS = prove
 (`!names us ds holes cty crest p. ~source_piDomsMentionAny names cty /\
   source_fvarRange cty=0 /\ source_bvarBound cty=0 /\ source_boundVariables(APPEND ds holes) /\
   LENGTH ds<=p /\ source_nestCrest names us ds holes cty=SOME crest ==>
   source_piDomainsGap p crest`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CREST_RUN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `opened:kexpr` STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN `source_fvarRange opened<=LENGTH(ds:kexpr list) /\ source_bvarBound opened=0` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_INST_PIS_SCOPED THEN MAP_EVERY EXISTS_TAC[`source_nestPhs(LENGTH(ds:kexpr list))`;`cty:kexpr`] THEN
    ASM_REWRITE_TAC[LE_0] THEN MATCH_MP_TAC SOURCE_PHS_SCOPED THEN REWRITE_TAC[LE_REFL];ALL_TAC] THEN
  SUBGOAL_THEN `~source_piDomsMentionAny names opened` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_PI_DOMS_SPECIALIZE THEN MAP_EVERY EXISTS_TAC[`source_nestPhs(LENGTH(ds:kexpr list))`;`cty:kexpr`] THEN
    ASM_REWRITE_TAC[SOURCE_PHS_NO_MENTIONS];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_REPLACE_DOMAINS_GAPS THEN EXISTS_TAC `LENGTH(ds:kexpr list)` THEN
  ASM_SIMP_TAC[SOURCE_CANON_DOMAINS_UNCHANGED] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_PI_DOMAIN_RANGES THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_BOUND_PARAMETER_GAPS THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SOURCE_BOUND_KEY_IMAGES THEN MAP_EVERY EXISTS_TAC[`ds:kexpr list`;`holes:kexpr list`;`i:num`] THEN ASM_REWRITE_TAC[]]);;
let SOURCE_BLOCK_NONRECURSIVE_CREST = prove
 (`!block ms cv nf us ds holes crest p. ~source_blockRawRec block /\ MEM ms(source_bs_members block) /\
   MEM(cv,nf)(source_ms_ctors ms) /\ source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\
   source_boundVariables(APPEND ds holes) /\ LENGTH ds<=p /\
   source_nestCrest(source_memberNames block)us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest ==>
   source_piDomainsGap p crest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_NONRECURSIVE_CREST_GAPS THEN
  MAP_EVERY EXISTS_TAC[`source_memberNames block`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;
   `source_instantiateLevels(cv_lparams cv)us(cv_type cv)`] THEN
  ASM_REWRITE_TAC[SOURCE_PI_DOMS_LEVELS;SOURCE_LEVELS_RANGE;SOURCE_LEVELS_BOUND] THEN
  ASM_MESON_TAC[SOURCE_NONREC_CTOR_DOMAINS]);;
let source_nonrecursive_crest_theorems=[
 "SOURCE_BOUND_KEY_IMAGES",SOURCE_BOUND_KEY_IMAGES;
 "SOURCE_BOUND_PARAMETER_GAPS",SOURCE_BOUND_PARAMETER_GAPS;
 "SOURCE_NONRECURSIVE_CREST_GAPS",SOURCE_NONRECURSIVE_CREST_GAPS;
 "SOURCE_BLOCK_NONRECURSIVE_CREST",SOURCE_BLOCK_NONRECURSIVE_CREST];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NONRECURSIVE CREST VERIFIED] %s\n%!" name)source_nonrecursive_crest_theorems;;
