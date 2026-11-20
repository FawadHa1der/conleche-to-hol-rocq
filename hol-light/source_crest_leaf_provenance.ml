(* Constructor crests contain only leaves of their actual parameter and
   member-hole images. This permits the original semantic source context,
   without requiring a separately reconstructed source-variable list. *)
open Con_leche;;
open Source_syntax;;
open Source_nest_syntax;;
open Source_crest_opened;;
open Source_replacement_known;;
let SOURCE_REPLACE_IMAGE_LEAF_FVAR = prove
 (`!f i ty image P. f i=SOME image /\ ALL P(source_fvarLeaves image) ==>
   ALL P(source_fvarLeaves(source_replaceFVars f(EFVar i ty)))`,
  SIMP_TAC[SOURCE_REPLACE_FVARS]);;
let SOURCE_REPLACE_IMAGE_LEAF_PREDICATE = prove
 (`!e src f P. (!i. i<src ==> ?image. f i=SOME image /\ ALL P(source_fvarLeaves image)) /\
   source_fvarRange e<=src ==> ALL P(source_fvarLeaves(source_replaceFVars f e))`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_FVARRANGE;UC_MAX_LE;LE_0;LE_SUC_LT] THENL
   [REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_FVARLEAVES;ALL];
    MESON_TAC[SOURCE_REPLACE_IMAGE_LEAF_FVAR];
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_FVARLEAVES;ALL];
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_FVARLEAVES;ALL];
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_FVARLEAVES;ALL_APPEND] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_FVARLEAVES;ALL_APPEND] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_FVARLEAVES;ALL_APPEND] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_FVARLEAVES;ALL_APPEND] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_FVARLEAVES;ALL];
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_FVARLEAVES] THEN MESON_TAC[]]);;
let SOURCE_CREST_LEAF_PREDICATE = prove
 (`!names us ds holes cty crest P. LENGTH names=LENGTH holes /\
   source_fvarRange cty<=LENGTH(APPEND ds holes) /\ source_bvarBound cty=0 /\
   (!h. MEM h(APPEND ds holes) ==> ALL P(source_fvarLeaves h)) /\
   source_nestCrest names us ds holes cty=SOME crest ==> ALL P(source_fvarLeaves crest)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`names:kname list`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;`cty:kexpr`;`crest:kexpr`]
   SOURCE_CREST_INTERMEDIATE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `middle:kexpr` STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_REPLACE_IMAGE_LEAF_PREDICATE THEN EXISTS_TAC `LENGTH(APPEND(ds:kexpr list)holes)` THEN
  ASM_REWRITE_TAC[SOURCE_KEY_MAP_APPEND] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  EXISTS_TAC `EL i(APPEND(ds:kexpr list)holes)` THEN
  ASM_REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN ASM_MESON_TAC[MEM_EL]);;
let SOURCE_CREST_LEAF_ORIGIN = prove
 (`!names us ds holes cty crest leaf. LENGTH names=LENGTH holes /\
   source_fvarRange cty<=LENGTH(APPEND ds holes) /\ source_bvarBound cty=0 /\
   source_nestCrest names us ds holes cty=SOME crest /\ MEM leaf(source_fvarLeaves crest) ==>
   ?h. MEM h(APPEND ds holes) /\ MEM leaf(source_fvarLeaves h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`names:kname list`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;`cty:kexpr`;`crest:kexpr`;
    `\leaf:num#kexpr. ?h. MEM h(APPEND(ds:kexpr list)holes) /\ MEM leaf(source_fvarLeaves h)`]SOURCE_CREST_LEAF_PREDICATE) THEN
  ASM_REWRITE_TAC[GSYM ALL_MEM] THEN ANTS_TAC THENL [MESON_TAC[];ASM_MESON_TAC[]]);;
let source_crest_leaf_provenance_theorems=[
 "SOURCE_REPLACE_IMAGE_LEAF_FVAR",SOURCE_REPLACE_IMAGE_LEAF_FVAR;
 "SOURCE_REPLACE_IMAGE_LEAF_PREDICATE",SOURCE_REPLACE_IMAGE_LEAF_PREDICATE;
 "SOURCE_CREST_LEAF_PREDICATE",SOURCE_CREST_LEAF_PREDICATE;
 "SOURCE_CREST_LEAF_ORIGIN",SOURCE_CREST_LEAF_ORIGIN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CREST LEAF PROVENANCE VERIFIED] %s\n%!" name)source_crest_leaf_provenance_theorems;;
