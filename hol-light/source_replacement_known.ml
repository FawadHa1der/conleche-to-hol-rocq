(* Replacing canonical variables with actual source bindings preserves
   provenance and bound-variable closure. *)
open Con_leche;;
open Source_syntax;;
open Source_nest_syntax;;
open Source_variable_context;;
open Source_known_variables;;
let SOURCE_KNOWN_IMAGE = prove
 (`!vars f i ty image. f i=SOME image /\ source_knownVariables vars image ==>
   source_knownVariables vars(source_replaceFVars f(EFVar i ty))`,
  SIMP_TAC[SOURCE_REPLACE_FVARS]);;
let SOURCE_KNOWN_CONSTRUCTORS = prove
 (`(!vars a b. source_knownVariables vars(ELam a b) <=> source_knownVariables vars a /\ source_knownVariables vars b) /\
   (!vars a b. source_knownVariables vars(EForall a b) <=> source_knownVariables vars a /\ source_knownVariables vars b) /\
   (!vars a b c. source_knownVariables vars(ELet a b c) <=> source_knownVariables vars a /\ source_knownVariables vars b /\ source_knownVariables vars c) /\
   (!vars sn i e. source_knownVariables vars(EProj sn i e) <=> source_knownVariables vars e)`,
  REWRITE_TAC[SOURCE_KNOWN_VARIABLES;SOURCE_FVARLEAVES;MEM_APPEND] THEN MESON_TAC[]);;
let SOURCE_KNOWN_IMAGES = prove
 (`!e src vars f. (!i. i<src ==> ?image. f i=SOME image /\ source_knownVariables vars image) /\
   source_fvarRange e<=src ==> source_knownVariables vars(source_replaceFVars f e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_FVARRANGE;UC_MAX_LE;LE_0;LE_SUC_LT] THENL
   [REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_KNOWN_VARIABLES;SOURCE_FVARLEAVES;MEM];
    MESON_TAC[SOURCE_KNOWN_IMAGE];
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_KNOWN_VARIABLES;SOURCE_FVARLEAVES;MEM];
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_KNOWN_VARIABLES;SOURCE_FVARLEAVES;MEM];
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_KNOWN_APP;SOURCE_KNOWN_CONSTRUCTORS] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_KNOWN_APP;SOURCE_KNOWN_CONSTRUCTORS] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_KNOWN_APP;SOURCE_KNOWN_CONSTRUCTORS] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_KNOWN_APP;SOURCE_KNOWN_CONSTRUCTORS] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_KNOWN_VARIABLES;SOURCE_FVARLEAVES;MEM];
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_KNOWN_CONSTRUCTORS] THEN MESON_TAC[]]);;
let SOURCE_REPLACE_BOUND_FVAR = prove
 (`!f i ty k. (!j h. f j=SOME h ==> source_bvarBound h=0) ==>
   source_bvarBound(source_replaceFVars f(EFVar i ty))<=k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `a:kexpr` ASSUME_TAC)(ISPEC `(f:num->kexpr option)i`(cases "option")) THEN
  ASM_REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_BVARBOUND;LE_0] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`i:num`;`a:kexpr`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LE_0]);;
let SOURCE_REPLACE_BOUND = prove
 (`!e f k. (!i h. f i=SOME h ==> source_bvarBound h=0) /\ source_bvarBound e<=k ==>
   source_bvarBound(source_replaceFVars f e)<=k`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_BVARBOUND;UC_MAX_LE;SOURCE_PRE_LE;LE_0] THENL
   [REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_BVARBOUND] THEN MESON_TAC[];
    MESON_TAC[SOURCE_REPLACE_BOUND_FVAR];
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_BVARBOUND;LE_0];
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_BVARBOUND;LE_0];
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_BVARBOUND;UC_MAX_LE] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_BVARBOUND;UC_MAX_LE;SOURCE_PRE_LE] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_BVARBOUND;UC_MAX_LE;SOURCE_PRE_LE] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_BVARBOUND;UC_MAX_LE;SOURCE_PRE_LE] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_BVARBOUND;LE_0];
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_BVARBOUND] THEN MESON_TAC[]]);;
let source_replacement_known_theorems = [
 "SOURCE_KNOWN_IMAGE",SOURCE_KNOWN_IMAGE;
 "SOURCE_KNOWN_CONSTRUCTORS",SOURCE_KNOWN_CONSTRUCTORS;
 "SOURCE_KNOWN_IMAGES",SOURCE_KNOWN_IMAGES;
 "SOURCE_REPLACE_BOUND_FVAR",SOURCE_REPLACE_BOUND_FVAR;
 "SOURCE_REPLACE_BOUND",SOURCE_REPLACE_BOUND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE REPLACEMENT KNOWN VERIFIED] %s\n%!" name)source_replacement_known_theorems;;
