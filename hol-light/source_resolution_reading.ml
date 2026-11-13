(* Resolved raw syntax has exactly the same reading when all of its named
   constants retain their metadata and values. This includes erased fields
   and literal dependencies; it does not infer backward semantic transfer. *)
open Con_leche;;
open Source_resolution_syntax;;
let SOURCE_RETAINED_NAMES = new_definition
 `source_retainedNames (cval:kname->(kname->num)->V) env next out <=>
   !n. source_resolved env n ==> Env_find out n=Env_find env n /\
     !phi. next n phi=cval n phi`;;
let SOURCE_NAT_READING_AGREE = prove
 (`!n S cval next phi.
   (!psi. next natZeroName psi=cval natZeroName psi) /\
   (!psi. next natSuccName psi=cval natSuccName psi) ==>
   interp_natLit S next phi n=interp_natLit S cval phi n`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[interp_natLit]);;
let SOURCE_CHARS_READING_AGREE = prove
 (`!cs S cval next phi.
   (!n psi. MEM n(source_literalNames(LitStr cs)) ==> next n psi=cval n psi) ==>
   interp_charList S next phi cs=interp_charList S cval phi cs`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LITERAL_NAMES;MEM] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[interp_charList;SOURCE_NAT_READING_AGREE] THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[SOURCE_LITERAL_NAMES;MEM]);;
let SOURCE_LITERAL_READING_AGREE = prove
 (`!l S cval next phi.
   (!n psi. MEM n(source_literalNames l) ==> next n psi=cval n psi) ==>
   interp_lit S next phi l=interp_lit S cval phi l`,
  MATCH_MP_TAC literal_INDUCT THEN CONJ_TAC THENL [X_GEN_TAC `n:num`;X_GEN_TAC `s:num list`] THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_LITERAL_NAMES;MEM;interp_lit] THEN MESON_TAC[SOURCE_NAT_READING_AGREE];
    DISCH_TAC THEN REWRITE_TAC[interp_lit;interp_strLit] THEN
    SUBGOAL_THEN `interp_charList S next phi s=interp_charList S cval phi s` SUBST1_TAC THENL
     [MATCH_MP_TAC SOURCE_CHARS_READING_AGREE THEN ASM_REWRITE_TAC[];
      RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_LITERAL_NAMES;MEM]) THEN ASM_SIMP_TAC[]]]);;
let SOURCE_RESOLVED_LITERAL_READING = prove
 (`!l S cval env next out phi.
   source_retainedNames cval env next out /\ ALL(source_resolved env)(source_literalNames l) ==>
   interp_lit S next phi l=interp_lit S cval phi l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_LITERAL_READING_AGREE THEN
  ASM_MESON_TAC[SOURCE_RETAINED_NAMES;ALL_MEM]);;
let SOURCE_RESOLVED_CONST_READING = prove
 (`!S cval env next out n us phi rho.
   source_retainedNames cval env next out /\ source_resolved env n ==>
   interp S next out(EConst n us)phi rho=interp S cval env(EConst n us)phi rho`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_RETAINED_NAMES] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:kname`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[interp]);;
let SOURCE_RESOLVED_INTERP = prove
 (`!e S cval env next out phi rho.
   source_retainedNames cval env next out /\ source_constsResolve env e ==>
   interp S next out e phi rho=interp S cval env e phi rho`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CONSTS_RESOLVE] THEN REPEAT STRIP_TAC THEN
  TRY(MATCH_MP_TAC SOURCE_RESOLVED_CONST_READING THEN ASM_REWRITE_TAC[]) THEN
  ASM_SIMP_TAC[interp] THEN ASM_MESON_TAC[SOURCE_RESOLVED_LITERAL_READING]);;
let SOURCE_RESOLVED_LITERAL_GRADE = prove
 (`!l cval env next out.
   source_retainedNames cval env next out /\ ALL(source_resolved env)(source_literalNames l) ==>
   (WellDenoted_lit out l <=> WellDenoted_lit env l)`,
  MATCH_MP_TAC literal_INDUCT THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_LITERAL_NAMES;ALL;SOURCE_RETAINED_NAMES] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[WellDenoted_lit;natLit_wf;strLit_wf]);;
let SOURCE_RESOLVED_GRADE = prove
 (`!e S cval env next out phi rho.
   source_retainedNames cval env next out /\ env_tables out=env_tables env /\ source_constsResolve env e ==>
   (GradedDenoted S next out e phi rho <=> GradedDenoted S cval env e phi rho)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CONSTS_RESOLVE] THEN REPEAT STRIP_TAC THEN
  (SUBGOAL_THEN `!e phi rho. source_constsResolve env e ==>
    interp S next out e phi rho=interp S cval env e phi rho` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RESOLVED_INTERP];ALL_TAC] THEN
  SUBGOAL_THEN `!n. source_resolved env n ==> Env_find out n=Env_find env n` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RETAINED_NAMES];ALL_TAC] THEN
  SUBGOAL_THEN `!lit. ALL(source_resolved env)(source_literalNames lit) ==>
    (WellDenoted_lit out lit <=> WellDenoted_lit env lit)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RESOLVED_LITERAL_GRADE];ALL_TAC] THEN
  ASM_SIMP_TAC[GradedDenoted;ENV_FINDPROJ]));;
let source_resolution_reading_theorems=[
 "SOURCE_NAT_READING_AGREE",SOURCE_NAT_READING_AGREE;
 "SOURCE_CHARS_READING_AGREE",SOURCE_CHARS_READING_AGREE;
 "SOURCE_LITERAL_READING_AGREE",SOURCE_LITERAL_READING_AGREE;
 "SOURCE_RESOLVED_LITERAL_READING",SOURCE_RESOLVED_LITERAL_READING;
 "SOURCE_RESOLVED_CONST_READING",SOURCE_RESOLVED_CONST_READING;
 "SOURCE_RESOLVED_INTERP",SOURCE_RESOLVED_INTERP;
 "SOURCE_RESOLVED_LITERAL_GRADE",SOURCE_RESOLVED_LITERAL_GRADE;
 "SOURCE_RESOLVED_GRADE",SOURCE_RESOLVED_GRADE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION READING VERIFIED] %s\n%!" name)source_resolution_reading_theorems;;
