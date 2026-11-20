(* A field retains the actual source binding list through normalization
   and opening, so a later container can recover its older key prefix. *)
open Con_leche;;
open Source_retained_variable_context;;
open Source_bound_variables;;
open Source_known_variables;;
open Source_replacement_known;;
open Source_type_context;;
open Source_binding_context;;
let SOURCE_VARIABLE_TYPE_AT = new_definition
 `source_variableTypeAt S cval env phi rho vars e <=> source_boundVariables vars /\
   source_knownVariables vars e /\ source_frame(LENGTH(vars:kexpr list))e /\
   GSat S cval env(source_variableContext vars)phi rho /\
   source_gradedTy S cval env phi rho(source_readAt(LENGTH(vars:kexpr list))e)`;;
let SOURCE_VARIABLE_TYPE_FRAMED = prove
 (`!S cval env phi rho vars e. source_variableTypeAt S cval env phi rho vars e ==>
   source_framedTypeAt S cval env phi rho(LENGTH(vars:kexpr list))e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_VARIABLE_TYPE_AT] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_FRAMED_TYPE_AT] THEN EXISTS_TAC `source_variableContext vars` THEN
  ASM_REWRITE_TAC[SOURCE_IOTA_GOOD] THEN
  SUBGOAL_THEN `source_exactBindings(LENGTH(vars:kexpr list))(source_variableContext vars)e` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_VARIABLE_EXACT_BINDINGS];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_EXACT_BINDINGS_CONTEXT;SOURCE_EXACT_BINDINGS_LEAVES;SOURCE_CTXOK;SOURCE_VARIABLE_CONTEXT_LENGTH]);;
let SOURCE_VARIABLE_TYPE_DOMAIN = prove
 (`!S cval env phi rho vars A B. source_variableTypeAt S cval env phi rho vars(EForall A B) ==>
   source_variableTypeAt S cval env phi rho vars A`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_framedTypeAt S cval env phi rho(LENGTH(vars:kexpr list))A` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAMED_TYPE_AT_DOMAIN THEN EXISTS_TAC `B:kexpr` THEN ASM_MESON_TAC[SOURCE_VARIABLE_TYPE_FRAMED];ALL_TAC] THEN
  UNDISCH_TAC `source_variableTypeAt S cval env phi rho vars(EForall A B)` THEN
  REWRITE_TAC[SOURCE_VARIABLE_TYPE_AT;SOURCE_KNOWN_CONSTRUCTORS] THEN ASM_MESON_TAC[SOURCE_FRAMED_TYPE_AT_GRADE]);;
let SOURCE_VARIABLE_TYPE_RED = prove
 (`!S cval env phi rho vars e out. SetTheory S /\ source_variableTypeAt S cval env phi rho vars e /\
   source_redClaim S cval env phi(LENGTH(vars:kexpr list))e out ==>
   source_variableTypeAt S cval env phi rho vars out /\
   interp S cval env(source_readAt(LENGTH(vars:kexpr list))e)phi rho=interp S cval env(source_readAt(LENGTH(vars:kexpr list))out)phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_framedTypeAt S cval env phi rho(LENGTH(vars:kexpr list))out /\
    interp S cval env(source_readAt(LENGTH(vars:kexpr list))e)phi rho=interp S cval env(source_readAt(LENGTH(vars:kexpr list))out)phi rho`
    STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAMED_TYPE_AT_RED THEN ASM_MESON_TAC[SOURCE_VARIABLE_TYPE_FRAMED];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_VARIABLE_TYPE_AT] THEN
  ASM_MESON_TAC[SOURCE_VARIABLE_TYPE_AT;SOURCE_FRAMED_TYPE_AT_GRADE;SOURCE_KNOWN_SUB;SOURCE_RED_CLAIM]);;
let SOURCE_VARIABLE_TYPE_OPEN = prove
 (`!S cval env phi rho vars A B x. source_variableTypeAt S cval env phi rho vars(EForall A B) /\
   st_mem S x(interp S cval env(source_readAt(LENGTH(vars:kexpr list))A)phi rho) ==>
   source_variableTypeAt S cval env phi(vpush x rho)(APPEND vars[EFVar(LENGTH(vars:kexpr list))A])
    (source_inst1(EFVar(LENGTH(vars:kexpr list))A)0 B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_variableTypeAt S cval env phi rho vars A` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_VARIABLE_TYPE_DOMAIN];ALL_TAC] THEN
  SUBGOAL_THEN `source_framedTypeAt S cval env phi(vpush x rho)(SUC(LENGTH(vars:kexpr list)))
    (source_inst1(EFVar(LENGTH(vars:kexpr list))A)0 B)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAMED_TYPE_AT_OPEN THEN ASM_MESON_TAC[SOURCE_VARIABLE_TYPE_FRAMED];ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_VARIABLE_TYPE_AT;SOURCE_KNOWN_CONSTRUCTORS]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC)) THEN
  REWRITE_TAC[SOURCE_VARIABLE_TYPE_AT;LENGTH_APPEND;LENGTH;ADD_CLAUSES] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_BOUND_VARIABLES_SNOC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_KNOWN_INSTANTIATE THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_KNOWN_APPEND THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SOURCE_KNOWN_APPEND_VARIABLE THEN ASM_REWRITE_TAC[]];
    ASM_MESON_TAC[SOURCE_FRAMED_TYPE_AT_GRADE];
    ASM_REWRITE_TAC[SOURCE_VARIABLE_CONTEXT_APPEND;MAP;SOURCE_FVAR_TYPE;SOURCE_READ_FIELDS;REVERSE;APPEND;GSAT_CONS] THEN
      ASM_MESON_TAC[SOURCE_GRADEDTY];
    ASM_MESON_TAC[SOURCE_FRAMED_TYPE_AT_GRADE]]);;
let source_variable_type_context_theorems=[
 "SOURCE_VARIABLE_TYPE_FRAMED",SOURCE_VARIABLE_TYPE_FRAMED;
 "SOURCE_VARIABLE_TYPE_DOMAIN",SOURCE_VARIABLE_TYPE_DOMAIN;
 "SOURCE_VARIABLE_TYPE_RED",SOURCE_VARIABLE_TYPE_RED;
 "SOURCE_VARIABLE_TYPE_OPEN",SOURCE_VARIABLE_TYPE_OPEN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE VARIABLE TYPE CONTEXT VERIFIED] %s\n%!" name)source_variable_type_context_theorems;;
