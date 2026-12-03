(* The major selected by actual source_nth has the same value as the last
   element of the fitted generated recursor input, including proof values. *)
open Con_leche;;
open Source_runtime_input_slices;;
let SOURCE_NTH_IN_RANGE_EL = prove
 (`!args:kexpr list. !n. n<LENGTH args ==> source_nth n args=EL n args`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LENGTH;LT];ALL_TAC] THEN
  GEN_TAC THEN STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THEN
  ASM_REWRITE_TAC[SOURCE_NTH;LENGTH;LT_SUC;NOT_SUC;SUC_SUB1;EL;HD;TL]);;
let SOURCE_RULE_INPUT_MAJOR = prove
 (`!args read prefix indices v n.
   MAP(read:kexpr->V)args=APPEND prefix(APPEND indices[v]) /\
   n=LENGTH(prefix:V list)+LENGTH(indices:V list) ==>
   read(source_nth n args)=v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `n<LENGTH(args:kexpr list)` ASSUME_TAC THENL
   [MP_TAC(AP_TERM `LENGTH:V list->num`
      (ASSUME `MAP(read:kexpr->V)args=APPEND prefix(APPEND indices[v])`)) THEN
    REWRITE_TAC[LENGTH_MAP;LENGTH_APPEND;LENGTH;GSYM ONE;ADD_CLAUSES;ADD_ASSOC] THEN
    REWRITE_TAC[GSYM(ASSUME `n=LENGTH(prefix:V list)+LENGTH(indices:V list)`);GSYM ADD1] THEN
    MESON_TAC[LT];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_NTH_IN_RANGE_EL] THEN
  MP_TAC(AP_TERM `\vs:V list. EL n vs`
    (ASSUME `MAP(read:kexpr->V)args=APPEND prefix(APPEND indices[v])`)) THEN
  ASM_SIMP_TAC[EL_MAP;APPEND_ASSOC] THEN
  REWRITE_TAC[ASSUME `n=LENGTH(prefix:V list)+LENGTH(indices:V list)`;GSYM LENGTH_APPEND;
    EL_APPEND;LT_REFL;SUB_REFL;EL;HD] THEN MESON_TAC[]);;
let source_runtime_major_value_theorems=["SOURCE_NTH_IN_RANGE_EL",SOURCE_NTH_IN_RANGE_EL;
 "SOURCE_RULE_INPUT_MAJOR",SOURCE_RULE_INPUT_MAJOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RUNTIME MAJOR VALUE VERIFIED] %s\n%!" name)source_runtime_major_value_theorems;;
